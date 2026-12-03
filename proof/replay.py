"""Rebuild the exact Banaji-Yu Conjecture 4.5 proof from the source distribution.

Run under the locked upstream project's lake env. All generated files go
inside the extracted directory. The default rebuilds all project dependencies.
"""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT=Path(__file__).resolve().parent
STANDARD={"propext","Classical.choice","Quot.sound"}


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream,"sha256").hexdigest()


def run():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream",type=Path,default=ROOT/"upstream",
                        help="locked Lake project providing the mathlib package cache")
    parser.add_argument("--jobs",type=int,choices=(1,2,3,4),default=1,
                        help="maximum number of simultaneous independent Lean modules")
    parser.add_argument("--verified-fixed-cache",type=Path,
                        help="reuse only the independently hashed native fixed-proof objects")
    args=parser.parse_args()
    sys.stdout.reconfigure(encoding="utf-8")
    project=args.upstream.resolve()
    spec=json.loads((ROOT/"manifest.json").read_text(encoding="utf-8"))
    for line in (ROOT/"SHA256SUMS").read_text(encoding="utf-8").splitlines():
        hashed,file=line.split("  ",1)
        assert digest(ROOT/file)==hashed,file
    compiler=shutil.which("lean")
    version=subprocess.check_output([compiler,"--version"],encoding="utf-8").strip()
    assert spec["lean_commit"] in version and "4.35.0-rc2" in version,version
    package=(project/"lake-manifest.json")
    assert digest(package)==spec["lake_manifest_sha256"]
    assert digest(ROOT/"physical"/"ProductMeasures.lean")==spec["canonical_product_measures_sha256"]
    for dep in json.loads(package.read_text(encoding="utf-8"))["packages"]:
        if dep.get("type")!="git": continue
        pin=subprocess.check_output(["git","-C",str(project/".lake"/"packages"/dep["name"]),
                                    "rev-parse","HEAD"],encoding="utf-8").strip()
        assert pin==dep["rev"],dep["name"]
    print(version,flush=True)
    print("Locked upstream source",spec["upstream_commit"],"and dependency revisions checked.",flush=True)
    out=Path(tempfile.mkdtemp(prefix="build-native-",dir=ROOT))
    packages=(project/".lake"/"packages").resolve()
    libraries=[Path(p).resolve() for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
    libraries=[p for p in libraries if p.is_relative_to(packages)]
    assert any((p/"Mathlib.olean").is_file() for p in libraries),"Run inside the locked lake env with the mathlib cache"
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[out,*libraries])))
    print("Fresh build directory",out,"with",len(libraries),"locked dependency library paths",flush=True)
    physical=ROOT/"physical"
    def build(label,path,source):
        target=out/(label.replace(".","/")+".olean")
        target.parent.mkdir(parents=True,exist_ok=True)
        flags=["-DrelaxedAutoImplicit=false","-DmaxSynthPendingDepth=3"] if label.startswith("ExactOverlaps.") else []
        print(label,flush=True)
        res=subprocess.run([compiler,*flags,"--root="+str(source),"-o",str(target),str(path)],
                           env=env,capture_output=True,encoding="utf-8",timeout=1800)
        proof=res.stdout+res.stderr
        if proof: print(proof,flush=True)
        if res.returncode or "sorryAx" in proof or "declaration uses 'sorry'" in proof:
            raise RuntimeError(label+" did not pass")
        audited=re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]",proof)
        for name,raw in audited:
            if set(re.split(r",\s*",raw.strip()))-STANDARD: raise AssertionError((name,raw))
        expected=spec["final_axiom_audits"].get(label)
        if expected is not None:
            assert {n for n,_ in audited}==set(expected),(label,audited)
            assert "warning:" not in proof,label
        if label=="Conjecture45Proof":
            assert "BanajiYu.Continue45.conjecture45 : Conjecture45" in proof
            assert dict(audited).get("BanajiYu.Continue45.conjecture45") is not None
        print("Checked",label,flush=True)
        return target
    def build_batch(rows):
        if args.jobs==1:
            for label,path,source in rows:
                build(label,path,source)
            return
        by_name={label:(path,source) for label,path,source in rows}
        graph=TopologicalSorter()
        for label,(path,_) in by_name.items():
            imports=re.findall(r"^(?:(?:public|private|meta) )*import\s+([^\s]+)",
                               path.read_text(encoding="utf-8"),re.M)
            graph.add(label,*(dep for dep in imports if dep in by_name))
        graph.prepare()
        pending={}
        ready=[]
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            while graph.is_active():
                ready.extend(graph.get_ready())
                while ready and len(pending)<args.jobs:
                    label=ready.pop(0)
                    pending[pool.submit(build,label,*by_name[label])]=label
                completed,_=wait(pending,return_when=FIRST_COMPLETED)
                for future in completed:
                    future.result()
                    graph.done(pending.pop(future))
    fixed=[]
    for name,sha in spec["fixed_sources"]:
        src=ROOT/"upstream"
        if name.startswith("ExactOverlaps."): src=src/"vendor"
        path=src/(name.replace(".","/")+".lean")
        assert digest(path)==sha,name
        if args.verified_fixed_cache is None:
            fixed.append((name,path,src))
    if fixed:
        build_batch(fixed)
        print("Rebuilt",len(fixed),"unchanged pinned upstream source modules.",flush=True)
    if args.verified_fixed_cache is not None:
        for rel,sha in spec["fixed_objects"]:
            obj=args.verified_fixed_cache/rel
            assert digest(obj)==sha,rel
            target=out/rel
            target.parent.mkdir(parents=True,exist_ok=True)
            try: os.link(obj,target)
            except OSError: shutil.copy2(obj,target)
        print("Reused",len(spec["fixed_objects"]),"verified native object files.",flush=True)
    local=[]
    for name,sha in spec["physical_sources"]:
        path=physical/(name.replace(".","/")+".lean")
        assert digest(path)==sha,name
        if name=="ProductMeasures":
            statement=path.read_bytes().split(b"def Conjecture45 : Prop :=",1)[1].split(b"\n\n",1)[0]
            assert hashlib.sha256(statement).hexdigest()==spec["canonical_45_body_sha256"]
        local.append((name,path,physical))
    for name,sha in spec["final_sources"]:
        path=ROOT/(name+".lean")
        assert digest(path)==sha,name
        local.append((name,path,ROOT))
    build_batch(local)
    subprocess.run([sys.executable,"-B",str(ROOT/"check_driven_local.py")],check=True)
    subprocess.run([sys.executable,"-B",str(ROOT/"check_phases.py")],check=True)
    print(len(spec["physical_sources"]),"physical modules and",
          sum(map(len,spec["final_axiom_audits"].values())),"named final declaration audits passed.",flush=True)
    subprocess.run([sys.executable,"-B",str(ROOT/"check_occupancy.py")],check=True)
    subprocess.run([sys.executable,"-B",str(ROOT/"check_sparse.py")],check=True)
    print("Exact target verified: BanajiYu.Continue45.conjecture45 : BanajiYu.Conjecture45",flush=True)


if __name__=="__main__": run()
