import Conjecture45Proof
import Lean.Util.FoldConsts

/-! Read the compiled declaration and follow the BanajiYu constants in
its types and values. This audit does not supply any fact to the proof. -/

open Lean Elab Command

namespace BanajiYuAudit

private def inProject (n : Name) : Bool :=
  (`BanajiYu).isPrefixOf n || n.toString.contains "BanajiYu."

private partial def projectClosure (env : Environment) (todo : List Name)
    (seen : Std.HashSet Name) : Except String (Std.HashSet Name) := do
  match todo with
  | [] => return seen
  | n::more =>
    if seen.contains n then return ← projectClosure env more seen
    let some info := env.find? n | throw s!"Missing compiled declaration {n}"
    let next := info.getUsedConstantsAsSet.toList.filter inProject
    projectClosure env (next++more) (seen.insert n)

run_cmd do
  let env ← getEnv
  let target := `BanajiYu.Continue45.conjecture45
  let prop := `BanajiYu.Conjecture45
  let some (.thmInfo proof) := env.find? target | throwError "The target is not a compiled theorem"
  unless proof.type == mkConst prop do throwError "The target type has changed"
  let required := [`BanajiYu.Review45.conjecture45_of_homogeneousSetTheorem,
    `BanajiYu.Continue45.homogeneous_product_length, `BanajiYu.Continue45.physical_affine_gain,
    `BanajiYu.Continue45.stop_ratio_power, `BanajiYu.Continue45.stopped_product_step,
    `BanajiYu.Continue45.length_of_frame_errors, `BanajiYu.Continue45.good_sample_block]
  match projectClosure env [target] {} with
  | .error e => throwError e
  | .ok seen =>
    for n in required do
      unless seen.contains n do throwError m!"Missing proof dependency {n}"
    if seen.contains `BanajiYu.Conjecture46 then throwError "Conjecture 4.6 occurs in the project dependency walk"
    logInfo m!"Compiled theorem {target} has exact type {prop}. Visited {seen.size} BanajiYu declarations. All seven proof steps occur. Conjecture 4.6 is absent."

#print axioms BanajiYu.Continue45.conjecture45

end BanajiYuAudit
