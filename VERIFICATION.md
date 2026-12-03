# Verification of Conjecture 4.5

The following lines come from the full source rebuild of 2 December 2026 and a separate audit of its final declaration. The 175 upstream modules, 36 physical modules, and 64 final modules in this distribution have the same source hashes as that rebuild. The [manifest](proof/manifest.json) lists the checks by declaration. The reproduction command in the [README](README.md) additionally runs the four finite control programs.

```text
Lean (version 4.35.0-rc2, x86_64-w64-windows-gnu, commit 11acb17ec6b07a8f9e9173e6845197929540936b, Release)
Locked upstream source 2f3f2589cf364811ba240b2195a583cd2228f870 and dependency revisions checked.
Rebuilt 175 unchanged pinned upstream source modules.
'BanajiYu.Continue45.conjecture45' depends on axioms: [propext, Classical.choice, Quot.sound]
36 physical modules and 141 named final declaration audits passed.
Exact target verified: BanajiYu.Continue45.conjecture45 : BanajiYu.Conjecture45
Compiled theorem BanajiYu.Continue45.conjecture45 has exact type BanajiYu.Conjecture45. Visited 645 BanajiYu declarations. All seven proof steps occur. Conjecture 4.6 is absent.
'BanajiYu.Continue45.conjecture45' depends on axioms: [propext, Classical.choice, Quot.sound]
```
