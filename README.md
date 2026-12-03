# Positive length of products of self-similar sets

**Jacob Branch · Research preprint**

Take one number from each of finitely many non-singleton self-similar sets on the real line and multiply the numbers. If the Hausdorff dimensions of the sets sum to more than one, the collection of products has positive Lebesgue measure. This answers Banaji and Yu's Conjecture 4.5. Each set may be generated using overlaps, reflections, and different contraction ratios. [Read the paper (PDF)](positive-length-products.pdf) · [Typesetting source](positive-length-products.typ) · [Original conjecture](https://arxiv.org/html/2503.07508v3#S4.Thmthm5)

The Lean proof checks the set theorem for every finite number of factors. For example, three copies of the base-five Cantor set with digits 0 and 1, translated by 1, have total dimension about 1.292. Any pair has total dimension about 0.861. The theorem applies to the product of all three. The proof has a short [outline in the paper](positive-length-products.pdf) and a [map from its main steps to Lean](#where-to-read-the-proof).

## Where to read the proof

| Step | Source |
| --- | --- |
| Original definitions of a self-similar set and its arithmetic product | [ProductMeasures.lean](proof/physical/ProductMeasures.lean) |
| Reduction to homogeneous, separated subsystems | [HomogeneousReduction.lean](proof/physical/HomogeneousReduction.lean) |
| A projection estimate valid at every reachable phase near a selected direction | [ReservedWindows.lean](proof/ReservedWindows.lean) |
| Choice of one cylinder and the Fourier estimate on its affine approximations | [PhysicalCrop.lean](proof/PhysicalCrop.lean) · [FrameGain.lean](proof/FrameGain.lean) |
| Transfer to the true product and summation across all output scales | [CroppedProduct.lean](proof/CroppedProduct.lean) · [ScaleSchedule.lean](proof/ScaleSchedule.lean) |
| Positive length on a subsystem and the full conjecture | [ProductLength.lean](proof/ProductLength.lean) · [Conjecture45Proof.lean](proof/Conjecture45Proof.lean) |

The checked declaration is `BanajiYu.Continue45.conjecture45 : BanajiYu.Conjecture45`. Its source also checks the statement with the Cartesian product and multiplication written out. A clean rebuild compiled 275 modules. The compiler reported only standard Lean axioms for the final theorem. The additional results about measures and analytic maps in the paper are written arguments. [Verification record](VERIFICATION.md)

## Reproduce the proof

Install Git, Python 3.11 or newer and [elan](https://lean-lang.org/install/). Clone or download this repository. From the repository root, run

```sh
cd proof/upstream
lake exe cache get Mathlib
lake env python -B ../replay.py --jobs 2
```

The script checks the pinned sources and dependency revisions, compiles the 275 modules into a fresh directory, checks 141 named declarations in the final group, and runs four finite controls. The last line identifies the exact theorem. The toolchain is Lean 4.35.0-rc2, and the mathlib revision is `065356127b1dc0016f66b7283ce0ce2c4055aa55`. Compile the paper with `typst compile positive-length-products.typ`. [Dependency and source manifest](proof/manifest.json)

## Credits

Jacob Branch directed the research. OpenAI Codex developed the argument and formalization. A Claude review contributed the homogeneous subsystem reduction. Sascha Troscheit's Lean fractal-geometry library and the imported work of Samuel Kittle and Constantin Kogler supply upstream results. Their licenses and notices accompany their source. [Pinned fractal-geometry library](https://github.com/sascha2718/lean-fractal-geometry/tree/2f3f2589cf364811ba240b2195a583cd2228f870) · [Upstream license](proof/upstream/LICENSE) · [ExactOverlaps notice](proof/upstream/vendor/README.md) · [ExactOverlaps license](proof/upstream/vendor/LICENSE) · [Additional notice](proof/upstream/vendor/LpSelfSimilar-LICENSE)
