import DyadicWindows
import FractalGeometry.SelfSimilar.Shmerkin

/-! The physical shift-one thick law and the unmodified proof of the fixed
projection theorem, compiled with the same native Lean and Mathlib. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace BanajiYu.Continue45

theorem fifths_dyadic : ∀ᵐ x ∂Measure.pi (fun _ : Fin 3 => fifthsAxis.μ),
    ∀ α : ℝ, α < 1 → ∀ᶠ m : ℕ in atTop, ∀ S : Finset ℤ,
      ∑ k ∈ S, ((projectedLaw x).real (Ico ((k:ℝ)/2^m) ((k+1:ℝ)/2^m)))^(2:ℝ) ≤
        (2:ℝ)^(-((m:ℝ)*α)) :=
  fixed_Lq_gives_fifths_dyadic FractalGeometry.shmerkinLqDimension_holds

theorem fifths_windows : ∀ᵐ x ∂Measure.pi (fun _ : Fin 3 => fifthsAxis.μ),
    ∀ α : ℝ, α < 1 → ∀ᶠ m : ℕ in atTop, ∀ t : ℝ,
      differenceLaw (projectedLaw x) (window t ((2:ℝ)^m)⁻¹) ≤
        ENNReal.ofReal (5*(2:ℝ)^(-((m:ℝ)*α))) :=
  fixed_Lq_gives_fifths_windows FractalGeometry.shmerkinLqDimension_holds

#check BanajiYu.Conjecture45
#check fifths_dyadic
#print axioms fifths_dyadic
#check fifths_windows
#print axioms fifths_windows

end BanajiYu.Continue45
