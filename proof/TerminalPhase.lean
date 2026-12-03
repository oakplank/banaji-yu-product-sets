import Mathlib

/-! Preserve one terminal tail law while sampling arbitrarily long
regular prefixes using recurrence of the inverse physical rotation. -/

open MeasureTheory Filter Set

namespace BanajiYu.Continue45

/-- Almost every terminal phase admits arbitrarily long prefixes ending
at exactly this phase, beginning in a single cutoff set for each precision.
The prefix lengths can also be multiples of any specified positive D. -/
theorem returning_prefixes {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {T S : X → X} (undo : Function.LeftInverse T S)
    (preserve : MeasurePreserving S μ μ) (G : ℕ → ℕ → Set X)
    (meas : ∀ j N, NullMeasurableSet (G j N) μ)
    (coverage : ∀ᵐ x ∂μ, ∀ j, ∃ N, x ∈ G j N) :
    ∀ᵐ x ∂μ, ∀ j, ∃ N, x ∈ G j N ∧ ∀ D : ℕ, 0 < D →
      ∃ᶠ n : ℕ in atTop, D ∣ n ∧ ∃ y ∈ G j N, T^[n] y = x := by
  have all : ∀ᵐ x ∂μ, ∀ j N D : ℕ, x ∈ G j N →
      ∃ᶠ k : ℕ in atTop, (S^[D])^[k] x ∈ G j N :=
    ae_all_iff.mpr (fun j => ae_all_iff.mpr (fun N => ae_all_iff.mpr (fun D =>
      (preserve.iterate D).conservative.ae_mem_imp_frequently_image_mem (meas j N))))
  filter_upwards [coverage,all] with x hx hrec j
  obtain ⟨N,hN⟩ := hx j
  refine ⟨N,hN,fun D hD => ?_⟩
  rw [frequently_atTop]
  intro t
  obtain ⟨k,hk,hxk⟩ := frequently_atTop.mp (hrec j N D hN) t
  refine ⟨D*k,hk.trans (Nat.le_mul_of_pos_left k hD),dvd_mul_right D k,S^[D*k] x,?_,
    (undo.iterate (D*k)) x⟩
  rwa [Function.iterate_mul]

#print axioms returning_prefixes

end BanajiYu.Continue45
