import ProductMeasures
import FourierPairs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open MeasureTheory Set
open scoped ENNReal

namespace BanajiYu

/-- The small-pair exponent bounds the precise Fourier dimension used in (2.1).
No regularity of the original probability measure is assumed. -/
theorem lowerCorrelationDimension_ge_of_close_pairs
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {d C : ℝ}
    (hd : 0 < d) (hd1 : d ≤ 1) (hC : 0 ≤ C)
    (hp : ∀ r > 0, differenceLaw μ (Metric.ball 0 r) ≤ ENNReal.ofReal (C*r^d)) :
    d ≤ lowerCorrelationDimension μ := by
  have hdiag : ∀ᵐ z ∂differenceLaw μ, z ≠ 0 := by
    simpa only [ae_iff, not_not, ofPred_eq_eq_singleton] using no_atom_of_ball_growth hd hp
  by_contra! hlt
  obtain ⟨s, hlow, hsd⟩ := exists_between (max_lt hlt hd)
  have hs : 0 < s := (le_max_right _ _).trans_lt hlow
  have hi := integrable_inverse_power_of_ball_growth hs hsd hC hp
  let c : ℝ := -(2*Real.pi)
  have hc : c ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (by norm_num) Real.pi_ne_zero)
  let K := 2 * |c| ^ (-s) * ∫ z, |z| ^ (-s) ∂differenceLaw μ
  have hle : s ≤ lowerCorrelationDimension μ := by
    apply le_csSup (a := s)
    · exact ⟨1, fun t ht => ht.2.1.le⟩
    · refine ⟨hs.le, hsd.trans_le hd1, max K 1, zero_lt_one.trans_le (le_max_right _ _),
        1, zero_lt_one, ?_⟩
      intro R hR
      have h := fourier_band_le_of_pair_energy μ hc hs.le (hsd.trans_le hd1).le
        (zero_lt_one.trans_le hR) hdiag hi
      exact h.trans (mul_le_mul_of_nonneg_right (le_max_left K 1) (by positivity))
  exact (not_lt_of_ge hle) ((le_max_left _ _).trans_lt hlow)

/-- A standard mass bound on the input supplies the required close-pair estimate. -/
theorem lowerCorrelationDimension_ge_of_ball_growth
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {d C : ℝ}
    (hd : 0 < d) (hd1 : d ≤ 1) (hC : 0 ≤ C)
    (hb : ∀ x r, 0 < r → μ (Metric.ball x r) ≤ ENNReal.ofReal (C*r^d)) :
    d ≤ lowerCorrelationDimension μ :=
  lowerCorrelationDimension_ge_of_close_pairs μ hd hd1 hC
    (fun r hr => close_pairs_le_of_ball_bound μ (fun x => hb x r hr))

/-- The endpoint 1 is the supremum, even though equation (2.1) ranges over s < 1. -/
theorem lowerCorrelationDimension_le_one (μ : Measure ℝ) : lowerCorrelationDimension μ ≤ 1 := by
  unfold lowerCorrelationDimension
  apply Real.sSup_le
  · exact fun t ht => ht.2.1.le
  · norm_num

/-- Lebesgue measure restricted to a unit segment has the full exponent. -/
theorem unit_interval_correlationDimension :
    lowerCorrelationDimension (volume.restrict (Icc (0 : ℝ) 1)) = 1 := by
  let μ : Measure ℝ := volume.restrict (Icc 0 1)
  have : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Icc]⟩
  apply le_antisymm (lowerCorrelationDimension_le_one _) (lowerCorrelationDimension_ge_of_ball_growth
    μ (d := 1) (C := 2) zero_lt_one le_rfl (by norm_num) ?_)
  intro x r _
  simpa [μ, Real.volume_ball] using
    (Measure.restrict_le_self (μ := (volume : Measure ℝ)) (s := Icc 0 1) (Metric.ball x r))

/-- An atom has exponent zero for the paper's definition, at every location. -/
theorem dirac_correlationDimension (a : ℝ) : lowerCorrelationDimension (Measure.dirac a) = 0 := by
  apply le_antisymm
  · apply Real.sSup_le _ le_rfl
    rintro s ⟨hs, _, C, hC, R₀, hR₀, hb⟩
    by_contra! hspos
    obtain ⟨R, hR₁, hR₂⟩ := Filter.Eventually.exists
      ((Filter.eventually_ge_atTop R₀).and
       ((tendsto_rpow_atTop hspos).eventually_gt_atTop C))
    have hR := hR₀.trans_le hR₁
    have h := hb R hR₁
    rw [dirac_fourier_band a _ hR] at h
    have hrpow : R^(1-s)*R^s = R := by
      rw [← Real.rpow_add hR]; simp
    have hh := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hR.le s)
    rw [mul_assoc C, hrpow] at hh
    nlinarith [mul_pos hR (sub_pos.mpr hR₂), Real.rpow_pos_of_pos hR s]
  · apply le_csSup
    · exact ⟨1, fun t ht => ht.2.1.le⟩
    · refine ⟨le_rfl, zero_lt_one, 2, by norm_num, 1, zero_lt_one, ?_⟩
      intro R hR
      rw [dirac_fourier_band a _ (zero_lt_one.trans_le hR)]
      simp

#print axioms lowerCorrelationDimension_ge_of_close_pairs
#print axioms lowerCorrelationDimension_ge_of_ball_growth
#print axioms lowerCorrelationDimension_le_one
#print axioms unit_interval_correlationDimension
#print axioms dirac_correlationDimension

end BanajiYu
