import PhysicalWindows
import FourierPairs

/-! A common constant in the Fourier bound for an entire family of thick
laws. A strict loss in the exponent makes the inverse-power tail integrable. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace BanajiYu.Continue45

/-- The constant is chosen before the probability. It therefore applies to
every phase, prefix and nearby direction with the same ball-growth bound. -/
theorem uniform_inverse_power {s d C : ℝ} (hs : 0 < s) (hsd : s < d) (hC : 0 ≤ C) :
    ∃ A > (0:ℝ), ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
      (∀ r > 0, ν (Metric.ball 0 r) ≤ ENNReal.ofReal (C*r^d)) →
      (∫ z, |z|^(-s) ∂ν) ≤ A := by
  let p := (-s)⁻¹*d
  let tail := ∫⁻ t in Ioi (1:ℝ), ENNReal.ofReal (C*t^p)
  have hexp : p < -1 := by
    dsimp [p]
    rw [inv_neg,neg_mul,neg_lt_neg_iff,← div_eq_inv_mul]
    exact (one_lt_div hs).mpr hsd
  have hi : IntegrableOn (fun t : ℝ => C*t^p) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt hexp zero_lt_one).const_mul C
  have finite : 1 + tail ≠ ∞ := by
    apply (ENNReal.add_lt_top.mpr ⟨by simp,?_⟩).ne
    apply (hasFiniteIntegral_iff_ofReal ?_).1 hi.hasFiniteIntegral
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    exact mul_nonneg hC (Real.rpow_nonneg (zero_lt_one.trans ht).le _)
  refine ⟨(1+tail).toReal+1,by positivity,?_⟩
  intro ν _ ball
  let f (z : ℝ) := |z|^(-s)
  have hm : Measurable f := by dsimp [f]; fun_prop
  have hpos : 0 ≤ᵐ[ν] f := ae_of_all _ fun z => Real.rpow_nonneg (abs_nonneg z) _
  have bound : (∫⁻ z, ENNReal.ofReal (f z) ∂ν) ≤ 1 + tail := by
    rw [lintegral_eq_lintegral_meas_lt ν hpos hm.aemeasurable,
      ← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
    let D (t : ℝ) := ν {z | t < f z}
    refine (lintegral_union_le D (Ioc 0 1) (Ioi 1)).trans (add_le_add ?_ ?_)
    · have h := lintegral_mono (μ := volume.restrict (Ioc (0:ℝ) 1))
        (fun t => (measure_mono (subset_univ _) : D t ≤ ν univ))
      simpa using h
    · apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      have ht0 : 0 < t := zero_lt_one.trans ht
      calc D t ≤ ν (Metric.ball 0 (t^(-s)⁻¹)) := by
             apply measure_mono
             intro z hz
             change t < |z|^(-s) at hz
             have hz0 : z ≠ 0 := by
               rintro rfl
               simp [Real.zero_rpow (neg_ne_zero.mpr hs.ne')] at hz
               linarith
             rw [Metric.mem_ball,Real.dist_eq,sub_zero]
             exact (Real.lt_rpow_inv_iff_of_neg (abs_pos.mpr hz0) ht0 (neg_lt_zero.mpr hs)).2 hz
           _ ≤ _ := by
             simpa only [p,← Real.rpow_mul ht0.le] using ball (t^(-s)⁻¹) (Real.rpow_pos_of_pos ht0 _)
  change (∫ z, f z ∂ν) ≤ _
  rw [integral_eq_lintegral_of_nonneg_ae hpos hm.aestronglyMeasurable]
  exact (ENNReal.toReal_mono finite bound).trans (by linarith)

/-- The phase-uniform difference-window estimate gives the uniform Fourier
bound (2) for every frequency band, with any strict exponent loss. -/
theorem uniform_window_fourier {s d C : ℝ} (hs : 0 < s) (hsd : s < d)
    (hd : d ≤ 1) (hC : 0 ≤ C) :
    ∃ A > (0:ℝ), ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      (∀ r, 0 < r → r ≤ 1 →
        differenceLaw μ (window 0 r) ≤ ENNReal.ofReal (C*r^d)) →
      ∀ R > 0, (∫ t in Metric.ball (0:ℝ) R, ‖charFun μ t‖^2) ≤ A*R^(1-s) := by
  let M := max C 1
  have M0 : 0 ≤ M := hC.trans (le_max_left _ _)
  obtain ⟨A,hA,all⟩ := uniform_inverse_power hs hsd M0
  refine ⟨2*A,by positivity,?_⟩
  intro μ _ win R hR
  have ball (r : ℝ) (hr : 0 < r) : differenceLaw μ (Metric.ball 0 r) ≤ ENNReal.ofReal (M*r^d) := by
    by_cases hr1 : r ≤ 1
    · refine (measure_mono (show Metric.ball 0 r ⊆ window 0 r from ?_)).trans
        ((win r hr hr1).trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hr.le d))))
      intro z hz
      exact (show |z-0| < r by simpa only [Metric.mem_ball,Real.dist_eq] using hz).le
    · refine prob_le_one.trans ?_
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (one_le_mul_of_one_le_of_one_le (le_max_right C 1)
        (Real.one_le_rpow (le_of_not_ge hr1) (hs.trans hsd).le))
  have hdiag : ∀ᵐ z ∂differenceLaw μ, z ≠ 0 := by
    simpa only [ae_iff,not_not,ofPred_eq_eq_singleton] using no_atom_of_ball_growth (hs.trans hsd) ball
  have h := fourier_band_le_of_pair_energy μ (c := 1) one_ne_zero hs.le (hsd.trans_le hd).le hR hdiag
    (integrable_inverse_power_of_ball_growth hs hsd M0 ball)
  simp only [one_mul,abs_one,Real.one_rpow,mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (all _ ball) (by norm_num)) (Real.rpow_nonneg hR.le _))

#print axioms uniform_inverse_power
#print axioms uniform_window_fourier

end BanajiYu.Continue45
