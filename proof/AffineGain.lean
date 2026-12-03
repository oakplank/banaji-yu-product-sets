import MiddleBand
import BandPowers
import SpectralMixture

/-! All cutoffs, translations and finite prefix types can change with the
physical scale. The sparse constants are fixed before making these choices. -/

open MeasureTheory Set Real
open scoped ENNReal

namespace BanajiYu.Continue45

noncomputable section

instance reservedAffine_probability (μ ν σ : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure σ] (a b c : ℝ) :
    IsProbabilityMeasure (reservedAffine μ ν σ a b c) := by
  let : IsProbabilityMeasure (ν.map (a*·)) := Measure.isProbabilityMeasure_map (by fun_prop)
  let : IsProbabilityMeasure (σ.map (b*·)) := Measure.isProbabilityMeasure_map (by fun_prop)
  unfold reservedAffine
  exact Measure.isProbabilityMeasure_map (by fun_prop)

private theorem thick_dominates_ball {ι : Type*} [Fintype ι] (p : ι → ℝ≥0∞)
    (total : ∑ i,p i=1) (μ : ι → Measure ℝ) [∀ i,IsProbabilityMeasure (μ i)]
    (ν σ : Measure ℝ) [IsProbabilityMeasure ν] [IsProbabilityMeasure σ] (a b c : ι → ℝ)
    {R : ℝ} {E : ℝ≥0∞} (size : ∀ i, bandEnergy (μ i) (Metric.ball 0 R) ≤ E) :
    prefixSpectrum p (fun i => reservedAffine (μ i) ν σ (a i) (b i) (c i)) (Metric.ball 0 R) ≤ E := by
  classical
  rw [prefixSpectrum_apply p _ Metric.isOpen_ball.measurableSet]
  have h := reserved_prefix_band_energy p total ∅ (M := 0) (by simp) μ ν σ a b c
    Metric.isOpen_ball.measurableSet size (τ := 1) (fun i _ t _ => Or.inl (norm_charFun_le_one _))
  simpa only [one_pow,ENNReal.ofReal_one,add_zero,one_mul] using h

theorem affine_prefix_box_gain (ν σ : Measure ℝ) [IsProbabilityMeasure ν] [IsProbabilityMeasure σ]
    (sp₁ : SparseBands ν) (sp₂ : SparseBands σ) {s D L : ℝ} (s0 : 0 < s) (D0 : 0 ≤ D) :
    ∃ ε ∈ Ioo (0:ℝ) 1, ∃ κ > (0:ℝ), ∃ H > (0:ℝ), ∃ J > (0:ℝ), ∃ C > (0:ℝ),
    ∀ X ≥ (1:ℝ), let U := X^(4:ℝ); let V := X^(3:ℝ); let T := X^(5:ℝ)
    ∀ {ι : Type*} [Fintype ι] (p : ι → ℝ), (∀ i,0 < p i) → (∑ i,p i=1) →
    ∀ (μ : ι → Measure ℝ) [∀ i,IsProbabilityMeasure (μ i)] (a b c w : ι → ℝ),
    let Z i := reservedAffine (μ i) ν σ (a i) (b i) (c i)
    ∀ {R B F K : ℝ}, 0 < R → H ≤ R/2 → 0 ≤ B → 0 ≤ F → 0 ≤ K →
    (∀ i,b i=w i*a i) → (∀ i, |w i| ≤ L) →
    (∀ i,∀ t ∈ frequencyAnnulus V T,R ≤ |a i*t| ∧ |a i*t| ≤ D*T ∧ |b i*t| ≤ D*T) →
    (∀ z : ℝ, prefixRatioLaw (fun i => ENNReal.ofReal (p i)) w {v | |v-z| ≤ 2*(L*H+J)/R} ≤
      ENNReal.ofReal (F*X^(-3*s))) →
    (∀ i,∀ Y > (0:ℝ), bandEnergy (μ i) (Metric.ball 0 Y) ≤ ENNReal.ofReal (B*Y^ε)) →
    (∀ i, ∀ᵐ z ∂Z i, |z| ≤ K) →
    ∀ S : ι → Set ℝ, (∀ i,MeasurableSet (S i)) →
    (∑ i,p i*|((Z i) ∗ centeredBox (1/U)).real (S i)-((Z i) ∗ centeredBox ((1/U)/2)).real (S i)|)^2 ≤
      (2*(K+1))*((1/(2*π))*((41*B+4*C*F*B)*X^(-κ))) := by
  obtain ⟨H,H0,J,J0,γ,γ0,C,C0,middle⟩ := sparse_middle_energy ν σ sp₁ sp₂ (L := L) (show 0 < s/10 by positivity) D0
  obtain ⟨ε,he,κ,κ0,powers⟩ := box_power_budget s0 γ0
  refine ⟨ε,he,κ,κ0,H,H0,J,J0,C,C0,?_⟩
  intro X X1 U V T
  have X0 : 0 < X := zero_lt_one.trans_le X1
  have U1 : 1 ≤ U := one_le_rpow X1 (by norm_num)
  have V0 : 0 < V := rpow_pos_of_pos X0 _
  have T1 : 1 ≤ T := one_le_rpow X1 (by norm_num)
  have U0 : 0 < U := zero_lt_one.trans_le U1
  have T0 : 0 < T := zero_lt_one.trans_le T1
  intro ι _ p pp total μ _ a b c w Z R B F K R0 hs B0 F0 K0 ratio lim geom frost thick support S hS
  let P i := ENNReal.ofReal (p i)
  have sumP : ∑ i,P i=1 := by
    rw [← ENNReal.ofReal_one,← total,ENNReal.ofReal_sum_of_nonneg (fun i _ => (pp i).le)]
  have all (Y) (Y0 : 0 < Y) : prefixSpectrum P Z (Metric.ball 0 Y) ≤ ENNReal.ofReal (B*Y^ε) :=
    thick_dominates_ball P sumP μ ν σ a b c (fun i => thick i Y Y0)
  have meas : MeasurableSet (frequencyAnnulus V T) :=
    (measurableSet_le measurable_const continuous_abs.measurable).inter
      (measurableSet_lt continuous_abs.measurable measurable_const)
  have sub : frequencyAnnulus V T ⊆ Metric.ball 0 T := fun t h => Metric.mem_ball.mpr (by simpa [Real.dist_eq] using h.2)
  let M := ((T^(-γ))^2 + C*T^(2*(s/10))*(F*X^(-3*s)))*(B*T^ε)
  have wb : prefixSpectrum P Z (frequencyAnnulus V T) ≤ ENNReal.ofReal M := by
    rw [prefixSpectrum_apply P Z meas]
    have h := middle T T1 P sumP μ a b c w meas R0 hs ratio lim geom frost
      (fun i => (lintegral_mono_set (f := fun t => ENNReal.ofReal (‖charFun (μ i) t‖^2)) sub).trans (thick i T T0))
    convert h using 1
    dsimp [M]
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity : 0 ≤ C*T^(2*(s/10)))]
  have high (n : ℕ) : prefixSpectrum P Z (Metric.ball 0 ((2:ℝ)^(n+1)*T)) ≤ ENNReal.ofReal ((2:ℝ)^(n+1)*(B*T^ε)) := by
    refine (all _ (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
    have factor : 1 ≤ (2:ℝ)^(n+1) := one_le_pow₀ (by norm_num)
    have e := rpow_le_rpow_of_exponent_le factor he.2.le
    rw [rpow_one] at e
    rw [mul_rpow (by positivity) T0.le]
    calc _ = ((2:ℝ)^(n+1))^ε*(B*T^ε) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right e (by positivity)
  have combined := box_three_bands (prefixSpectrum P Z) U0 V0 T0
    (show 0 ≤ B*V^ε by positivity) (show 0 ≤ M by dsimp [M]; positivity)
    (show 0 ≤ B*T^ε by positivity) (all V V0) wb high
  rw [prefixSpectrum_energy] at combined
  exact prefix_box_mass p pp total Z K0 support (by positivity) ((one_div_le_one_div_of_le zero_lt_one U1).trans_eq (by norm_num))
    (by positivity) (combined.trans (ENNReal.ofReal_le_ofReal (powers X X1 B C F B0 C0.le F0))) S hS

#print axioms affine_prefix_box_gain

end
end BanajiYu.Continue45
