import BoxSpatial
import BoxBands
import SparseRatios
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul

/-! The band masses are averaged squared transforms of the individual
prefix laws. Each spatial test set may depend on its prefix. -/

open MeasureTheory Set Real
open scoped ENNReal

namespace BanajiYu.Continue45

noncomputable section

def prefixSpectrum {ι : Type*} [Fintype ι] (p : ι → ℝ≥0∞) (μ : ι → Measure ℝ) : Measure ℝ :=
  ∑ i,p i • volume.withDensity (fun t => ENNReal.ofReal (‖charFun (μ i) t‖^2))

theorem prefixSpectrum_apply {ι : Type*} [Fintype ι] (p : ι → ℝ≥0∞) (μ : ι → Measure ℝ)
    {S : Set ℝ} (hs : MeasurableSet S) : prefixSpectrum p μ S=∑ i,p i*bandEnergy (μ i) S := by
  simp only [prefixSpectrum,Measure.finsetSum_apply,Measure.smul_apply,smul_eq_mul,withDensity_apply _ hs,bandEnergy]

def signedBoxEnergy (μ : Measure ℝ) (r : ℝ) :=
  ∫⁻ t,ENNReal.ofReal (‖charFun μ t‖^2*(boxMultiplier (r*t))^2)

theorem prefixSpectrum_energy {ι : Type*} [Fintype ι] (p : ι → ℝ≥0∞)
    (μ : ι → Measure ℝ) [∀ i,IsProbabilityMeasure (μ i)] (U : ℝ) :
    (∫⁻ t,ENNReal.ofReal ((boxMultiplier (t/U))^2) ∂(prefixSpectrum p μ)) =
      ∑ i,p i*signedBoxEnergy (μ i) (1/U) := by
  have mc : Continuous (fun t : ℝ => boxMultiplier (t/U)) := by
    unfold boxMultiplier
    exact (continuous_sinc.comp (continuous_id.div_const U)).sub
      (continuous_sinc.comp ((continuous_id.div_const U).div_const 2))
  simp only [prefixSpectrum,lintegral_finsetSum_measure,lintegral_smul_measure,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  have hf : Measurable (fun t : ℝ => ENNReal.ofReal (‖charFun (μ i) t‖^2)) :=
    (((continuous_charFun (μ := μ i)).norm.pow 2).measurable.ennreal_ofReal)
  have hg : Measurable (fun t : ℝ => ENNReal.ofReal ((boxMultiplier (t/U))^2)) :=
    (mc.pow 2).measurable.ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul volume hf hg]
  unfold signedBoxEnergy
  apply lintegral_congr
  intro t
  dsimp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (sq_nonneg _),one_div,div_eq_inv_mul]

/-- Converting frequency energy into mass on test sets costs one square
root even when the test set is different for each prefix. -/
theorem prefix_box_mass {ι : Type*} [Fintype ι] (p : ι → ℝ) (pp : ∀ i,0 < p i)
    (total : ∑ i,p i=1) (μ : ι → Measure ℝ) [∀ i,IsProbabilityMeasure (μ i)] {H r W : ℝ}
    (H0 : 0 ≤ H) (carried : ∀ i,∀ᵐ x ∂μ i, |x| ≤ H) (hr : 0 < r) (r1 : r ≤ 1) (W0 : 0 ≤ W)
    (energy : (∑ i,ENNReal.ofReal (p i)*signedBoxEnergy (μ i) r) ≤ ENNReal.ofReal W)
    (S : ι → Set ℝ) (hS : ∀ i,MeasurableSet (S i)) :
    (∑ i,p i*|(μ i ∗ centeredBox r).real (S i)-(μ i ∗ centeredBox (r/2)).real (S i)|)^2 ≤
      (2*(H+1))*((1/(2*π))*W) := by
  let C := 2*(H+1)*(1/(2*π))
  have C0 : 0 ≤ C := by dsimp [C]; positivity
  let q i := signedBoxEnergy (μ i) r
  let d i := |(μ i ∗ centeredBox r).real (S i)-(μ i ∗ centeredBox (r/2)).real (S i)|
  have pf (i) : ENNReal.ofReal (p i)*q i ≠ ∞ :=
    ((Finset.single_le_sum (fun j _ => (bot_le : 0 ≤ ENNReal.ofReal (p j)*q j)) (Finset.mem_univ i)).trans_lt
      (energy.trans_lt ENNReal.ofReal_lt_top)).ne
  have qf (i) : q i ≠ ∞ := by
    intro h
    have wrong := pf i
    rw [h,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (pp i)).ne'] at wrong
    exact wrong rfl
  have d2 (i) : (d i)^2 ≤ C*(q i).toReal := by
    have h := box_set_difference (μ i) H0 (carried i) hr r1 ENNReal.toReal_nonneg
      (Q := (q i).toReal) (s := S i) (by exact le_of_eq (ENNReal.ofReal_toReal (qf i)).symm) (hS i)
    simpa only [C,mul_assoc] using h
  have sumq : (∑ i,p i*(q i).toReal) ≤ W := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top energy
    rw [ENNReal.toReal_sum (fun i _ => pf i),ENNReal.toReal_ofReal W0] at h
    simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (pp _).le] using h
  have dpos (i : ι) : 0 ≤ d i := by dsimp only [d]; exact abs_nonneg _
  have j := (convexOn_pow (𝕜 := ℝ) 2).map_sum_le (p := d) (fun i _ => (pp i).le) total
    (fun i _ => Set.mem_Ici.mpr (dpos i))
  change (∑ i,p i*d i)^2 ≤ _
  calc
    _ ≤ ∑ i,p i*(d i)^2 := j
    _ ≤ ∑ i,p i*(C*(q i).toReal) := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (d2 i) (pp i).le
    _ = C*(∑ i,p i*(q i).toReal) := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    _ ≤ C*W := mul_le_mul_of_nonneg_left sumq C0
    _ = _ := by dsimp [C]; ring

#print axioms prefixSpectrum_apply
#print axioms prefixSpectrum_energy
#print axioms prefix_box_mass

end
end BanajiYu.Continue45
