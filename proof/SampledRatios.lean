import PrefixRatios
import SamplePrefixes

/-! Interval estimates for the actual stopped numerator and its local
physical rescaling. A denominator with a different word depth is allowed. -/

open MeasureTheory Set Real
open scoped ENNReal

namespace BanajiYu.Continue45

noncomputable section

theorem prefix_centers_ae {ι : Type*} [Fintype ι] (p : ι → ℝ≥0∞) (c : ι → ℝ)
    {S : Set ℝ} (hit : ∀ i,c i ∈ S) : ∀ᵐ y ∂prefixRatioLaw p c,y ∈ S := by
  apply mem_ae_iff.mpr
  simp only [prefixRatioLaw,Measure.finsetSum_apply,Measure.smul_apply,smul_eq_mul]
  apply Finset.sum_eq_zero
  intro i _
  have no : c i ∉ Sᶜ := fun e => e (hit i)
  change p i*Measure.dirac (c i) Sᶜ=0
  simp only [Measure.dirac_apply,indicator_of_notMem no,mul_zero]

theorem affine_law_ball (μ : Measure ℝ) {s C g : ℝ} (gp : 0 < g) (a : ℝ)
    (growth : ∀ y r,0 < r → μ (Metric.ball y r) ≤ ENNReal.ofReal (C*r^s))
    (y r : ℝ) (rp : 0 < r) :
    (μ.map (fun x => g*x+a)) (Metric.ball y r) ≤ ENNReal.ofReal (C*(r/g)^s) := by
  rw [Measure.map_apply (by fun_prop) Metric.isOpen_ball.measurableSet]
  refine (measure_mono ?_).trans (growth ((y-a)/g) (r/g) (div_pos rp gp))
  intro x hx
  change dist (g*x+a) y < r at hx
  apply Metric.mem_ball.mpr
  rw [Real.dist_eq] at hx ⊢
  rw [show x-(y-a)/g=(g*x+a-y)/g by field_simp; ring,abs_div,abs_of_pos gp]
  exact div_lt_div_of_pos_right hx gp

/-- The comparison uses the selected law itself for the future tail.
The outer affine map is the original localization cylinder. -/
theorem sampled_center_window {ι : Type*} [Fintype ι] (p : ι → ℝ≥0∞) (d : ι → ℝ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {s C g b H z : ℝ} (gp : 0 < g) (b0 : 0 ≤ b)
    (a : ℝ) (carried : ∀ᵐ x ∂μ, |x-z| ≤ H)
    (split : μ=∑ i,p i • μ.map (fun x => b*x+d i))
    (growth : ∀ y r,0 < r → μ (Metric.ball y r) ≤ ENNReal.ofReal (C*r^s))
    (y u : ℝ) (pos : 0 < u+g*b*H) :
    prefixRatioLaw p (fun i => g*(b*z+d i)+a) {v | |v-y| ≤ u} ≤
      ENNReal.ofReal (C*(2*(u+g*b*H)/g)^s) := by
  let crop (x : ℝ) := g*x+a
  let f (i : ι) (x : ℝ) := b*x+d i
  let tail i := μ.map (crop ∘ f i)
  have cm : Measurable crop := by dsimp [crop]; fun_prop
  have fm (i : ι) : Measurable (f i) := by dsimp [f]; fun_prop
  let (i : ι) : IsProbabilityMeasure (tail i) := Measure.isProbabilityMeasure_map (cm.comp (fm i)).aemeasurable
  have out : μ.map crop=∑ i,p i • tail i := by
    conv_lhs => rw [split,Measure.map_finset_sum' cm.aemeasurable]
    apply Finset.sum_congr rfl
    intro i _
    rw [Measure.map_smul _ cm.aemeasurable,Measure.map_map cm (fm i)]
  have close (i) : ∀ᵐ x ∂tail i, |x-(g*(b*z+d i)+a)| ≤ g*b*H := by
    apply (ae_map_iff (p := fun x => |x-(g*(b*z+d i)+a)| ≤ g*b*H)
      (cm.comp (fm i)).aemeasurable (measurableSet_le (by fun_prop) measurable_const)).mpr
    filter_upwards [carried] with x hx
    change |g*(b*x+d i)+a-(g*(b*z+d i)+a)| ≤ _
    rw [show g*(b*x+d i)+a-(g*(b*z+d i)+a)=g*b*(x-z) by ring,abs_mul,abs_of_nonneg (mul_nonneg gp.le b0)]
    exact mul_le_mul_of_nonneg_left hx (mul_nonneg gp.le b0)
  exact (prefix_center_window p _ (μ.map crop) tail out pos close y).trans
    (affine_law_ball μ gp a growth y _ (by positivity))

theorem sampled_ratio_power {k : ℕ} (J : Fin k → Type*) [∀ l,Fintype (J l)]
    (p : (l : Fin k) → J l → ℝ≥0∞) (tot : ∀ l,∑ j,p l j=1)
    (c : (l : Fin k) → J l → ℝ) (i j : Fin k) (ne : i ≠ j)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (d : J i → ℝ)
    {s C g b H z a A D K F X u : ℝ} (s0 : 0 ≤ s) (C0 : 0 ≤ C) (gp : 0 < g) (b0 : 0 ≤ b)
    (offset : ℝ) (centers : ∀ w,c i w=g*(b*z+d w)+offset)
    (carried : ∀ᵐ x ∂μ, |x-z| ≤ H) (split : μ=∑ w,p i w • μ.map (fun x => b*x+d w))
    (growth : ∀ y r,0 < r → μ (Metric.ball y r) ≤ ENNReal.ofReal (C*r^s))
    (a0 : a ≠ 0) (ap : 0 ≤ A) (aspect : D/|a| ≤ A) (den : ∀ w,c j w ≠ 0 ∧ |c j w| ≤ D)
    (X0 : 0 < X) (u0 : 0 ≤ u) (small : u ≤ K*X^(-3:ℝ)) (err : g*b*H ≤ F*X^(-3:ℝ))
    (nonempty : 0 < D/|a| * u+g*b*H) (y : ℝ) :
    prefixRatioLaw (fun w : (l : Fin k) → J l => ∏ l,p l (w l))
      (fun w => a*c i (w i)/c j (w j)) {v | |v-y| ≤ u} ≤
      ENNReal.ofReal ((C*(2*(A*K+F)/g)^s)*X^(-3*s)) := by
  have hden : ∀ᵐ v ∂prefixRatioLaw (p j) (c j),v ≠ 0 ∧ |v| ≤ D :=
    prefix_centers_ae (p j) (c j) (S := {v | v ≠ 0 ∧ |v| ≤ D}) den
  apply distinct_prefix_ratio J p tot c i j ne a0 hden
  intro t
  rw [show c i=(fun w => g*(b*z+d w)+offset) from funext centers]
  refine (sampled_center_window (p i) d μ gp b0 offset carried split growth t _ nonempty).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have inner : D/|a| * u+g*b*H ≤ (A*K+F)*X^(-3:ℝ) := by
    have h := add_le_add ((mul_le_mul_of_nonneg_right aspect u0).trans (mul_le_mul_of_nonneg_left small ap)) err
    linarith only [h]
  have scale : 2*(D/|a| * u+g*b*H)/g ≤ (2*(A*K+F)/g)*X^(-3:ℝ) := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left inner (by norm_num : (0:ℝ) ≤ 2)) gp.le).trans_eq ?_
    ring
  have plus : 0 ≤ 2*(A*K+F)/g := by
    have h := (nonempty.trans_le inner)
    have : 0 < A*K+F := pos_of_mul_pos_left h (Real.rpow_nonneg X0.le _)
    positivity
  have h := Real.rpow_le_rpow (show 0 ≤ 2*(D/|a| * u+g*b*H)/g by positivity) scale s0
  rw [Real.mul_rpow plus (Real.rpow_nonneg X0.le _),← Real.rpow_mul X0.le] at h
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h C0

#print axioms sampled_center_window
#print axioms sampled_ratio_power

end
end BanajiYu.Continue45
