import NativeMapCompat
import PairDimension

open Set MeasureTheory
open scoped ENNReal

namespace BanajiYu

/-- A change of affine coordinates preserves the exact stationary law and weights. -/
theorem SelfSimilarLaw.affine_image {μ : Measure ℝ} (hμ : SelfSimilarLaw μ)
    {a : ℝ} (ha : a ≠ 0) (b : ℝ) : SelfSimilarLaw (μ.map (fun x => a*x+b)) := by
  obtain ⟨hprob, S, w, hw, hsum, hstat⟩ := hμ
  have hmeas : Measurable (fun x : ℝ => a*x+b) := by fun_prop
  let T : Similarities := {
    count := S.count
    slope := S.slope
    offset := fun i => a*S.offset i + b - S.slope i*b
    contracting := S.contracting
    noCommonFixedPoint := by
      rintro ⟨y, hy⟩
      apply S.noCommonFixedPoint
      refine ⟨(y-b)/a, fun i => ?_⟩
      field_simp
      linarith [hy i] }
  have hS (i) : Measurable (S.act i) := by unfold Similarities.act; fun_prop
  have hT (i) : Measurable (T.act i) := by unfold Similarities.act; fun_prop
  refine ⟨Measure.isProbabilityMeasure_map hmeas.aemeasurable, T, w, hw, hsum, ?_⟩
  conv_lhs => rw [hstat, Measure.map_finset_sum' hmeas.aemeasurable]
  apply Finset.sum_congr rfl
  intro i _
  rw [Measure.map_smul _ hmeas.aemeasurable, Measure.map_map hmeas (hS i),
    Measure.map_map (hT i) hmeas]
  congr 2
  funext x
  dsimp [Similarities.act, T]
  ring

/-- Translation of a measure changes only the Fourier phase. -/
theorem lowerCorrelationDimension_translate (μ : Measure ℝ) (b : ℝ) :
    lowerCorrelationDimension (μ.map (· + b)) = lowerCorrelationDimension μ := by
  have h (t : ℝ) : ‖charFun (μ.map (· + b)) t‖ = ‖charFun μ t‖ := by
    rw [charFun_map_add_const, norm_mul, Complex.norm_exp]
    simp
  unfold lowerCorrelationDimension
  simp_rw [h]

/-- An affine image of a ball-growth measure again has ball growth of the same
exponent. This allows the normalized unit interval to be put back inside A. -/
theorem ball_growth_affine {μ : Measure ℝ} {d C a : ℝ} (ha : a ≠ 0) (b : ℝ)
    (hb : ∀ x r, 0 < r → μ (Metric.ball x r) ≤ ENNReal.ofReal (C*r^d)) :
    ∀ x r, 0 < r → μ.map (fun y => a*y+b) (Metric.ball x r) ≤
      ENNReal.ofReal ((C*(|a|⁻¹)^d)*r^d) := by
  intro x r hr
  rw [Measure.map_apply (by fun_prop) Metric.isOpen_ball.measurableSet]
  have heq : (fun y : ℝ => a*y+b) ⁻¹' Metric.ball x r = Metric.ball ((x-b)/a) (r/|a|) := by
    ext y
    rw [mem_preimage, Metric.mem_ball, Metric.mem_ball, Real.dist_eq, Real.dist_eq,
      lt_div_iff₀ (abs_pos.mpr ha), ← abs_mul]
    field_simp
    ring
  rw [heq]
  convert! hb ((x-b)/a) (r/|a|) (div_pos hr (abs_pos.mpr ha)) using 1
  rw [div_eq_mul_inv, Real.mul_rpow hr.le (inv_nonneg.mpr (abs_nonneg _))]
  ring

#print axioms SelfSimilarLaw.affine_image
#print axioms lowerCorrelationDimension_translate
#print axioms ball_growth_affine

end BanajiYu
