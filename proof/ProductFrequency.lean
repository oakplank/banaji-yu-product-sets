import ProjectionSplit
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-! Multiplication contributes a common positive scalar to the reciprocal
gradient. Keep this scalar in the Fourier frequency change. -/

open MeasureTheory Real Set
open scoped ENNReal Pointwise

namespace BanajiYu.Continue45

noncomputable section

theorem real_ball_energy (μ : Measure ℝ) [IsProbabilityMeasure μ] (U : ℝ) :
    bandEnergy μ (Metric.ball 0 U)=ENNReal.ofReal (∫ t in Metric.ball (0:ℝ) U,‖charFun μ t‖^2) := by
  let S := Metric.ball (0:ℝ) U
  have bound : (∫⁻ t in S,ENNReal.ofReal (‖charFun μ t‖^2)) ≤ volume S := by
    calc _ ≤ ∫⁻ _ in S,(1:ℝ≥0∞) := lintegral_mono fun t => by
              rw [← ENNReal.ofReal_one]; apply ENNReal.ofReal_le_ofReal
              exact pow_le_one₀ (norm_nonneg _) (norm_charFun_le_one _)
         _ = volume S := by simp
  have hm : AEStronglyMeasurable (fun t : ℝ => ‖charFun μ t‖^2) (volume.restrict S) :=
    ((continuous_charFun (μ := μ)).norm.pow 2).aestronglyMeasurable
  change _=ENNReal.ofReal (∫ t in S,‖charFun μ t‖^2)
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (fun t => sq_nonneg (‖charFun μ t‖))) hm,
    ENNReal.ofReal_toReal (bound.trans_lt measure_ball_lt_top).ne]
  rfl

theorem axes_scalar_map {k : ℕ} (μ : Fin k → Measure ℝ) (v : Fin k → ℝ) (a : ℝ) :
    projectedAxes μ (fun i => a*v i)=(projectedAxes μ v).map (a*·) := by
  unfold projectedAxes
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  change ∑ i,a*v i*x i=a*∑ i,v i*x i
  simp only [Finset.mul_sum,mul_assoc]

theorem scaled_ball_energy (μ : Measure ℝ) [IsProbabilityMeasure μ] {ε a lo hi B : ℝ}
    (ε0 : 0 ≤ ε) (lo0 : 0 < lo) (lower : lo ≤ a) (upper : a ≤ hi) (B0 : 0 ≤ B)
    (thick : ∀ Y > (0:ℝ), (∫ t in Metric.ball (0:ℝ) Y,‖charFun μ t‖^2) ≤ B*Y^ε)
    (U : ℝ) (U0 : 0 < U) :
    bandEnergy (μ.map (a*·)) (Metric.ball 0 U) ≤ ENNReal.ofReal ((lo⁻¹*B*hi^ε)*U^ε) := by
  have a0 := lo0.trans_le lower
  let : IsProbabilityMeasure (μ.map (a*·)) := Measure.isProbabilityMeasure_map (by fun_prop)
  rw [real_ball_energy]
  apply ENNReal.ofReal_le_ofReal
  simp only [charFun_map_mul]
  have scale := Measure.setIntegral_comp_smul_of_pos volume (fun t : ℝ => ‖charFun μ t‖^2)
    (Metric.ball (0:ℝ) U) a0
  simp only [Module.finrank_self,pow_one,smul_eq_mul,smul_ball a0.ne',mul_zero,Real.norm_of_nonneg a0.le] at scale
  rw [scale]
  refine (mul_le_mul_of_nonneg_left (thick (a*U) (mul_pos a0 U0)) (inv_nonneg.mpr a0.le)).trans ?_
  rw [Real.mul_rpow a0.le U0.le]
  have ha := inv_anti₀ lo0 lower
  have hb := Real.rpow_le_rpow a0.le upper ε0
  calc _ = (a⁻¹*B*a^ε)*U^ε := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right ha B0) hb
         (Real.rpow_nonneg a0.le _) (by positivity)) (Real.rpow_nonneg U0.le _)

theorem product_thick_energy {k : ℕ} (σ η : Fin k → Measure ℝ) [∀ i,IsProbabilityMeasure (σ i)]
    [∀ i,IsProbabilityMeasure (η i)] (v : Fin k → ℝ) (i j : Fin k) {ε a lo hi B : ℝ}
    (ε0 : 0 ≤ ε) (lo0 : 0 < lo) (lower : lo ≤ a) (upper : a ≤ hi) (B0 : 0 ≤ B)
    (thick : ∀ Y > (0:ℝ), (∫ t in Metric.ball (0:ℝ) Y,‖charFun (projectedAxes η v) t‖^2) ≤ B*Y^ε)
    (U : ℝ) (U0 : 0 < U) :
    bandEnergy (residualAxes σ η (fun l => a*v l) i j) (Metric.ball 0 U) ≤
      ENNReal.ofReal ((lo⁻¹*B*hi^ε)*U^ε) := by
  refine (residual_band_le σ η _ i j _).trans ?_
  rw [axes_scalar_map]
  exact scaled_ball_energy _ ε0 lo0 lower upper B0 thick U U0

#print axioms real_ball_energy
#print axioms scaled_ball_energy
#print axioms product_thick_energy

end
end BanajiYu.Continue45
