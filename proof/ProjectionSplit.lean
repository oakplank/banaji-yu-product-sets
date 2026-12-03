import AffineGain
import ReservedWindows
import Mathlib.Probability.Independence.CharacteristicFunction

/-! A normalized physical affine tail is a sum of independent coordinates.
Factor out exactly two reserved laws and control every other factor. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace BanajiYu.Continue45

noncomputable section

theorem projectedAxes_charFun {k : ℕ} (μ : Fin k → Measure ℝ) [∀ i,IsProbabilityMeasure (μ i)]
    (v : Fin k → ℝ) (t : ℝ) : charFun (projectedAxes μ v) t=∏ i,charFun (μ i) (v i*t) := by
  let T (i : Fin k) := fun x : ℝ => v i*x
  have m (i) : Measurable (T i) := by dsimp [T]; fun_prop
  let (i : Fin k) : IsProbabilityMeasure ((μ i).map (T i)) := Measure.isProbabilityMeasure_map (m i).aemeasurable
  let f (x : Fin k → ℝ) := ∑ i,x i
  have fm : Measurable f := by dsimp [f]; fun_prop
  have eq : projectedAxes μ v=(Measure.pi (fun i => (μ i).map (T i))).map f := by
    rw [← Measure.pi_map_pi (fun i => (m i).aemeasurable),Measure.map_map fm (by fun_prop)]
    rfl
  rw [eq]
  change charFun ((Measure.pi (fun i => (μ i).map (T i))).map (fun x => ∑ i,x i)) t=_
  rw [charFun_map_sum_pi_eq_prod]
  simp only [Finset.prod_apply,T,charFun_map_mul]

def residualAxes {k : ℕ} (σ η : Fin k → Measure ℝ) (v : Fin k → ℝ) (i j : Fin k) :=
  projectedAxes η v ∗ projectedAxes σ (fun l => if l=i ∨ l=j then 0 else v l)

instance {k : ℕ} (σ η : Fin k → Measure ℝ) [∀ l,IsProbabilityMeasure (σ l)]
    [∀ l,IsProbabilityMeasure (η l)] (v : Fin k → ℝ) (i j : Fin k) :
    IsProbabilityMeasure (residualAxes σ η v i j) := by unfold residualAxes; infer_instance

theorem projected_reserved_axes {k : ℕ} (σ η : Fin k → Measure ℝ)
    [∀ l,IsProbabilityMeasure (σ l)] [∀ l,IsProbabilityMeasure (η l)] (v : Fin k → ℝ)
    (i j : Fin k) (ne : i ≠ j) :
    projectedAxes (fun l => σ l ∗ η l) v =
      reservedAffine (residualAxes σ η v i j) (σ i) (σ j) (v i) (v j) 0 := by
  apply Measure.ext_of_charFun
  funext t
  let f l := charFun (σ l) (v l*t)
  let g (l : Fin k) := charFun (σ l) ((if l=i ∨ l=j then 0 else v l)*t)
  let s := (Finset.univ.erase i).erase j
  have hi : i ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ i
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨ne.symm,Finset.mem_univ _⟩
  have rest : ∏ l ∈ s,g l=∏ l ∈ s,f l := by
    apply Finset.prod_congr rfl
    intro l hl
    have u := Finset.mem_erase.mp hl
    have z := Finset.mem_erase.mp u.2
    simp only [g,f,z.1,u.1,or_self,ite_false]
  have split (w : Fin k → ℂ) : ∏ l,w l=((∏ l ∈ s,w l)*w j)*w i := by
    rw [Finset.prod_erase_mul _ _ hj,Finset.prod_erase_mul _ _ hi]
  have gi : g i=1 := by simp [g]
  have gj : g j=1 := by simp [g]
  have bits : ∏ l,f l=(∏ l,g l)*f i*f j := by
    rw [split f,split g,rest,gi,gj]; ring
  rw [projectedAxes_charFun,reservedAffine,charFun_map_add_const,charFun_conv,charFun_conv,
    charFun_map_mul,charFun_map_mul,residualAxes,charFun_conv,projectedAxes_charFun,projectedAxes_charFun]
  simp only [charFun_conv,Finset.prod_mul_distrib,inner_zero_left,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one]
  change (∏ l,f l)*(∏ l,charFun (η l) (v l*t))= _
  rw [bits]
  dsimp only [f,g]
  ring

theorem residual_band_le {k : ℕ} (σ η : Fin k → Measure ℝ)
    [∀ l,IsProbabilityMeasure (σ l)] [∀ l,IsProbabilityMeasure (η l)] (v : Fin k → ℝ)
    (i j : Fin k) (S : Set ℝ) :
    bandEnergy (residualAxes σ η v i j) S ≤ bandEnergy (projectedAxes η v) S := by
  apply lintegral_mono
  intro t
  apply ENNReal.ofReal_le_ofReal
  rw [residualAxes,charFun_conv,norm_mul]
  apply pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_charFun_le_one _)

#print axioms projectedAxes_charFun
#print axioms projected_reserved_axes
#print axioms residual_band_le

end
end BanajiYu.Continue45
