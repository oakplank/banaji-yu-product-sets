import PhysicalMoments
import MomentComparison

/-! Integer phase crossings and small changes of the lifted coefficients
control the moments of the actual projected laws at every order q ≥ 1. -/

open MeasureTheory Set FractalGeometry FractalGeometry.Lq
open scoped ENNReal

namespace BanajiYu.Continue45

noncomputable section

private theorem moment_of_translated_prefix {J : Type*} [Fintype J] (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (w : J → ℝ≥0∞) (y : J → ℝ)
    (split : μ = ∑ j,w j • ν.map (fun x => 1*x+y j)) (z : J) {q : ℝ} (hq : 1 ≤ q) (m : ℕ) :
    (w z).toReal^q*lqSum ν q m ≤ 4^q*lqSum μ q m ∧ lqSum μ q m ≤ 4^q*lqSum ν q m := by
  classical
  have weights : ∑ j,w j=1 := by
    have eq := congrArg (fun η : Measure ℝ => η univ) split
    have full (j : J) : (ν.map (fun x => 1*x+y j)) univ=1 := by
      rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]; simp
    simpa only [Measure.finsetSum_apply,Measure.smul_apply,smul_eq_mul,measure_univ,full,mul_one] using eq.symm
  have finite (j : J) : w j ≠ ⊤ := by
    have le : w j ≤ ∑ i,w i := Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ j)
    exact ne_of_lt ((le.trans_eq weights).trans_lt ENNReal.one_lt_top)
  have realw : ∑ j,(w j).toReal=1 := by rw [← ENNReal.toReal_sum (fun j _ => finite j),weights]; simp
  have conv (S : Finset J) :
      (atomicMeasure S (fun j => (w j).toReal) y).conv ν = ∑ j ∈ S,w j • ν.map (y j+·) := by
    unfold atomicMeasure
    induction S using Finset.induction_on with
    | empty => simp [Measure.zero_conv]
    | insert j S out ih =>
      rw [Finset.sum_insert out,Finset.sum_insert out,Measure.add_conv,Measure.conv_smul_left,
        Measure.dirac_conv,ENNReal.ofReal_toReal (finite j),ih]
  have law : (atomicMeasure Finset.univ (fun j => (w j).toReal) y).conv ν=μ := by
    rw [conv]
    simpa only [one_mul,add_comm] using split.symm
  have result := prefix_dyadic_moment Finset.univ (fun j => (w j).toReal) y
    (fun _ _ => ENNReal.toReal_nonneg) realw z (Finset.mem_univ _) ν hq m
  rwa [law] at result

theorem physical_integer_moment {k : ℕ} (I : Fin k → Type) [∀ i, Fintype (I i)]
    (μ : Fin k → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] (p : (i : Fin k) → I i → ℝ≥0∞)
    (d : (i : Fin k) → I i → ℝ) (L : Fin k → ℝ)
    (stat : ∀ i, μ i = ∑ j,p i j • (μ i).map (fun y => Real.exp (-L i)*y+d i j))
    (n : Fin k → ℕ) (z : (i : Fin k) → Fin (n i) → I i) (θ v : Fin k → ℝ)
    {q : ℝ} (hq : 1 ≤ q) (m : ℕ) :
    let E (t : Fin k → ℝ) := lqSum (projectedAxes μ (fun i => v i*Real.exp (L i*t i))) q m
    (∏ i,∏ j,p i (z i j)).toReal^q*E θ ≤ 4^q*E (fun i => θ i+n i) ∧
      E (fun i => θ i+n i) ≤ 4^q*E θ := by
  let u (i : Fin k) := (Real.exp (-L i))^(n i)
  let w (i : Fin k) := v i*Real.exp (L i*(θ i+n i))
  let w' (i : Fin k) := v i*Real.exp (L i*θ i)
  let J (i : Fin k) := Fin (n i) → I i
  let prob (i : Fin k) (t : J i) := ∏ j,p i (t j)
  let tr (i : Fin k) (t : J i) := prefixShift (Real.exp (-L i)) (d i) t
  have ax (i) : μ i = ∑ j,prob i j • (μ i).map (fun x => u i*x+tr i j) :=
    stationary_prefix_split _ _ _ _ (stat i) (n i)
  have aspect (i) : w i*u i=1*w' i := by
    dsimp [w,u,w']
    rw [← Real.exp_nat_mul,mul_assoc,← Real.exp_add,one_mul]
    congr 2; ring
  have split := projected_axes_split J μ μ prob tr u w w' 1 ax aspect
  exact moment_of_translated_prefix _ _ _ _ split z hq m

theorem physical_nearby_moment {k : ℕ} (μ : Fin k → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    {H : ℝ} (hull : ∀ i, ∀ᵐ x ∂μ i, |x| ≤ H) (u v : Fin k → ℝ)
    {q : ℝ} (hq : 1 ≤ q) (m : ℕ) (near : (∑ i, |u i-v i| * H) ≤ 1/(2:ℝ)^m) :
    lqSum (projectedAxes μ u) q m ≤ 3^(q-1)*(3*lqSum (projectedAxes μ v) q m) := by
  unfold projectedAxes
  apply coupled_dyadic_moment _ (by fun_prop) (by fun_prop) _ hq
  have hpi : ∀ᵐ x ∂Measure.pi μ, ∀ i, |x i| ≤ H := ae_all_iff.mpr
    (fun i => (measurePreserving_eval μ i).quasiMeasurePreserving.ae (hull i))
  filter_upwards [hpi] with x hx
  rw [← Finset.sum_sub_distrib]
  simp_rw [← sub_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum ?_).trans near)
  intro i _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hx i) (abs_nonneg _)

#print axioms physical_integer_moment
#print axioms physical_nearby_moment

end
end BanajiYu.Continue45
