import NativeMapCompat
import StableWindows

/-! A physical-scale projection of independently chosen coordinate prefixes.
The scalar step is exact even when coordinate contraction ratios differ. -/

open Set Filter MeasureTheory
open scoped BigOperators ENNReal Topology

namespace BanajiYu.Continue45

noncomputable def projectedAxes {k : ℕ} (μ : Fin k → Measure ℝ) (u : Fin k → ℝ) : Measure ℝ :=
  (Measure.pi μ).map (fun x : Fin k → ℝ => ∑ i, u i*x i)

instance {k : ℕ} (μ : Fin k → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] (u : Fin k → ℝ) :
    IsProbabilityMeasure (projectedAxes μ u) := by
  have hm : Measurable (fun x : Fin k → ℝ => ∑ i, u i*x i) := by fun_prop
  exact Measure.isProbabilityMeasure_map hm.aemeasurable

/-- The full independent product picks a joint prefix with the product of its
coordinate probabilities. The next physical projection has coefficient v'. -/
theorem projected_axes_split {k : ℕ} (J : Fin k → Type*) [∀ i, Fintype (J i)]
    (μ ν : Fin k → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (p : (i : Fin k) → J i → ℝ≥0∞) (d : (i : Fin k) → J i → ℝ)
    (u v v' : Fin k → ℝ) (b : ℝ)
    (axes : ∀ i, μ i = ∑ j, p i j • (ν i).map (fun x => u i*x+d i j))
    (aspect : ∀ i, v i*u i = b*v' i) :
    projectedAxes μ v = ∑ j : (i : Fin k) → J i, (∏ i, p i (j i)) •
      (projectedAxes ν v').map (fun z => b*z+∑ i, v i*d i (j i)) := by
  classical
  let F (j : (i : Fin k) → J i) (x : Fin k → ℝ) := fun i => u i*x i+d i (j i)
  have hF (j) : Measurable (F j) := by dsimp [F]; fun_prop
  have piLaw : Measure.pi μ = ∑ j : (i : Fin k) → J i, (∏ i, p i (j i)) •
      (Measure.pi ν).map (F j) := by
    apply Measure.pi_eq
    intro s hs
    have vals (i : Fin k) : μ i (s i) = ∑ j, p i j * ν i ((fun x => u i*x+d i j) ⁻¹' s i) := by
      conv_lhs => rw [axes i]
      simp only [Measure.finsetSum_apply,Measure.smul_apply,smul_eq_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [Measure.map_apply (by fun_prop) (hs i)]
    simp only [Measure.finsetSum_apply, Measure.smul_apply,smul_eq_mul,vals,Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Measure.map_apply (hF j) (MeasurableSet.univ_pi hs)]
    change (∏ i, p i (j i)) * Measure.pi ν (univ.pi (fun i => (fun x => u i*x+d i (j i)) ⁻¹' s i)) = _
    rw [Measure.pi_pi,Finset.prod_mul_distrib]
  let g (w : Fin k → ℝ) (x : Fin k → ℝ) := ∑ i, w i*x i
  have hg (w) : Measurable (g w) := by dsimp [g]; fun_prop
  change (Measure.pi μ).map (g v) = _
  rw [piLaw,Measure.map_finset_sum' (hg v).aemeasurable]
  apply Finset.sum_congr rfl
  intro j _
  rw [Measure.map_smul _ (hg _).aemeasurable,Measure.map_map (hg _) (hF _)]
  unfold projectedAxes
  rw [Measure.map_map (by fun_prop) (hg v')]
  congr 2
  funext x
  change ∑ i, v i*(u i*x i+d i (j i)) = b*(∑ i, v' i*x i)+∑ i, v i*d i (j i)
  simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum,← mul_assoc,aspect]

/-- Deterministic aspect identity, including times at which a clock hits an
integer. Its left side is the physical scale of the remaining coordinate. -/
theorem clock_aspect {L : ℝ} (hL : 0 < L) (a θ : ℝ) (n : ℕ) :
    Real.exp (L*θ) * (Real.exp (-L))^n =
    Real.exp (-a) * Real.exp (L*(θ+a/L-n)) := by
  rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add]
  congr 1
  field_simp [hL.ne']
  ring

/-- The expected square of finite joint word weights before any projected
collision is counted. The digit alphabet and number of block steps depend
on the coordinate. -/
theorem joint_word_squares {k : ℕ} (J : Fin k → Type*) [∀ i, Fintype (J i)]
    (p : (i : Fin k) → J i → ℝ) (depth : Fin k → ℕ) :
    (∑ w : (i : Fin k) → (Fin (depth i) → J i), (∏ i, ∏ j, p i (w i j))^2) =
    ∏ i, (∑ j, (p i j)^2)^(depth i) := by
  classical
  calc
    _ = ∑ w : (i : Fin k) → (Fin (depth i) → J i), ∏ i, ∏ j, (p i (w i j))^2 := by
      simp only [Finset.prod_pow]
    _ = ∏ i, ∑ z : Fin (depth i) → J i, ∏ j, (p i (z j))^2 :=
      (Fintype.prod_sum (fun (i : Fin k) (z : Fin (depth i) → J i) => ∏ j, (p i (z j))^2)).symm
    _ = _ := Finset.prod_congr rfl fun i _ => (Fintype.sum_pow (fun j : J i => (p i j)^2) (depth i)).symm

/-- The log of the exact collision probability on joint words differs from
its physical-clock prediction by a bounded amount, uniformly in the phase. -/
theorem clock_pressure_error {k : ℕ} (Q α θ : Fin k → ℝ) (n : ℕ)
    (hQ : ∀ i, 0 < Q i) (hα : ∀ i, 0 ≤ α i) (hθ : ∀ i, θ i ∈ Ico (0:ℝ) 1) :
    |Real.log (∏ i, (Q i)^⌊θ i+n*α i⌋₊) - n*(∑ i, α i*Real.log (Q i))| ≤
      ∑ i, |Real.log (Q i)| := by
  rw [Real.log_prod (fun i _ => pow_ne_zero _ (hQ i).ne'),Finset.mul_sum,← Finset.sum_sub_distrib]
  simp only [Real.log_pow]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have h0 : 0 ≤ θ i+n*α i := add_nonneg (hθ i).1 (mul_nonneg (Nat.cast_nonneg _) (hα i))
  have fl := Nat.floor_le h0
  have fu := Nat.lt_floor_add_one (θ i+n*α i)
  have hdiff : |(⌊θ i+n*α i⌋₊:ℝ)-n*α i| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [(hθ i).1,(hθ i).2]
  rw [← mul_assoc,← sub_mul,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) hdiff

/-- A strict supercritical pressure margin survives the rounding of every
coordinate clock, simultaneously at all phases. -/
theorem clocks_supercritical {k : ℕ} (Q L : Fin k → ℝ) {a : ℝ}
    (hQ : ∀ i, 0 < Q i) (hL : ∀ i, 0 < L i) (ha : 0 < a)
    (hs : 1 < ∑ i, -Real.log (Q i)/L i) :
    ∃ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ θ : Fin k → ℝ, (∀ i, θ i ∈ Ico (0:ℝ) 1) →
      Real.log (∏ i, (Q i)^⌊θ i+n*(a/L i)⌋₊) ≤ -(n*a)*(1+δ) := by
  let s := ∑ i, -Real.log (Q i)/L i
  let δ := (s-1)/2
  have hd : 0 < δ := by dsimp [δ,s]; linarith
  let C := ∑ i, |Real.log (Q i)|
  have hmean : (∑ i, (a/L i)*Real.log (Q i)) = -a*s := by
    simp only [s,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  obtain ⟨N,hN⟩ := exists_nat_gt (C/(a*δ))
  refine ⟨δ,hd,eventually_atTop.mpr ⟨N,?_⟩⟩
  intro n hn θ hθ
  have hC : C ≤ n*(a*δ) := (div_le_iff₀ (mul_pos ha hd)).mp
    (hN.le.trans (by exact_mod_cast hn))
  have h := (abs_le.mp (clock_pressure_error Q (fun i => a/L i) θ n hQ
    (fun i => (div_pos ha (hL i)).le) hθ)).2
  rw [hmean] at h
  have he : s = 1+2*δ := by dsimp [δ]; ring
  rw [he] at h
  change _ ≤ -(n*a)*(1+δ)
  change _ ≤ C at h
  linarith only [h,hC]

#print axioms projected_axes_split
#print axioms clock_aspect
#print axioms joint_word_squares
#print axioms clock_pressure_error
#print axioms clocks_supercritical

end BanajiYu.Continue45
