import FractalGeometry.Entropy.Lq.Prop413

/-! A local moment estimate for a stopped projection whose tail law is
different from its present law. Uses the pinned native 4.35 geometry lemmas. -/

open MeasureTheory Set FractalGeometry FractalGeometry.Lq
open scoped ENNReal

namespace BanajiYu.Continue45

private theorem real_affine_split {J : Type*} [Fintype J] {μ ν : Measure ℝ}
    [IsFiniteMeasure ν] {p d : J → ℝ} (hp : ∀ j, 0 ≤ p j) {lam : ℝ}
    (split : μ = ∑ j, ENNReal.ofReal (p j) • ν.map (fun x => lam*x+d j))
    {E : Set ℝ} (hE : MeasurableSet E) :
    μ.real E = ∑ j, p j * ν.real ((fun x => lam*x+d j) ⁻¹' E) := by
  conv_lhs => rw [split]
  rw [measureReal_def,Measure.finsetSum_apply,ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro j _
    rw [Measure.smul_apply,Measure.map_apply (by fun_prop) hE,smul_eq_mul,
      ENNReal.toReal_mul,ENNReal.toReal_ofReal (hp j)]
    rfl
  · intro j _
    rw [Measure.smul_apply,Measure.map_apply (by fun_prop) hE,smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

/-- The relative cell moment is controlled by global cells of the next-phase
law. The present and next-phase laws can be different. The constant equals
the ratio of the pulled-back mesh size to the tail mesh size, plus two. -/
theorem driven_local_moments {J : Type*} [Fintype J] {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (p d : J → ℝ) (hp : ∀ j, 0 ≤ p j)
    {lam : ℝ} (hne : lam ≠ 0) (split : μ = ∑ j, ENNReal.ofReal (p j) • ν.map (fun x => lam*x+d j))
    {L : ℝ} (carried : ν (Icc (-L) L)ᶜ = 0)
    (s m : ℕ) (a : ℝ) (D : Finset ℕ) (inside : ∀ j ∈ D, j < 2^m)
    (small : 2*L*|lam| < 1/(2:ℝ)^(s+1)) (scale : |lam| ≤ 1/(2:ℝ)^s)
    {q B : ℝ} (hq : 1 ≤ q)
    (mass : ∀ Q : Finset ℤ, (Q.card:ℝ) ≤ (1/((2:ℝ)^s*|lam|)+2)*D.card →
      ∑ k ∈ Q, ν.real (dyadicIco m k)^q ≤ B) :
    (∑ j ∈ D, μ.real (subIco a (s+m) j)^q) ≤
      (1/((2:ℝ)^s*|lam|)+2)^q * B * μ.real (doubleIco a s)^q := by
  classical
  let C := 1/((2:ℝ)^s*|lam|)+2
  let I := Ico a (a+1/(2:ℝ)^s)
  let K := Icc (-L) L
  let f (i : J) (x : ℝ) := lam*x+d i
  let U := Finset.univ.filter (fun i : J => ∃ x ∈ K, f i x ∈ I)
  let P := ∑ i ∈ U, p i
  have C0 : 0 ≤ C := by dsimp [C]; positivity
  have B0 : 0 ≤ B := le_trans (by simp) (mass ∅ (by
    simp only [Finset.card_empty,Nat.cast_zero]
    exact mul_nonneg C0 (Nat.cast_nonneg _)))
  have P0 : 0 ≤ P := Finset.sum_nonneg (fun i _ => hp i)
  have whole (i : J) (hi : i ∈ U) : K ⊆ f i ⁻¹' doubleIco a s := by
    obtain ⟨x,hxK,hx⟩ := (Finset.mem_filter.mp hi).2
    intro y hy
    have hxy : |y-x| ≤ 2*L := by
      rw [abs_le]
      exact ⟨by linarith [hy.1,hy.2,hxK.1,hxK.2],by linarith [hy.1,hy.2,hxK.1,hxK.2]⟩
    have hdiff : |f i y-f i x| < 1/(2:ℝ)^(s+1) := by
      rw [show f i y-f i x = (y-x)*lam by dsimp [f]; ring,abs_mul]
      exact (mul_le_mul_of_nonneg_right hxy (abs_nonneg _)).trans_lt small
    have hhalf : (1:ℝ)/2^s=2/2^(s+1) := by rw [pow_succ]; field_simp
    have hsum : 3/(2:ℝ)^(s+1)=1/2^s+1/2^(s+1) := by rw [hhalf]; ring
    change a ≤ f i x ∧ f i x < a+1/(2:ℝ)^s at hx
    change _ ≤ f i y ∧ f i y < _
    rw [abs_lt] at hdiff
    simp only [hsum]
    exact ⟨by linarith,by linarith⟩
  have K1 : ν.real K = 1 := by
    rw [measureReal_def, (prob_compl_eq_zero_iff measurableSet_Icc).mp carried]; simp
  have Pbound : P ≤ μ.real (doubleIco a s) := by
    rw [real_affine_split (E := doubleIco a s) hp split measurableSet_Ico]
    calc P = ∑ i ∈ U, p i*1 := by simp [P]
         _ ≤ ∑ i ∈ U, p i*ν.real (f i ⁻¹' doubleIco a s) := by
           apply Finset.sum_le_sum
           intro i hi
           apply mul_le_mul_of_nonneg_left _ (hp i)
           rw [← K1]
           exact measureReal_mono (whole i hi) (measure_ne_top _ _)
         _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
           (fun i _ _ => mul_nonneg (hp i) measureReal_nonneg)
  have subs (j : ℕ) (hj : j ∈ D) : subIco a (s+m) j ⊆ I := by
    have hn : (j:ℝ)+1 ≤ 2^m := by exact_mod_cast inside j hj
    have he : ((j:ℝ)+1)/2^(s+m) ≤ 1/2^s := by
      rw [div_le_div_iff₀ (by positivity) (by positivity),pow_add]
      nlinarith [pow_pos (by norm_num : (0:ℝ)<2) s]
    intro x hx
    exact ⟨(le_add_of_nonneg_right (by positivity)).trans hx.1, by linarith [hx.2]⟩
  have localMass (j : ℕ) (hj : j ∈ D) :
      μ.real (subIco a (s+m) j) = ∑ i ∈ U, p i*ν.real (f i ⁻¹' subIco a (s+m) j) := by
    rw [real_affine_split (E := subIco a (s+m) j) hp split measurableSet_Ico]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i _ hi
    have hno : ¬∃ x ∈ K, f i x ∈ I := by simpa [U] using hi
    have zero : ν (f i ⁻¹' subIco a (s+m) j) = 0 :=
      measure_mono_null (fun x hx hxK => hno ⟨x,hxK,subs j hj hx⟩) carried
    simp only [measureReal_def,zero,ENNReal.toReal_zero,mul_zero]
  have tail (i : J) : (∑ j ∈ D, ν.real (f i ⁻¹' subIco a (s+m) j)^q) ≤ C^q*B := by
    apply sum_preimage_subIco_le ν hne hq _ _ a D mass
    · rw [le_div_iff₀ (abs_pos.mpr hne),pow_add]
      calc 1/(2:ℝ)^m*|lam| ≤ 1/2^m*(1/2^s) := by gcongr
           _ = _ := by field_simp
    · rw [pow_add]
      apply le_of_eq
      field_simp
  calc
    _ = ∑ j ∈ D, (∑ i ∈ U, p i*ν.real (f i ⁻¹' subIco a (s+m) j))^q :=
      Finset.sum_congr rfl (fun j hj => by rw [localMass j hj])
    _ ≤ ∑ j ∈ D, P^(q-1)*∑ i ∈ U, p i*ν.real (f i ⁻¹' subIco a (s+m) j)^q :=
      Finset.sum_le_sum (fun j _ => rpow_sum_mul_le U _ _ (fun i _ => hp i)
        (fun _ _ => measureReal_nonneg) hq)
    _ = P^(q-1)*∑ i ∈ U, p i*∑ j ∈ D, ν.real (f i ⁻¹' subIco a (s+m) j)^q := by
      rw [← Finset.mul_sum,Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    _ ≤ P^(q-1)*∑ i ∈ U, p i*(C^q*B) := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (tail i) (hp i)))
      (Real.rpow_nonneg P0 _)
    _ = C^q*B*P^q := by rw [← Finset.sum_mul,← rpow_sub_one_mul_self P0 hq]; dsimp only [P]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow P0 Pbound (by linarith))
      (mul_nonneg (Real.rpow_nonneg C0 _) B0)

/-- A common physical stop at time (s+c) log 2 gives a constant depending
only on the preparation depth c. The tail can still change with s and phase. -/
theorem driven_local_dyadic {J : Type*} [Fintype J] {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (p d : J → ℝ) (hp : ∀ j, 0 ≤ p j)
    (s m c : ℕ) (split : μ = ∑ j, ENNReal.ofReal (p j) •
      ν.map (fun x => (1/(2:ℝ)^(s+c))*x+d j))
    {L : ℝ} (carried : ν (Icc (-L) L)ᶜ = 0) (prepare : 4*L < (2:ℝ)^c)
    (a : ℝ) (D : Finset ℕ) (inside : ∀ j ∈ D, j < 2^m)
    {q B : ℝ} (hq : 1 ≤ q)
    (mass : ∀ Q : Finset ℤ, (Q.card:ℝ) ≤ ((2:ℝ)^c+2)*D.card →
      ∑ k ∈ Q, ν.real (dyadicIco m k)^q ≤ B) :
    (∑ j ∈ D, μ.real (subIco a (s+m) j)^q) ≤
      ((2:ℝ)^c+2)^q * B * μ.real (doubleIco a s)^q := by
  let rad := 1/(2:ℝ)^(s+c)
  have hr : 0 < rad := by dsimp [rad]; positivity
  have inverse : 1/((2:ℝ)^s*|rad|) = (2:ℝ)^c := by
    rw [abs_of_pos hr]; dsimp [rad]; rw [pow_add]; field_simp
  have small : 2*L*|rad| < 1/(2:ℝ)^(s+1) := by
    rw [abs_of_pos hr]
    dsimp [rad]
    rw [pow_add,pow_succ,mul_one_div,div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_lt_mul_of_pos_left prepare (show 0 < (2:ℝ)^s by positivity)]
  have scale : |rad| ≤ 1/(2:ℝ)^s := by
    rw [abs_of_pos hr]
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_right₀ (by norm_num) (Nat.le_add_right s c)
  simpa only [inverse] using driven_local_moments p d hp hr.ne' split carried s m a D inside
    small scale hq (by simpa only [inverse] using mass)

#print axioms driven_local_moments
#print axioms driven_local_dyadic

end BanajiYu.Continue45
