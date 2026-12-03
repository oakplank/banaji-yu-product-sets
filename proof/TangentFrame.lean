import AlignedCrop
import TangentOccupancy

/-! Uniform geometric constants for an actual multiplicative tangent.
The common product of the anchors cancels from the coefficient ratio. -/

open Set MeasureTheory Real
open scoped ENNReal

namespace BanajiYu.Continue45
noncomputable section

def frameWeight {k : ℕ} (y q : Fin k → ℝ) (i : Fin k) := (∏ l,y l)*((y i)⁻¹*q i)

def frameOffset {k : ℕ} (y q z : Fin k → ℝ) (h : ℝ) := (∏ i,y i)-h*∑ i,frameWeight y q i*z i

theorem uniform_hulls {k : ℕ} (A : Fin k → Axis) (L : Fin k → ℝ) :
    ∃ M : ℝ,1 ≤ M ∧ ∀ i,(A i).hi ≤ M ∧ (A i).lo⁻¹ ≤ M ∧ exp (L i) ≤ M := by
  let b i := (A i).hi + (A i).lo⁻¹ + exp (L i)
  have p (i) : 0 ≤ b i := add_nonneg (add_nonneg ((A i).away.trans (A i).wide).le
    (inv_nonneg.mpr (A i).away.le)) (exp_pos _).le
  refine ⟨1+∑ i,b i,le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => p i)),?_⟩
  intro i
  have h := Finset.single_le_sum (s := Finset.univ) (f := b) (fun j _ => p j) (Finset.mem_univ i)
  change (A i).hi+(A i).lo⁻¹+exp (L i) ≤ ∑ j,b j at h
  have h₁ := (A i).away.trans (A i).wide
  have h₂ := inv_pos.mpr (A i).away
  have h₃ := exp_pos (L i)
  exact ⟨by linarith,by linarith,by linarith⟩

theorem frame_weight_bounds {k : ℕ} (A : Fin k → Axis) (y q : Fin k → ℝ)
    {M : ℝ} (M0 : 0 < M) (hull : ∀ i,y i ∈ Icc (A i).lo (A i).hi)
    (bound : ∀ i,(A i).hi ≤ M ∧ (A i).lo⁻¹ ≤ M) (aspect : ∀ i,1 ≤ q i ∧ q i ≤ M) (i : Fin k) :
    (∏ j,(A j).lo)/M ≤ frameWeight y q i ∧ frameWeight y q i ≤ (∏ j,(A j).hi)*(M*M) := by
  have yp (j) := (A j).away.trans_le (hull j).1
  have p₁ := Finset.prod_le_prod₀ (s := Finset.univ) (fun j _ => (A j).away.le) (fun j _ => (hull j).1)
  have p₂ := Finset.prod_le_prod₀ (s := Finset.univ) (fun j _ => (yp j).le) (fun j _ => (hull j).2)
  have pl := Finset.prod_nonneg (s := Finset.univ) (fun j _ => (A j).away.le)
  have ph := Finset.prod_nonneg (s := Finset.univ) (fun j _ => ((A j).away.trans (A j).wide).le)
  have yp' := inv_anti₀ (yp i) ((hull i).2.trans (bound i).1)
  have yb := (inv_anti₀ (A i).away (hull i).1).trans (bound i).2
  have q0 := (zero_lt_one.trans_le (aspect i).1).le
  refine ⟨?_,mul_le_mul p₂ (mul_le_mul yb (aspect i).2 q0 M0.le) (mul_nonneg (inv_nonneg.mpr (yp i).le) q0) ph⟩
  rw [div_eq_mul_inv]
  exact mul_le_mul p₁ (yp'.trans (le_mul_of_one_le_right (inv_nonneg.mpr (yp i).le) (aspect i).1))
    (inv_nonneg.mpr M0.le) (pl.trans p₁)

theorem frame_ratio_bounds {k : ℕ} (y q : Fin k → ℝ) {M : ℝ} (M0 : 0 < M)
    (yp : ∀ i,0 < y i) (yb : ∀ i,y i ≤ M ∧ (y i)⁻¹ ≤ M) (aspect : ∀ i,1 ≤ q i ∧ q i ≤ M)
    (i j : Fin k) :
    let a := q j/q i
    let w := a*y i/y j
    0 < a ∧ M/|a| ≤ M*M ∧ |w| ≤ M^3 ∧ frameWeight y q j=w*frameWeight y q i := by
  intro a w
  have qp (l) := zero_lt_one.trans_le (aspect l).1
  have qdiv (l t) : q l/q t ≤ M :=
    (div_le_self (qp l).le (aspect t).1).trans (aspect l).2
  have ap : 0 < a := div_pos (qp j) (qp i)
  have ai : a⁻¹ ≤ M := by simpa only [a,inv_div] using qdiv i j
  have wp : 0 < w := div_pos (mul_pos ap (yp i)) (yp j)
  refine ⟨ap,by rw [abs_of_pos ap,div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left ai M0.le,?_,?_⟩
  · rw [abs_of_pos wp]
    change a*y i/y j ≤ M^3
    rw [div_eq_mul_inv,pow_succ,pow_two]
    exact mul_le_mul (mul_le_mul (qdiv j i) (yb i).1 (yp i).le M0.le) (yb j).2 (inv_nonneg.mpr (yp j).le) (mul_nonneg M0.le M0.le)
  · dsimp [a,w,frameWeight]
    field_simp [(yp i).ne',(yp j).ne',(qp i).ne']

theorem frame_tangent_identity {k : ℕ} (y q x z X : Fin k → ℝ) (h : ℝ)
    (diff : ∀ i,X i-y i=h*q i*(x i-z i)) :
    productTangent y X=h*(∑ i,frameWeight y q i*x i)+frameOffset y q z h := by
  calc
    _ = (∏ i,y i)+h*∑ i,frameWeight y q i*(x i-z i) := by
      unfold productTangent
      rw [mul_add,mul_one,Finset.mul_sum,Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [diff,frameWeight,div_eq_mul_inv]
      ring
    _ = _ := by simp only [frameOffset,mul_sub,Finset.sum_sub_distrib]; ring

theorem frame_taylor_bound {k : ℕ} (y q x z X : Fin k → ℝ) {h M P : ℝ}
    (h0 : 0 ≤ h) (M0 : 0 ≤ M) (small : h*M^3 ≤ 1)
    (diff : ∀ i,X i-y i=h*q i*(x i-z i)) (yp : ∀ i,0 < y i)
    (bounds : ∀ i, |q i| ≤ M ∧ |x i-z i| ≤ M ∧ (y i)⁻¹ ≤ M)
    (prodBound : |∏ i,y i| ≤ P) :
    |(∏ i,X i)-(h*(∑ i,frameWeight y q i*x i)+frameOffset y q z h)| ≤ P*(2:ℝ)^k*(M^3)^2*h^2 := by
  rw [← frame_tangent_identity y q x z X h diff]
  have rel (i) : |(X i-y i)/y i| ≤ h*M^3 := by
    rw [diff,div_eq_mul_inv,abs_mul,abs_mul,abs_mul,abs_of_nonneg h0,abs_of_pos (inv_pos.mpr (yp i))]
    have a := mul_le_mul_of_nonneg_left (bounds i).1 h0
    have b := mul_le_mul a (bounds i).2.1 (abs_nonneg _) (mul_nonneg h0 M0)
    have c := mul_le_mul b (bounds i).2.2 (inv_nonneg.mpr (yp i).le) (mul_nonneg (mul_nonneg h0 M0) M0)
    exact c.trans_eq (by ring)
  have raw := product_tangent_error y X (fun i => (yp i).ne') (mul_nonneg h0 (pow_nonneg M0 _)) small rel
  refine raw.trans ?_
  calc
    _ ≤ |∏ i,y i| *((2:ℝ)^k*(h*M^3)^2) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      linarith [Nat.cast_nonneg (α := ℝ) k]
    _ ≤ P*((2:ℝ)^k*(h*M^3)^2) := mul_le_mul_of_nonneg_right prodBound (by positivity)
    _ = _ := by ring

#print axioms frame_weight_bounds
#print axioms frame_ratio_bounds
#print axioms frame_tangent_identity
#print axioms frame_taylor_bound
end
end BanajiYu.Continue45
