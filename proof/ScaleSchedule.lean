import DyadicLength

/-! At output time 12n+j use absolute input time 8n+j. Then the
normalized tangent kernel always has radius X^(-4), where X=2^n. -/

open Set MeasureTheory Filter Real
open scoped ENNReal Topology

namespace BanajiYu.Continue45
noncomputable section

theorem frame_schedule (n j : ℕ) :
    let X := (2:ℝ)^n
    let h := dyadicRadius (8*n+j)
    let u := 1/X^(4:ℝ)
    h*u=dyadicRadius (12*n+j) ∧ h ≤ X^(-3:ℝ) ∧ h ≤ 1/X ∧ h/u ≤ X^(-4:ℝ) := by
  intro X h u
  have X1 : 1 ≤ X := one_le_pow₀ (by norm_num)
  have X0 := zero_lt_one.trans_le X1
  have rpow4 : X^(4:ℝ)=X^(4:ℕ) := rpow_natCast X 4
  have rpow3 : X^(3:ℝ)=X^(3:ℕ) := rpow_natCast X 3
  have hbound : h ≤ 1/X^(8:ℕ) := by
    apply one_div_le_one_div_of_le (pow_pos X0 _)
    change X^8 ≤ (2:ℝ)^(8*n+j)
    rw [pow_add,show 8*n=n*8 by omega,pow_mul]
    exact le_mul_of_one_le_right (pow_nonneg X0.le _) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
  have s3 : X^(3:ℕ) ≤ X^8 := pow_le_pow_right₀ X1 (by norm_num)
  have s1 : X ≤ X^8 := by simpa only [pow_one] using pow_le_pow_right₀ X1 (show 1 ≤ 8 by decide)
  refine ⟨?_,?_,hbound.trans (one_div_le_one_div_of_le X0 s1),?_⟩
  · dsimp only [u,h,dyadicRadius]
    rw [show 12*n+j=(8*n+j)+n*4 by omega,pow_add (2:ℝ) (8*n+j) (n*4),pow_mul (2:ℝ) n 4,rpow4]
    change 1/(2:ℝ)^(8*n+j)*(1/X^4)=1/((2:ℝ)^(8*n+j)*X^4)
    ring
  · rw [rpow_neg X0.le,rpow3,← one_div]
    exact hbound.trans (one_div_le_one_div_of_le (pow_pos X0 _) s3)
  · refine (div_le_div_of_nonneg_right hbound (one_div_nonneg.mpr (rpow_nonneg X0.le _))).trans_eq ?_
    rw [rpow_neg X0.le,rpow4]
    field_simp

theorem eventual_schedule (N : ℕ) {M H d : ℝ} (M0 : 0 ≤ M) (d0 : 0 < d) :
    ∀ᶠ n : ℕ in atTop,∀ j : ℕ,N ≤ 8*n+j ∧ dyadicRadius (8*n+j)*M^3 ≤ 1 ∧ H ≤ d*((2:ℝ)^n)^(3:ℝ)/2 := by
  have t := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)
  filter_upwards [eventually_ge_atTop N,t.eventually_ge_atTop (M^3),t.eventually_ge_atTop (2*H/d)] with n nN nM nH j
  let X := (2:ℝ)^n
  have X1 : 1 ≤ X := one_le_pow₀ (by norm_num)
  have X0 := zero_lt_one.trans_le X1
  refine ⟨by omega,?_,?_⟩
  · have h := (frame_schedule n j).2.2.1
    calc _ ≤ (1/X)*X := mul_le_mul h nM (pow_nonneg M0 _) (by positivity)
         _ = _ := by field_simp
  · have y : X ≤ X^(3:ℝ) := by
      simpa only [rpow_one] using rpow_le_rpow_of_exponent_le X1 (show (1:ℝ) ≤ 3 by norm_num)
    have z := (div_le_iff₀ d0).mp (nH.trans y)
    linarith

theorem geometric_rpow_summable {a : ℝ} (a0 : a < 0) : Summable (fun n : ℕ => ((2:ℝ)^n)^a) := by
  have h : (2:ℝ)^a < 1 := rpow_lt_one_of_one_lt_of_neg (by norm_num) a0
  have eq (n : ℕ) : ((2:ℝ)^n)^a=((2:ℝ)^a)^n := by
    rw [← rpow_natCast_mul (by norm_num : 0 ≤ (2:ℝ)),mul_comm,rpow_mul_natCast (by norm_num : 0 ≤ (2:ℝ))]
  simpa only [eq] using summable_geometric_of_lt_one (rpow_nonneg (by norm_num : 0 ≤ (2:ℝ)) _) h

theorem length_of_frame_errors {F : Set ℝ} (compact : IsCompact F) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (carried : μ F=1) {E W γ : ℝ} (E0 : 0 ≤ E) (W0 : 0 ≤ W) (γ0 : 0 < γ)
    (step : ∀ᶠ n : ℕ in atTop, ∀ j : ℕ,j < 12 → ∀ S : Set ℝ,MeasurableSet S →
      let X := (2:ℝ)^n
      let h := dyadicRadius (8*n+j)
      let u := 1/X^(4:ℝ)
      (μ ∗ centeredBox (h*u/2)).real S ≤ (μ ∗ centeredBox (h*u)).real S+
        (3*(E*h^2)/(2*(h*u))+sqrt (W*X^(-γ)))) : 0 < volume F := by
  let e (n : ℕ) := (3*E/2)*((2:ℝ)^n)^(-4:ℝ)+sqrt W*((2:ℝ)^n)^(-γ/2)
  have ep (n) : 0 ≤ e n := by dsimp only [e]; positivity
  have summ : Summable e := ((geometric_rpow_summable (by norm_num : (-4:ℝ)<0)).mul_left (3*E/2)).add
    ((geometric_rpow_summable (show -γ/2<0 by linarith)).mul_left (sqrt W))
  apply dyadic_box_length compact μ carried e ep summ
  filter_upwards [step] with n hn j hj S hs
  let X := (2:ℝ)^n
  let h := dyadicRadius (8*n+j)
  let u := 1/X^(4:ℝ)
  have hp : 0 < h := dyadicRadius_pos _
  have X0 : 0 < X := pow_pos (by norm_num) n
  have eq := (frame_schedule n j).1
  rw [dyadicRadius_succ,← eq]
  refine (hn j hj S hs).trans (add_le_add le_rfl ?_)
  have term : 3*(E*h^2)/(2*(h*u))=(3*E/2)*(h/u) := by field_simp
  have root : sqrt (W*X^(-γ))=sqrt W*X^(-γ/2) := by
    rw [sqrt_mul W0,sqrt_eq_rpow (X^(-γ)),← rpow_mul X0.le]
    rw [show -γ*(1/2)=-γ/2 by ring]
  change 3*(E*h^2)/(2*(h*u))+sqrt (W*X^(-γ)) ≤ e n
  rw [term,root]
  exact add_le_add (mul_le_mul_of_nonneg_left (frame_schedule n j).2.2.2 (by positivity)) le_rfl

#print axioms frame_schedule
#print axioms eventual_schedule
#print axioms length_of_frame_errors
end
end BanajiYu.Continue45
