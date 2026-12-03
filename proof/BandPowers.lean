import BoxBands

/-! Budget the four powers coming from the low band, the good and
exceptional middle prefixes, and the infinite high-frequency tail. -/

open Real Set

namespace BanajiYu.Continue45

noncomputable section

theorem box_power_budget {s γ : ℝ} (s0 : 0 < s) (γ0 : 0 < γ) :
    ∃ ε ∈ Ioo (0:ℝ) 1, ∃ κ > (0:ℝ), ∀ X ≥ (1:ℝ), ∀ B C D : ℝ, 0 ≤ B → 0 ≤ C → 0 ≤ D →
      let U := X^(4:ℝ)
      let V := X^(3:ℝ)
      let T := X^(5:ℝ)
      (V/U)^4*(B*V^ε)+4*(((T^(-γ))^2+C*T^(2*(s/10))*(D*X^(-3*s)))*(B*T^ε))+
        36*(U/T)^2*(B*T^ε) ≤ (41*B+4*C*D*B)*X^(-κ) := by
  let κ := min 1 (min (5*γ) s)
  have κ0 : 0 < κ := lt_min one_pos (lt_min (by positivity) s0)
  have k1 : κ ≤ 1 := min_le_left _ _
  have kg : κ ≤ 5*γ := (min_le_right _ _).trans (min_le_left _ _)
  have ks : κ ≤ s := (min_le_right _ _).trans (min_le_right _ _)
  let ε := κ/5
  refine ⟨ε,⟨by dsimp [ε]; positivity,by dsimp [ε]; linarith⟩,κ,κ0,?_⟩
  intro X X1 B C D B0 C0 D0
  dsimp only
  have X0 : 0 < X := zero_lt_one.trans_le X1
  have power (y : ℝ) (n : ℕ) : (X^y)^n=X^(y*n) := by rw [rpow_mul X0.le,rpow_natCast]
  have lo : (X^(3:ℝ)/X^(4:ℝ))^4*(X^(3:ℝ))^ε ≤ X^(-κ) := by
    rw [← rpow_sub X0,power,← rpow_mul X0.le,← rpow_add X0]
    apply rpow_le_rpow_of_exponent_le X1
    dsimp [ε]; norm_num; linarith
  have good : ((X^(5:ℝ))^(-γ))^2*(X^(5:ℝ))^ε ≤ X^(-κ) := by
    rw [← rpow_mul X0.le,power,← rpow_mul X0.le,← rpow_add X0]
    apply rpow_le_rpow_of_exponent_le X1
    dsimp [ε]; norm_num; linarith
  have bad : (X^(5:ℝ))^(2*(s/10))*X^(-3*s)*(X^(5:ℝ))^ε ≤ X^(-κ) := by
    rw [← rpow_mul X0.le,← rpow_add X0,← rpow_mul X0.le,← rpow_add X0]
    apply rpow_le_rpow_of_exponent_le X1
    dsimp [ε]; linarith
  have tail : (X^(4:ℝ)/X^(5:ℝ))^2*(X^(5:ℝ))^ε ≤ X^(-κ) := by
    rw [← rpow_sub X0,power,← rpow_mul X0.le,← rpow_add X0]
    apply rpow_le_rpow_of_exponent_le X1
    dsimp [ε]; norm_num; linarith
  have sg := mul_le_mul_of_nonneg_left good (show 0 ≤ 4*B by positivity)
  have sb := mul_le_mul_of_nonneg_left bad (show 0 ≤ 4*C*D*B by positivity)
  have sl := mul_le_mul_of_nonneg_left lo B0
  have st := mul_le_mul_of_nonneg_left tail (show 0 ≤ 36*B by positivity)
  linarith only [sl,sg,sb,st]

#print axioms box_power_budget

end
end BanajiYu.Continue45
