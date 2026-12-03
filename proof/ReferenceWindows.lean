import PhysicalPressure
import DyadicWindows

/-! Convert full uniform correlation dimension into the single wide-window
estimate needed for the iterate at a nearby direction. All scale constants
are fixed before choosing the common length. -/

open MeasureTheory Filter Topology Set FractalGeometry FractalGeometry.Lq
open scoped ENNReal

namespace BanajiYu.Continue45

private theorem decay_radius (s : ℝ) (n : ℕ) : (1/(2:ℝ)^n)^s=dyadicDecay s n := by
  rw [one_div,Real.inv_rpow (by positivity),← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
  unfold dyadicDecay
  congr 1; ring

theorem wide_reference_block {X : Type*} (μ : X → Measure ℝ) [∀ x, IsProbabilityMeasure (μ x)]
    (rate : ∀ b < (1:ℝ), ∀ᶠ m : ℕ in atTop, ∀ x, lqSum (μ x) 2 m ≤ dyadicDecay b m)
    (A s : ℝ) (hs : s < 1) : ∃ n : ℕ, 1 ≤ n ∧ ∀ x t,
      differenceLaw (μ x) (window t (A/(2:ℝ)^n)) ≤ ENNReal.ofReal ((1/(2:ℝ)^n)^s) := by
  let b := (s+1)/2
  have sb : s < b := by dsimp [b]; linarith
  have b1 : b < 1 := by dsimp [b]; linarith
  obtain ⟨h,wide⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually_ge_atTop A).exists
  have fast : (1:ℝ) < 2^(b-s) := Real.one_lt_rpow (by norm_num) (sub_pos.mpr sb)
  obtain ⟨m,bound,large,positive⟩ := ((rate b b1).and
    (((tendsto_pow_atTop_atTop_of_one_lt fast).eventually_ge_atTop (5*(2:ℝ)^(s*h))).and
      (eventually_ge_atTop 1))).exists
  refine ⟨m+h,by omega,?_⟩
  intro x t
  have r : A/(2:ℝ)^(m+h) ≤ 1/2^m := by
    rw [pow_add,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right wide (by positivity : 0 ≤ (2:ℝ)^m)]
  have grid := difference_window_of_grid (by positivity : 0 < 1/(2:ℝ)^m) (μ x)
    (C := dyadicDecay b m) (fun F => by
      simpa only [gridCell,dyadicIco,div_eq_mul_inv,one_mul,Real.rpow_two] using
        (sum_le_lqSum (μ x) (q := 2) (by norm_num) m F).trans (bound x)) t
  refine (measure_mono (fun z hz => (show |z-t| ≤ A/(2:ℝ)^(m+h) from hz).trans r)).trans
    (grid.trans (ENNReal.ofReal_le_ofReal ?_))
  rw [decay_radius]
  have five : (5:ℝ) ≤ (2:ℝ)^((b-s)*m)/2^(s*h) := by
    apply (le_div_iff₀ (by positivity)).mpr
    rwa [Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2) (b-s) m]
  calc
    _ ≤ ((2:ℝ)^((b-s)*m)/2^(s*h))*dyadicDecay b m :=
      mul_le_mul_of_nonneg_right five (by unfold dyadicDecay; positivity)
    _ = _ := by
      unfold dyadicDecay
      rw [← Real.rpow_sub (by norm_num : (0:ℝ) < 2),← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
      push_cast
      congr 1; ring

private theorem prefix_abs {J : Type*} (r : ℝ) (d : J → ℝ) (hr : 0 ≤ r) {D : ℝ} (hd : 0 ≤ D)
    (bound : ∀ j, |d j| ≤ (1-r)*D) (n : ℕ) (u : Fin n → J) :
    |prefixShift r d u| ≤ D := by
  induction n with
  | zero => simpa [prefixShift] using hd
  | succ n ih =>
    let v (i : Fin n) := u i.succ
    have eq : prefixShift r d u=d (u 0)+r*prefixShift r d v := by
      unfold prefixShift
      rw [Fin.sum_univ_succ]
      simp only [v,Fin.val_zero,pow_zero,one_mul,Fin.val_succ,pow_succ',Finset.mul_sum,mul_assoc]
    rw [eq]
    calc
      _ ≤ |d (u 0)|+|r*prefixShift r d v| := abs_add_le _ _
      _ ≤ (1-r)*D+r*D := by rw [abs_mul,abs_of_nonneg hr]; gcongr; exacts [bound _,ih v]
      _ = D := by ring

theorem uniform_axis_bounds {k : ℕ} (I : Fin k → Type) [∀ i, Fintype (I i)]
    (μ : Fin k → Measure ℝ) (d : (i : Fin k) → I i → ℝ) (L : Fin k → ℝ) (hL : ∀ i, 0 < L i)
    {H : ℝ} (hH : 0 ≤ H) (hull : ∀ i, ∀ᵐ z ∂μ i, |z| ≤ H) :
    ∃ D ≥ (0:ℝ), (∀ θ : ClockPhases k, ∀ i n, ∀ u : Fin n → I i,
      |Real.exp (L i*(θ i:ℝ))*prefixShift (Real.exp (-L i)) (d i) u| ≤ D) ∧
      ∀ θ : ClockPhases k, ∀ i, ∀ᵐ z ∂μ i, |Real.exp (L i*(θ i:ℝ))*z| ≤ D := by
  let r (i : Fin k) := Real.exp (-L i)
  let U (i : Fin k) := ∑ j, |d i j|
  let B (i : Fin k) := H+U i/(1-r i)
  have r0 (i) : 0 < r i := Real.exp_pos _
  have rem0 (i) : 0 < 1-r i := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (hL i)))
  have U0 (i) : 0 ≤ U i := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have upperH (i) : H ≤ B i := le_add_of_nonneg_right (div_nonneg (U0 i) (rem0 i).le)
  have B0 (i) : 0 ≤ B i := hH.trans (upperH i)
  let D := ∑ i,Real.exp (L i)*B i
  have terms (i : Fin k) : 0 ≤ Real.exp (L i)*B i := mul_nonneg (Real.exp_pos _).le (B0 i)
  have each (i : Fin k) : Real.exp (L i)*B i ≤ D := Finset.single_le_sum (fun j _ => terms j) (Finset.mem_univ i)
  have aspect (θ : ClockPhases k) (i : Fin k) (z : ℝ) (hz : |z| ≤ B i) :
      |Real.exp (L i*(θ i:ℝ))*z| ≤ D := by
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul (Real.exp_le_exp.mpr (mul_le_of_le_one_right (hL i).le (θ i).property.2.le)) hz
      (abs_nonneg z) (Real.exp_pos _).le).trans (each i)
  refine ⟨D,Finset.sum_nonneg (fun j _ => terms j),?_,?_⟩
  · intro θ i n u; apply aspect
    apply prefix_abs (r i) (d i) (r0 i).le (B0 i) _ n u
    intro j
    have one : |d i j| ≤ U i := Finset.single_le_sum (fun l _ => abs_nonneg (d i l)) (Finset.mem_univ j)
    have unfoldB : (1-r i)*B i=(1-r i)*H+U i := by
      dsimp only [B]; field_simp [(rem0 i).ne']
    rw [unfoldB]
    linarith [mul_nonneg (rem0 i).le hH]
  · intro θ i; filter_upwards [hull i] with z hz using aspect θ i z (hz.trans (upperH i))

#print axioms wide_reference_block
#print axioms uniform_axis_bounds

end BanajiYu.Continue45
