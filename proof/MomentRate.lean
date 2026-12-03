import PhaseRate
import FractalGeometry.Entropy.Lq.Basic

/-! A two-scale moment product and a local multiplicative comparison imply
a common almost-sure Lq exponent and a uniform bound at every smaller exponent. -/

open MeasureTheory Filter Topology Set FractalGeometry FractalGeometry.Lq FractalGeometry.Ergodic

namespace BanajiYu.Continue45

variable {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
  [MeasurableSpace X] [BorelSpace X] {P : Measure X}
  [IsProbabilityMeasure P] [P.IsOpenPosMeasure] {T : X → X}

theorem moment_rate_exists (erg : Ergodic T P) (motion : LipschitzWith 1 T)
    (μ : X → Measure ℝ) [∀ x, IsProbabilityMeasure (μ x)] {H : ℝ} (hH : 0 ≤ H)
    (hull : ∀ x, μ x (Icc (-H) H)ᶜ=0) {q : ℝ} (hq : 1 ≤ q)
    {K B : ℝ} (hK : 1 ≤ K) (hB : 1 ≤ B)
    (prod : ∀ s m x, lqSum (μ x) q (s+m) ≤
      K*lqSum (μ x) q s*lqSum (μ (T^[s] x)) q m)
    (near : ∀ m, ∃ δ > 0, ∀ x y, dist x y < δ → lqSum (μ y) q m ≤ B*lqSum (μ x) q m) :
    ∃ τ : ℝ, (∀ᵐ x ∂P, Tendsto (lqExponent (μ x) q) atTop (𝓝 τ)) ∧
      ∀ b < τ, ∀ᶠ n : ℕ in atTop, ∀ x, lqSum (μ x) q n ≤ (2:ℝ)^(-(b*n)) := by
  let e (n : ℕ) (x : X) := lqSum (μ x) q n
  let l (n : ℕ) (x : X) := Real.logb 2 (e n x)
  let D := Real.logb 2 K
  let C := Real.logb 2 B
  let A := (q-1)*(Real.logb 2 (2*H+2)+1)
  let g (n : ℕ) (x : X) := l n x+D-n*D
  have k0 : 0 < K := zero_lt_one.trans_le hK
  have b0 : 0 < B := zero_lt_one.trans_le hB
  have d0 : 0 ≤ D := Real.logb_nonneg (b := 2) (by norm_num) hK
  have c0 : 0 ≤ C := Real.logb_nonneg (b := 2) (by norm_num) hB
  have pos (n : ℕ) (x : X) : 0 < e n x := lqSum_pos hH (hull x) hq n
  have up (n : ℕ) (x : X) : l n x ≤ 0 :=
    Real.logb_nonpos (b := 2) (by norm_num) (pos n x).le (lqSum_le_one _ hq _)
  have subadd : IsSubadditiveCocycle T g := by
    intro n m x
    have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (pos (n+m) x) (prod n m x)
    change _ ≤ Real.logb 2 ((K*e n x)*e m (T^[n] x)) at h
    rw [Real.logb_mul (mul_ne_zero k0.ne' (pos n x).ne') (pos m _).ne',
      Real.logb_mul k0.ne' (pos n x).ne'] at h
    change l (n+m) x ≤ D+l n x+l m (T^[n] x) at h
    dsimp only [g]; push_cast; linarith
  have nonpos (n : ℕ) (hn : 1 ≤ n) (x : X) : g n x ≤ 0 := by
    have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    dsimp only [g]
    linarith [up n x,le_mul_of_one_le_left d0 n1]
  have lower (n : ℕ) (hn : 1 ≤ n) (x : X) : (-A-D)*n ≤ g n x := by
    have h := lqExponent_le hH (hull x) hq n
    change -l n x/n ≤ A at h
    rw [div_le_iff₀ (show (0:ℝ) < n by exact_mod_cast hn)] at h
    dsimp only [g]
    linarith
  have osc (n : ℕ) : ∃ lo hi δ : ℝ, (∀ x, lo ≤ g n x ∧ g n x ≤ hi) ∧ 0 < δ ∧
      ∀ x y, dist x y < δ → g n y ≤ g n x+C := by
    obtain ⟨δ,positive,close⟩ := near n
    let low := ((2*H+2)*2^n)^(1-q)
    have low0 : 0 < low := Real.rpow_pos_of_pos (by positivity) _
    refine ⟨Real.logb 2 low+D-n*D,D-n*D,δ,fun x => ⟨?_,?_⟩,positive,?_⟩
    · have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) low0 (lqSum_ge hH (hull x) hq n)
      dsimp only [g]; change Real.logb 2 low ≤ l n x at h; linarith
    · dsimp only [g]; linarith [up n x]
    · intro x y hd
      have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (pos n y) (close x y hd)
      rw [Real.logb_mul b0.ne' (pos n x).ne'] at h
      change l n y ≤ C+l n x at h
      dsimp only [g]; linarith
  obtain ⟨a,point,uniform⟩ := phase_rate_exists erg motion subadd nonpos lower c0 osc
  refine ⟨-a-D,?_,?_⟩
  · filter_upwards [point] with x hx
    have rate : Tendsto (fun n : ℕ => -(g n x/n)+D/n-D) atTop (𝓝 (-a-D)) := by
      simpa using (hx.neg.add (tendsto_const_div_atTop_nhds_zero_nat D)).sub
        (tendsto_const_nhds (x := D))
    apply rate.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have n0 : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    change -(g n x/n)+D/n-D = -l n x/n
    dsimp only [g]; field_simp; ring
  · intro b hb
    filter_upwards [uniform (-b-D) (by linarith),eventually_ge_atTop 1] with n hn hn1 x
    have n0 : (0:ℝ) < n := by exact_mod_cast hn1
    have h := (div_lt_iff₀ n0).mp (hn x)
    change l n x+D-n*D < (-b-D)*n at h
    apply (Real.logb_le_iff_le_rpow (b := 2) (by norm_num) (pos n x)).mp
    change l n x ≤ -(b*n)
    linarith

#print axioms moment_rate_exists

end BanajiYu.Continue45
