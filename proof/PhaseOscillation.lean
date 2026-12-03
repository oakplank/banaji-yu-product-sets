import UniformPhase

/-! A uniform additive bound on the jumps of a log-moment costs no
asymptotic exponent. The majorants below are constructed from the given
function. Measurability of the unmodified functions is unnecessary. -/

open MeasureTheory Filter Topology Set FractalGeometry.Ergodic

namespace BanajiYu.Continue45

/-- A bounded function whose oscillation at distances below δ is at most C
has a continuous majorant between f and f+C. The Lipschitz constant of the
majorant may depend on δ and on the range of f. -/
theorem majorant_of_local_oscillation {X : Type*} [MetricSpace X] [Nonempty X]
    (f : X → ℝ) {lo hi C δ : ℝ} (bounds : ∀ x, lo ≤ f x ∧ f x ≤ hi)
    (hC : 0 ≤ C) (hd : 0 < δ) (near : ∀ x y, dist x y < δ → f y ≤ f x+C) :
    ∃ h : X → ℝ, Continuous h ∧ ∀ x, f x ≤ h x ∧ h x ≤ f x+C := by
  let K := (hi-lo)/δ
  have hx := bounds (Classical.arbitrary X)
  have K0 : 0 ≤ K := div_nonneg (by linarith [hx.1,hx.2]) hd.le
  have Kd : K*δ=hi-lo := div_mul_cancel₀ _ hd.ne'
  let h (x : X) := ⨆ y, f y-K*dist x y
  have bd (x : X) : BddAbove (range (fun y => f y-K*dist x y)) :=
    ⟨hi,fun _ ⟨y,hy⟩ => hy ▸ (sub_le_self _ (mul_nonneg K0 dist_nonneg)).trans (bounds y).2⟩
  have term (x y : X) : f y-K*dist x y ≤ h x := le_ciSup (bd x) y
  have move (x y : X) : h x ≤ h y+K*dist x y := by
    apply ciSup_le
    intro u
    have tri := mul_le_mul_of_nonneg_left (dist_triangle y x u) K0
    rw [dist_comm y x] at tri
    linarith [term y u]
  have lip : LipschitzWith ⟨K,K0⟩ h := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,abs_le]
    change - (K*dist x y) ≤ h x-h y ∧ h x-h y ≤ K*dist x y
    have h1 := move x y
    have h2 := move y x
    rw [dist_comm y x] at h2
    constructor <;> linarith
  refine ⟨h,lip.continuous,fun x => ⟨by simpa using term x x,?_⟩⟩
  apply ciSup_le
  intro y
  by_cases close : dist x y < δ
  · exact (sub_le_self _ (mul_nonneg K0 dist_nonneg)).trans (near x y close)
  · have gap := mul_le_mul_of_nonneg_left (le_of_not_gt close) K0
    rw [Kd] at gap
    linarith [(bounds y).2,(bounds x).1]

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] {T : X → X}

/-- For a nonpositive subadditive family on an ergodic compact isometric
phase space, a common finite local oscillation upgrades any almost-everywhere
rate to every strictly weaker rate uniformly over all phases. The spatial
radius is allowed to shrink arbitrarily fast with block length. -/
theorem uniform_phase_rate_of_ae (erg : Ergodic T μ) (motion : LipschitzWith 1 T)
    {g : ℕ → X → ℝ} (subadd : IsSubadditiveCocycle T g)
    (nonpos : ∀ n, 1 ≤ n → ∀ x, g n x ≤ 0)
    {C : ℝ} (hC : 0 ≤ C)
    (osc : ∀ n, ∃ lo hi δ : ℝ, (∀ x, lo ≤ g n x ∧ g n x ≤ hi) ∧ 0 < δ ∧
      ∀ x y, dist x y < δ → g n y ≤ g n x+C)
    {a b : ℝ} (hab : a < b) (rate : ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, g n x/(n:ℝ) ≤ a) :
    ∀ᶠ n : ℕ in atTop, ∀ x, g n x/(n:ℝ) < b := by
  classical
  let _ : Nonempty X := ⟨rate.exists.choose⟩
  have major (n : ℕ) : ∃ h : X → ℝ, Continuous h ∧ ∀ x, g n x ≤ h x ∧ h x ≤ g n x+C := by
    obtain ⟨lo,hi,δ,bound,hd,hn⟩ := osc n
    exact majorant_of_local_oscillation _ bound hC hd hn
  choose H Hc HB using major
  let W (n : ℕ) (x : X) := max a (H n x/(n:ℝ))
  have wc (n : ℕ) : Continuous (W n) := continuous_const.max ((Hc n).div_const _)
  have upper (n : ℕ) (x : X) : H n x/(n:ℝ) ≤ C := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using hC
    · have n1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      rw [div_le_iff₀ (by positivity : (0:ℝ) < n)]
      calc
        H n x ≤ g n x+C := (HB n x).2
        _ ≤ C := by linarith [nonpos n (by omega) x]
        _ ≤ C*n := le_mul_of_one_le_right hC n1
  have norm (n : ℕ) (x : X) : ‖W n x‖ ≤ |a|+C := by
    rw [Real.norm_eq_abs,abs_le]
    change - (|a|+C) ≤ max a _ ∧ max a _ ≤ |a|+C
    exact ⟨(show - (|a|+C) ≤ a by linarith [neg_abs_le a]).trans (le_max_left ..),
      max_le (by linarith [le_abs_self a]) ((upper n x).trans (by linarith [abs_nonneg a]))⟩
  have top : Tendsto (fun n : ℕ => a+C/n) atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).add (tendsto_const_div_atTop_nhds_zero_nat C)
  have point : ∀ᵐ x ∂μ, Tendsto (fun n => W n x) atTop (𝓝 a) := by
    filter_upwards [rate] with x hx
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds top
      (.of_forall (fun n => le_max_left ..)) ?_
    filter_upwards [hx,eventually_ge_atTop 1] with n hn hn1
    have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
    have h := div_le_div_of_nonneg_right (HB n x).2 n0
    rw [add_div] at h
    exact max_le (by linarith [div_nonneg hC n0]) (by linarith)
  have intconv : Tendsto (fun n => ∫ x, W n x ∂μ) atTop (𝓝 a) := by
    simpa using tendsto_integral_of_dominated_convergence (μ := μ) (fun _ => |a|+C)
      (fun n => (wc n).aestronglyMeasurable) (integrable_const _)
      (fun n => .of_forall (norm n)) point
  obtain ⟨N,hN,hWN⟩ := ((eventually_ge_atTop 1).and (intconv.eventually (gt_mem_nhds hab))).exists
  apply uniform_phase_block_gap erg motion subadd nonpos hN (Hc N) (fun x => (HB N x).1)
  rw [← integral_div]
  refine (integral_mono ?_ ?_ (fun x => le_max_right a (H N x/(N:ℝ)))).trans_lt hWN
  · exact ((Hc N).div_const _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · exact (wc N).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

#print axioms majorant_of_local_oscillation
#print axioms uniform_phase_rate_of_ae

end BanajiYu.Continue45
