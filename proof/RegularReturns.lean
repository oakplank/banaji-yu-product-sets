import TerminalPhase
import PrefixPressure

/-! Match the initial moment of a long stopped prefix with its terminal
tail. Both word separation and the outer-scale lower bound are imposed on
the same varying starting phase. -/

open MeasureTheory Filter Topology Set FractalGeometry FractalGeometry.Lq

namespace BanajiYu.Continue45

theorem regular_returning_prefixes {X : Type*} [MeasurableSpace X] (P : Measure X)
    [IsFiniteMeasure P] {T S : X → X} (undo : Function.LeftInverse T S)
    (preserve : MeasurePreserving S P P) (sep : ℕ → Set X) (sepM : ∀ n, MeasurableSet (sep n))
    (sepAE : ∀ᵐ x ∂P, ∀ᶠ n : ℕ in atTop, x ∈ sep n)
    (E : ℕ → X → ℝ) (em : ∀ n, Measurable (E n)) (τ : ℝ)
    (rate : ∀ᵐ x ∂P, ∀ δ > 0, ∀ᶠ n : ℕ in atTop, dyadicDecay (τ+δ) n ≤ E n x) :
    ∀ᵐ x ∂P, ∀ δ > 0, ∀ R : ℕ, ∃ᶠ n : ℕ in atTop, ∃ y, T^[n] y=x ∧ y ∈ sep n ∧
      dyadicDecay ((τ+δ)*(1+R)) n ≤ E (n+R*n) y := by
  let a (j : ℕ) := 1/((j:ℝ)+1)
  let G (j N : ℕ) := {x | ∀ n ≥ N, x ∈ sep n ∧ dyadicDecay (τ+a j) n ≤ E n x}
  have meas (j N : ℕ) : NullMeasurableSet (G j N) P := by
    apply MeasurableSet.nullMeasurableSet
    change MeasurableSet {x | ∀ n ≥ N, x ∈ sep n ∧ _ ≤ E n x}
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro n
    by_cases hn : N ≤ n
    · simpa only [hn,true_imp_iff,Set.ofPred_and,Set.ofPred_mem_eq] using (sepM n).inter (measurableSet_le
        (measurable_const (a := dyadicDecay (τ+a j) n)) (em n))
    · simp [hn]
  have coverage : ∀ᵐ x ∂P, ∀ j, ∃ N, x ∈ G j N := by
    filter_upwards [sepAE,rate] with x hx hh j
    exact eventually_atTop.mp (hx.and (hh (a j) (by dsimp [a]; positivity)))
  filter_upwards [returning_prefixes P undo preserve G meas coverage] with x back δ hd R
  obtain ⟨j,hj⟩ := exists_nat_one_div_lt hd
  obtain ⟨N,_,returns⟩ := back j
  apply ((returns 1 (by omega)).and_eventually (eventually_ge_atTop N)).mono
  rintro n ⟨⟨_,y,good,endAt⟩,hn⟩
  have low := (good (n+R*n) (by omega)).2
  refine ⟨y,endAt,(good n hn).1,le_trans ?_ low⟩
  unfold dyadicDecay
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  have h : a j ≤ δ := hj.le
  have h' := mul_le_mul_of_nonneg_right h (show 0 ≤ (n:ℝ)+R*n by positivity)
  linarith

theorem actual_lower_rate {μ : Measure ℝ} [IsProbabilityMeasure μ] {H : ℝ} (hH : 0 ≤ H)
    (hull : μ (Icc (-H) H)ᶜ=0) {q : ℝ} (hq : 1 ≤ q) {τ : ℝ}
    (lim : Tendsto (lqExponent μ q) atTop (𝓝 τ)) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, dyadicDecay (τ+δ) n ≤ lqSum μ q n := by
  filter_upwards [lim.eventually (gt_mem_nhds (show τ<τ+δ by linarith)),eventually_ge_atTop 1] with n h hn
  apply (Real.le_logb_iff_rpow_le (b := 2) (by norm_num) (lqSum_pos hH hull hq n)).mp
  change -Real.logb 2 (lqSum μ q n)/n < τ+δ at h
  rw [div_lt_iff₀ (show (0:ℝ)<n by exact_mod_cast hn)] at h
  linarith

#print axioms regular_returning_prefixes
#print axioms actual_lower_rate

end BanajiYu.Continue45
