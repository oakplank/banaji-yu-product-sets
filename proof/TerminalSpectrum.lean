import FractalGeometry.Entropy.Lq.Section4
import Mathlib.Analysis.Convex.Continuous

/-! A countable intersection of rational moment rates is enough for the
actual terminal law to supply the reference spectrum at every real order. -/

open MeasureTheory Filter Topology Set FractalGeometry FractalGeometry.Lq

namespace BanajiYu.Continue45

theorem terminal_all_orders {X : Type*} [MeasurableSpace X] (P : Measure X)
    (μ : X → Measure ℝ) [∀ x, IsProbabilityMeasure (μ x)] {H : ℝ} (hH : 0 ≤ H)
    (hull : ∀ x, μ x (Icc (-H) H)ᶜ=0)
    (rates : ∀ r : ℚ, 1 < (r:ℝ) → ∃ τ : ℝ,
      (∀ᵐ x ∂P, Tendsto (lqExponent (μ x) r) atTop (𝓝 τ)) ∧
      ∀ b < τ, ∀ᶠ n : ℕ in atTop, ∀ x, lqSum (μ x) r n ≤ (2:ℝ)^(-(b*n))) :
    ∀ᵐ x ∂P, ∀ q : ℝ, 1 < q →
      Tendsto (lqExponent (μ x) q) atTop (𝓝 (lqSpectrum (μ x) q)) ∧
      ∀ b < lqSpectrum (μ x) q, ∀ᶠ n : ℕ in atTop, ∀ y, lqSum (μ y) q n ≤ (2:ℝ)^(-(b*n)) := by
  have base : ∀ᵐ x ∂P, ∀ r : ℚ, 1 < (r:ℝ) →
      Tendsto (lqExponent (μ x) r) atTop (𝓝 (lqSpectrum (μ x) r)) ∧
      ∀ b < lqSpectrum (μ x) r, ∀ᶠ n : ℕ in atTop, ∀ y, lqSum (μ y) r n ≤ (2:ℝ)^(-(b*n)) := by
    apply ae_all_iff.mpr
    intro r
    by_cases hr : 1 < (r:ℝ)
    · obtain ⟨a,ha,hu⟩ := rates r hr
      filter_upwards [ha] with x hx _
      have eq : lqSpectrum (μ x) r=a := hx.liminf_eq
      rw [eq]
      exact ⟨hx,hu⟩
    · exact .of_forall (fun _ h => (hr h).elim)
  filter_upwards [base] with x all q hq
  have con : ContinuousAt (lqSpectrum (μ x)) q := by
    have h := (concaveOn_lqSpectrum hH (hull x)).continuousOn_interior
    rw [interior_Ici] at h
    exact h.continuousAt (Ioi_mem_nhds hq)
  have Lmono {u v : ℝ} (h1 : 1 ≤ u) (hv : u ≤ v) (n : ℕ) :
      lqExponent (μ x) u n ≤ lqExponent (μ x) v n := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    exact neg_le_neg (Real.logb_le_logb_of_le (by norm_num)
      (lqSum_pos hH (hull x) (h1.trans hv) n) (lqSum_anti _ h1 hv n))
  constructor
  · rw [tendsto_order]
    constructor
    · intro b hb
      exact eventually_lt_of_lt_liminf hb (isBoundedUnder_ge_lqExponent hq.le)
    · intro b hb
      obtain ⟨δ,hd,near⟩ := Metric.continuousAt_iff.mp con (b-lqSpectrum (μ x) q) (sub_pos.mpr hb)
      obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (show q < q+δ by linarith)
      have hsmall := near (x := (r:ℝ)) (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
      rw [Real.dist_eq,abs_lt] at hsmall
      have hbound : lqSpectrum (μ x) r < b := by linarith [hsmall.2]
      filter_upwards [((all r (hq.trans hr)).1).eventually (gt_mem_nhds hbound)] with n hn
      exact (Lmono hq.le hr.le n).trans_lt hn
  · intro b hb
    obtain ⟨δ,hd,near⟩ := Metric.continuousAt_iff.mp con (lqSpectrum (μ x) q-b) (sub_pos.mpr hb)
    obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (show max 1 (q-δ) < q by exact max_lt hq (by linarith))
    obtain ⟨r1,rd⟩ := max_lt_iff.mp hr
    have hsmall := near (x := (r:ℝ)) (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
    rw [Real.dist_eq,abs_lt] at hsmall
    have hb' : b < lqSpectrum (μ x) r := by linarith [hsmall.1]
    filter_upwards [(all r r1).2 b hb'] with n hn y
    exact (lqSum_anti (μ y) r1.le hr'.le n).trans (hn y)

#print axioms terminal_all_orders

end BanajiYu.Continue45
