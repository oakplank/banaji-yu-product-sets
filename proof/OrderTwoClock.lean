import ClockDimension
import FractalGeometry.Entropy.Lq.Main

/-! The second moment follows by testing a differentiability order strictly
between one and two. Only the raw second moment of the word weights is needed. -/

open MeasureTheory Filter Topology Set FractalGeometry FractalGeometry.Lq

namespace BanajiYu.Continue45

theorem weight_moment_interpolation {J : Type*} [Fintype J] (w : J → ℝ)
    (hw : ∀ j, 0 ≤ w j) (total : ∑ j,w j=1) {q : ℝ} (hq : 1 < q) (hq2 : q ≤ 2) :
    (∑ j,(w j)^q) ≤ (∑ j,(w j)^2)^(q-1) := by
  have c := Real.concaveOn_rpow (show 0 ≤ q-1 by linarith) (show q-1 ≤ 1 by linarith)
  have h := c.le_map_sum (fun j _ => hw j) total (fun j _ => (hw j : w j ∈ Ici (0:ℝ)))
  change (∑ j,w j*(w j)^(q-1)) ≤ (∑ j,w j*w j)^(q-1) at h
  have ident (j : J) : w j*(w j)^(q-1)=(w j)^q := by
    rw [mul_comm,rpow_sub_one_mul_self (hw j) hq.le]
  simpa only [ident,← sq] using h

theorem raw_moment_from_pairs {X : Type*} (J : X → ℕ → Type) [∀ x n, Fintype (J x n)]
    (w : (x : X) → (n : ℕ) → J x n → ℝ) (hw : ∀ x n j, 0 ≤ w x n j)
    (total : ∀ x n, ∑ j,w x n j=1) (pairs : ∀ᶠ n : ℕ in atTop, ∀ x, (∑ j,(w x n j)^2) ≤ dyadicDecay 1 n)
    {q : ℝ} (hq : 1 < q) (hq2 : q ≤ 2) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ x, (∑ j,(w x n j)^q) ≤ dyadicDecay (q-1-δ) n := by
  filter_upwards [pairs] with n pn x
  calc
    _ ≤ _ := weight_moment_interpolation (w x n) (hw x n) (total x n) hq hq2
    _ ≤ (dyadicDecay 1 n)^(q-1) := Real.rpow_le_rpow (Finset.sum_nonneg (fun j _ => sq_nonneg _))
      (pn x) (by linarith)
    _ ≤ _ := by
      unfold dyadicDecay
      rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      nlinarith [mul_nonneg hd.le (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

/-- A deficit at order two would give a differentiable subcritical order
at an actual reference phase. The same order tests almost every phase. -/
theorem full_second_rate {X : Type*} [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]
    (μ : X → Measure ℝ) [∀ x, IsProbabilityMeasure (μ x)] {H : ℝ} (hH : 0 ≤ H)
    (hull : ∀ x, μ x (Icc (-H) H)ᶜ=0)
    (rates : ∀ r : ℝ, 1 < r → ∃ τ : ℝ, (∀ᵐ x ∂P, Tendsto (lqExponent (μ x) r) atTop (𝓝 τ)) ∧
      ∀ b < τ, ∀ᶠ n : ℕ in atTop, ∀ x, lqSum (μ x) r n ≤ dyadicDecay b n)
    (pressure : ∀ r ∈ Ioo (1:ℝ) 2, ∀ᵐ x ∂P, DifferentiableAt ℝ (lqSpectrum (μ x)) r →
      lqSpectrum (μ x) r < r-1 → r-1 ≤ lqSpectrum (μ x) r) :
    ∀ b < (1:ℝ), ∀ᶠ n : ℕ in atTop, ∀ x, lqSum (μ x) 2 n ≤ dyadicDecay b n := by
  obtain ⟨z,profile⟩ := common_terminal_profile P μ hH hull (fun r hr => rates r hr)
  obtain ⟨τ,ae2,all2⟩ := rates 2 (by norm_num)
  have same : lqSpectrum (μ z) 2=τ := by
    obtain ⟨x,eq,lim⟩ := (profile.and ae2).exists
    rw [← eq 2 (by norm_num)]
    exact lim.liminf_eq
  have full : 1 ≤ τ := by
    by_contra h
    have small : max 1 (τ+1)<(2:ℝ) := max_lt (by norm_num) (by linarith [lt_of_not_ge h])
    obtain ⟨r,⟨lo,hi⟩,diff⟩ := exists_differentiableAt_lqSpectrum hH (hull z) (le_max_left ..) small
    have hr : 1 < r := (le_max_left ..).trans_lt lo
    have gap : lqSpectrum (μ z) r < r-1 := by
      have mono := lqSpectrum_mono hH (hull z) hr.le hi.le
      rw [same] at mono
      linarith [(le_max_right 1 (τ+1)).trans_lt lo]
    obtain ⟨x,eq,rigid⟩ := (profile.and (pressure r ⟨hr,hi⟩)).exists
    have near : lqSpectrum (μ x) =ᶠ[𝓝 r] lqSpectrum (μ z) := by
      filter_upwards [Ioi_mem_nhds hr] with y hy using eq y hy
    have dx : DifferentiableAt ℝ (lqSpectrum (μ x)) r := diff.congr_of_eventuallyEq near
    have gx : lqSpectrum (μ x) r < r-1 := by rwa [eq r hr]
    exact (not_le_of_gt gx) (rigid dx gx)
  exact fun b hb => all2 b (hb.trans_le full)

#print axioms weight_moment_interpolation
#print axioms raw_moment_from_pairs
#print axioms full_second_rate

end BanajiYu.Continue45
