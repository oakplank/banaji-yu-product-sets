import MixtureTransfer

/-! Advance through every dyadic radius. Twelve successive differences
have the same frequency parameter and a summable charge. -/

open Set MeasureTheory Filter Real
open scoped ENNReal Topology

namespace BanajiYu.Continue45
noncomputable section

def dyadicRadius (n : ℕ) : ℝ := 1/(2:ℝ)^n

theorem dyadicRadius_pos (n : ℕ) : 0 < dyadicRadius n := by unfold dyadicRadius; positivity

theorem dyadicRadius_succ (n : ℕ) : dyadicRadius (n+1)=dyadicRadius n/2 := by
  simp only [dyadicRadius,pow_succ]; ring

theorem centeredBox_carried {r : ℝ} (r0 : 0 < r) : centeredBox r (Icc (-r) r)=1 := by
  let := centeredBox_probability r0
  apply (mem_ae_iff_prob_eq_one measurableSet_Icc).mp
  exact Measure.ae_smul_measure ((ae_restrict_mem measurableSet_Ioc).mono
    (fun _ hx => show _ ∈ Icc (-r) r from ⟨hx.1.le,hx.2⟩)) _

theorem dyadic_box_length {F : Set ℝ} (compact : IsCompact F) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (carried : μ F=1) (e : ℕ → ℝ) (ep : ∀ n,0 ≤ e n) (finite : Summable e)
    (step : ∀ᶠ n : ℕ in atTop, ∀ j : ℕ,j < 12 → ∀ S : Set ℝ,MeasurableSet S →
      (μ ∗ centeredBox (dyadicRadius (12*n+j+1))).real S ≤
        (μ ∗ centeredBox (dyadicRadius (12*n+j))).real S+e n) : 0 < volume F := by
  obtain ⟨N,all⟩ := eventually_atTop.mp step
  let r (n : ℕ) := dyadicRadius (12*(n+N))
  let κ (n : ℕ) := centeredBox (r n)
  let e' (n : ℕ) := (12:ℝ)*e (n+N)
  let (n : ℕ) : IsProbabilityMeasure (κ n) := centeredBox_probability (dyadicRadius_pos _)
  have lim : Tendsto r atTop (𝓝 0) := by
    have t : Tendsto dyadicRadius atTop (𝓝 0) := by
      change Tendsto (fun n : ℕ => 1/(2:ℝ)^n) atTop (𝓝 0)
      simpa only [one_div,← inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : 0 ≤ (2:ℝ)⁻¹) (by norm_num : (2:ℝ)⁻¹ < 1)
    exact t.comp (tendsto_atTop_mono (fun n : ℕ => show n ≤ 12*(n+N) by omega) tendsto_id)
  have sum : Summable e' := ((summable_nat_add_iff N).mpr finite).mul_left (12:ℝ)
  apply volume_pos_of_convolved_steps compact μ carried κ (fun n => ?_) (fun n => ENNReal.ofReal (e' n))
    sum.tsum_ofReal_ne_top (fun n S hs => ?_) r lim (c := 1) zero_lt_one
  · exact (Eventually.of_forall fun n => (centeredBox_carried (dyadicRadius_pos (12*(n+N)))).ge).frequently
  · intro S hz
    change (ENNReal.ofReal (1/(2*r n)) • volume.restrict _) S=0
    rw [Measure.smul_apply,Measure.restrict_le_self.absolutelyContinuous hz,smul_zero]
  · have bundle (j : ℕ) (hj : j ≤ 12) :
        (μ ∗ centeredBox (dyadicRadius (12*(n+N)+j))).real S ≤
        (μ ∗ centeredBox (r n)).real S+(j:ℝ)*e (n+N) := by
      induction j with
      | zero => simp [r]
      | succ j ih =>
        have a := all (n+N) (by omega) j (by omega) S hs
        have b := ih (by omega)
        rw [show 12*(n+N)+(j+1)=12*(n+N)+j+1 by omega]
        push_cast
        linarith
    have h := bundle 12 (by decide)
    rw [show 12*(n+N)+12=12*((n+1)+N) by omega] at h
    have lifted : ENNReal.ofReal ((μ ∗ κ (n+1)).real S) ≤ ENNReal.ofReal ((μ ∗ κ n).real S+e' n) :=
      ENNReal.ofReal_le_ofReal h
    rwa [ENNReal.ofReal_add measureReal_nonneg (mul_nonneg (by norm_num) (ep _)),
      ofReal_measureReal,ofReal_measureReal] at lifted

#print axioms centeredBox_carried
#print axioms dyadic_box_length
end
end BanajiYu.Continue45
