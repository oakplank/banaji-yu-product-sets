import DrivenInverse
import TerminalFlattening

/-! Treat a changing-tail terminal law on the real line. The raw law can
be rescaled into the middle half while leaving every next-phase law intact. -/

open MeasureTheory Filter Topology Set FractalGeometry FractalGeometry.Lq
open scoped ENNReal

namespace BanajiYu.Continue45

theorem driven_terminal_flattening (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (ν : ℕ → Measure ℝ) [∀ s, IsProbabilityMeasure (ν s)] (J : ℕ → Type) [∀ s, Fintype (J s)]
    (w d : (s : ℕ) → J s → ℝ) (hw : ∀ s j, 0 ≤ w s j)
    (split : ∀ s, μ = ∑ j, ENNReal.ofReal (w s j) •
      (ν s).map (fun x => (1/(2:ℝ)^s)*x+d s j))
    {R : ℝ} (hR : 0 ≤ R) (raw : μ (Icc (-R) R)ᶜ=0) (tail : ∀ s, ν s (Icc (-R) R)ᶜ=0)
    (small : 4*R < 1) {q : ℝ} (hq : 1 < q)
    (hd : DifferentiableAt ℝ (lqSpectrum μ) q) (gap : lqSpectrum μ q < q-1)
    (lim : ∀ p : ℝ, 1 < p → Tendsto (lqExponent μ p) atTop (𝓝 (lqSpectrum μ p)))
    (rates : ∀ p, q ≤ p → ∀ b < lqSpectrum μ p, ∀ᶠ m : ℕ in atTop, ∀ s,
      lqSum (ν s) p m ≤ (2:ℝ)^(-(b*m))) : Flattening μ q := by
  let g (x : ℝ) := x/2^1+1/2
  let μ' := μ.map g
  have gm : Measurable g := by unfold g; fun_prop
  let _ : IsProbabilityMeasure μ' := ⟨by change μ.map g univ=1; rw [Measure.map_apply gm MeasurableSet.univ]; simp⟩
  have eq (p : ℝ) (hp : 1 < p) : lqSpectrum μ' p=lqSpectrum μ p :=
    (terminal_dyadic_rescale μ p (lim p hp) 1).liminf_eq
  have hd' : DifferentiableAt ℝ (lqSpectrum μ') q := by
    apply hd.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hq] with p hp using eq p hp
  have split' (s : ℕ) : μ'=∑ j,ENNReal.ofReal (w s j) •
      (ν s).map (fun x => (1/(2:ℝ)^(s+1))*x+g (d s j)) := by
    change μ.map g=_
    conv_lhs => rw [split s,Measure.map_finset_sum' gm.aemeasurable]
    apply Finset.sum_congr rfl
    intro j _
    rw [Measure.map_smul _ gm.aemeasurable,Measure.map_map gm (by fun_prop)]
    congr 2
    funext x
    dsimp [g]
    rw [pow_succ]; ring
  have carried : μ' (Icc (3/8:ℝ) (5/8))ᶜ=0 := by
    change μ.map g _=0
    rw [Measure.map_apply gm measurableSet_Icc.compl]
    apply measure_mono_null _ raw
    intro x hx hxR
    apply hx
    change 3/8 ≤ x/2^1+1/2 ∧ x/2^1+1/2 ≤ 5/8
    constructor <;> linarith [hxR.1,hxR.2]
  apply terminal_real_flattening μ hR raw 1 (by omega) (by norm_num; linarith) hq (lim q hq)
  apply driven_inverse_flattening ν J w (fun s j => g (d s j)) hw 1 split' tail
    (by norm_num; linarith) hq hd' ?_ carried (by rwa [eq q hq])
  intro p hp b hb
  exact rates p hp b (by rwa [← eq p (hq.trans_le hp)])

#print axioms driven_terminal_flattening

end BanajiYu.Continue45
