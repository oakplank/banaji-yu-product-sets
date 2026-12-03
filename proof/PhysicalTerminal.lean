import PhysicalRate
import TerminalSpectrum
import DrivenTerminal

/-! Real-line convolution flattening at almost every physical terminal
phase. Each order at which the common spectrum is differentiable and
subcritical is covered by the same full-measure set of terminal phases. -/

open MeasureTheory Filter Topology Set FractalGeometry FractalGeometry.Lq
open scoped ENNReal

namespace BanajiYu.Continue45

noncomputable section

variable {k : ℕ} (I : Fin k → Type) [∀ i, Fintype (I i)] (μ : Fin k → Measure ℝ)
  [∀ i, IsProbabilityMeasure (μ i)] (p : (i : Fin k) → I i → ℝ≥0∞)
  (d : (i : Fin k) → I i → ℝ) (L : Fin k → ℝ) (hL : ∀ i, 0 < L i)
  (stat : ∀ i, μ i=∑ j,p i j • (μ i).map (fun x => Real.exp (-L i)*x+d i j))

def dyadicBlock (s : ℕ) : CoordinateBlock k (ClockPhases k) :=
  physicalClock I μ p d ((s:ℝ)*Real.log 2) (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))
    L hL stat

theorem actual_dyadic_prefix (v : Fin k → ℝ) (θ : ClockPhases k) (s : ℕ) :
    let C := dyadicBlock I μ p d L hL stat s
    let w (j : C.Word θ) := ∏ i,C.p θ i (j i)
    (∑ j,w j=1) ∧ (∀ j,w j ≠ ⊤) ∧ clockProjection μ L v θ = ∑ j,ENNReal.ofReal (w j).toReal •
      (clockProjection μ L v ((nextPhase (Real.log 2) L)^[s] θ)).map (fun y => (1/(2:ℝ)^s)*y+C.shift v θ j) := by
  intro C w
  have scale : C.b=1/(2:ℝ)^s := by
    change Real.exp (-((s:ℝ)*Real.log 2))=_
    rw [Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by norm_num),one_div]
  have advance : C.T θ=(nextPhase (Real.log 2) L)^[s] θ := by
    rw [phase_step_iterate]
    funext i
    apply Subtype.ext
    change Int.fract (_+((s:ℝ)*Real.log 2)/L i) = Int.fract _
    congr 1; ring
  have split := C.projection_split v θ
  change clockProjection μ L v θ = ∑ j,w j • (clockProjection μ L v (C.T θ)).map
    (fun x => C.b*x+C.shift v θ j) at split
  rw [scale,advance] at split
  let ν := clockProjection μ L v ((nextPhase (Real.log 2) L)^[s] θ)
  have full (j : C.Word θ) : (ν.map (fun x => 1/(2:ℝ)^s*x+C.shift v θ j)) univ=1 := by
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]; simp
  have total : ∑ j,w j=1 := by
    have eq := congrArg (fun η : Measure ℝ => η univ) split
    simpa only [Measure.finsetSum_apply,Measure.smul_apply,smul_eq_mul,full,measure_univ,mul_one] using eq.symm
  have finite (j : C.Word θ) : w j ≠ ⊤ := by
    have h : w j ≤ ∑ i,w i := Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ j)
    exact ne_of_lt ((h.trans_eq total).trans_lt ENNReal.one_lt_top)
  exact ⟨total,finite,by simpa only [ENNReal.ofReal_toReal (finite _)] using split⟩

include hL stat in
theorem physical_ae_terminal_flattening (v : Fin k → ℝ) (digit : (i : Fin k) → I i)
    (positive : ∀ i, 0 < (p i (digit i)).toReal) {H : ℝ} (hH : 0 ≤ H)
    (hull : ∀ i, ∀ᵐ x ∂μ i, |x| ≤ H) {R : ℝ} (hR : 0 ≤ R)
    (carried : ∀ θ, clockProjection μ L v θ (Icc (-R) R)ᶜ=0) (small : 4*R < 1) :
    let turn := torusTurn (Real.log 2) L
    let law (x : clockGroup turn) := clockProjection μ L v (torusPhases (x:UnitTorus k))
    ∀ᵐ x ∂clockHaar turn, ∀ q : ℝ, 1 < q → DifferentiableAt ℝ (lqSpectrum (law x)) q →
      lqSpectrum (law x) q < q-1 → Flattening (law x) q := by
  intro turn law
  have rates := terminal_all_orders (clockHaar turn) law hR (fun x => carried _)
    (fun r hr => physical_reachable_moment_rate I μ p d L v stat digit positive hH hull
      hL hR carried small hr.le)
  filter_upwards [rates] with x all q hq hd gap
  let θ := torusPhases (x:UnitTorus k)
  let C (s : ℕ) := dyadicBlock I μ p d L hL stat s
  let next (s : ℕ) := (groupTurn turn+·)^[s] x
  have rep (s : ℕ) : torusPhases ((next s):UnitTorus k)=(nextPhase (Real.log 2) L)^[s] θ :=
    ((torus_clock_step (Real.log 2) L).iterate_right s) x
  refine driven_terminal_flattening (law x) (fun s => law (next s)) (fun s => (C s).Word θ)
    (fun s j => (∏ i,(C s).p θ i (j i)).toReal) (fun s => (C s).shift v θ)
    (fun _ _ => ENNReal.toReal_nonneg) ?_ hR (carried _) (fun s => carried _) small hq hd gap
    (fun v hv => (all v hv).1) ?_
  · intro s
    have h := (actual_dyadic_prefix I μ p d L hL stat v θ s).2.2
    rw [← rep s] at h
    exact h
  · intro v hv b hb
    filter_upwards [(all v (hq.trans_le hv)).2 b hb] with n hn s using hn (next s)

#print axioms actual_dyadic_prefix
#print axioms physical_ae_terminal_flattening

end
end BanajiYu.Continue45
