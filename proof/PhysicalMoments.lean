import DrivenCocycle
import ReachablePhases

/-! The dyadic global moment product for the actual independent coordinate
laws. One time step is log 2, with any number of individual coordinate
digits, including zero. No relation between the contraction rates is needed. -/

open MeasureTheory Set FractalGeometry FractalGeometry.Lq
open scoped ENNReal

namespace BanajiYu.Continue45

noncomputable section

def clockProjection {k : ℕ} (μ : Fin k → Measure ℝ) (L v : Fin k → ℝ) (θ : ClockPhases k) :=
  projectedAxes μ (fun i => v i*Real.exp (L i*(θ i:ℝ)))

instance {k : ℕ} (μ : Fin k → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] (L v) (θ : ClockPhases k) :
    IsProbabilityMeasure (clockProjection μ L v θ) := inferInstanceAs (IsProbabilityMeasure (projectedAxes _ _))

theorem phase_step_iterate {k : ℕ} (a : ℝ) (L : Fin k → ℝ) (θ : ClockPhases k) (s : ℕ) :
    (nextPhase a L)^[s] θ = phaseAt a L θ s := by
  induction s with
  | zero => simp [phaseAt_zero]
  | succ s ih => rw [Function.iterate_succ_apply',ih,phaseAt_step]

/-- The projected dyadic q-moment satisfies a submultiplicative estimate
with one scale-independent constant at all true clock phases. A common
rescaling of the reference scalar projection supplies the small tail hull. -/
theorem physical_moment_product {k : ℕ} (I : Fin k → Type) [∀ i, Fintype (I i)]
    (μ : Fin k → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] (p : (i : Fin k) → I i → ℝ≥0∞)
    (d : (i : Fin k) → I i → ℝ) (L v : Fin k → ℝ) (hL : ∀ i, 0 < L i)
    (stat : ∀ i, μ i = ∑ j,p i j • (μ i).map (fun y => Real.exp (-L i)*y+d i j))
    {H : ℝ} (hull : ∀ θ, clockProjection μ L v θ (Icc (-H) H)ᶜ = 0) (small : 4*H < 1)
    {q : ℝ} (hq : 1 ≤ q) (s m : ℕ) (θ : ClockPhases k) :
    lqSum (clockProjection μ L v θ) q (s+m) ≤
      ((3:ℝ)^q*(3^(q-1)*3))*lqSum (clockProjection μ L v θ) q s *
        lqSum (clockProjection μ L v ((nextPhase (Real.log 2) L)^[s] θ)) q m := by
  let a := Real.log 2
  have ha : 0 ≤ a := Real.log_nonneg (by norm_num)
  let C := physicalClock I μ p d ((s:ℝ)*a) (mul_nonneg (Nat.cast_nonneg _) ha) L hL stat
  let w (j : C.Word θ) := ∏ i,C.p θ i (j i)
  have scale : C.b=1/(2:ℝ)^s := by
    change Real.exp (-((s:ℝ)*Real.log 2))=_
    rw [Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by norm_num),one_div]
  have advance : C.T θ=(nextPhase a L)^[s] θ := by
    rw [phase_step_iterate]
    funext i
    apply Subtype.ext
    change Int.fract (_+((s:ℝ)*a)/L i) = Int.fract _
    congr 1
    ring
  have split := C.projection_split v θ
  change clockProjection μ L v θ = ∑ j, w j • (clockProjection μ L v (C.T θ)).map
    (fun x => C.b*x+C.shift v θ j) at split
  rw [scale,advance] at split
  let ν := clockProjection μ L v ((nextPhase a L)^[s] θ)
  have total : ∑ j,w j=1 := by
    have h := congrArg (fun η : Measure ℝ => η univ) split
    have full (j : C.Word θ) : (ν.map (fun x => 1/(2:ℝ)^s*x+C.shift v θ j)) univ=1 := by
      rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]; simp
    simpa only [Measure.finsetSum_apply,Measure.smul_apply,smul_eq_mul,full,measure_univ,mul_one] using h.symm
  have finite (j : C.Word θ) : w j ≠ ⊤ := by
    have h : w j ≤ ∑ k,w k := Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ j)
    rw [total] at h
    exact ne_of_lt (h.trans_lt ENNReal.one_lt_top)
  have realSplit : clockProjection μ L v θ = ∑ j, ENNReal.ofReal (w j).toReal •
      ν.map (fun x => (1/(2:ℝ)^(s+0))*x+C.shift v θ j) := by
    simpa only [Nat.add_zero,ENNReal.ofReal_toReal (finite _)] using split
  have h := driven_global_dyadic (fun j => (w j).toReal) (C.shift v θ) (fun _ => ENNReal.toReal_nonneg)
    s m 0 realSplit (hull _) (by simpa using small) hq
  simpa only [pow_zero,show (1:ℝ)+2=3 by norm_num] using h

#print axioms phase_step_iterate
#print axioms physical_moment_product

end
end BanajiYu.Continue45
