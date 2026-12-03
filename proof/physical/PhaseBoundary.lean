import WindowCocycle

/-! Moving a real phase through an integer boundary introduces finitely
many honest prefix translations. The actual peak two-copy window at each
radius changes by at most a fixed ratio, uniformly in all phases. -/

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace BanajiYu.Continue45

noncomputable section

/-- Adding an independent finite prefix never increases the peak two-copy
window. Matching one chosen prefix in the two copies supplies a lower bound. -/
theorem translated_prefix_peak {J : Type*} [Fintype J] (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (p : J → ℝ≥0∞) (d : J → ℝ)
    (split : μ = ∑ j, p j • ν.map (fun y => 1*y+d j)) (z : J) (r : ℝ) :
    (p z)^2 * peakWindow (differenceLaw ν) r ≤ peakWindow (differenceLaw μ) r ∧
      peakWindow (differenceLaw μ) r ≤ peakWindow (differenceLaw ν) r := by
  classical
  let q (j : J × J) := p j.1*p j.2
  let shift (j : J × J) := d j.1-d j.2
  have pairs := differenceLaw_block μ ν p d 1 split
  have weights : ∑ j,q j = 1 := by
    have h := congrArg (fun η : Measure ℝ => η univ) pairs
    have allmap (j : J × J) : ((differenceLaw ν).map (fun y => 1*y+(d j.1-d j.2))) univ = 1 := by
      rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]
      simp
    simpa only [q,Measure.finsetSum_apply,Measure.smul_apply,smul_eq_mul,measure_univ,allmap,mul_one]
      using h.symm
  have cells (t : ℝ) : differenceLaw μ (window t r) =
      ∑ j,q j * differenceLaw ν (window (t-shift j) r) := by
    conv_lhs => rw [pairs]
    simp only [Measure.finsetSum_apply,Measure.smul_apply,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [Measure.map_apply (by fun_prop) (window_meas _ _)]
    congr 2
    ext y
    change |1*y+(d j.1-d j.2)-t| ≤ r ↔ |y-(t-shift j)| ≤ r
    rw [show 1*y+(d j.1-d j.2)-t=y-(t-shift j) by dsimp [shift]; ring]
  constructor
  · unfold peakWindow
    rw [ENNReal.mul_iSup]
    apply iSup_le
    intro t
    refine le_trans ?_ (le_iSup (fun t => differenceLaw μ (window t r)) t)
    rw [cells]
    have h := Finset.single_le_sum (f := fun j : J × J => q j* differenceLaw ν (window (t-shift j) r))
      (fun _ _ => bot_le) (Finset.mem_univ (z,z))
    simpa [q,shift,pow_two] using h
  · apply iSup_le
    intro t
    rw [cells]
    calc
      _ ≤ ∑ j,q j*peakWindow (differenceLaw ν) r := Finset.sum_le_sum
        (fun j _ => mul_le_mul' le_rfl (le_iSup (fun v => differenceLaw ν (window v r)) _))
      _ = _ := by rw [← Finset.sum_mul,weights,one_mul]

/-- Integer shifts of any subset of the coordinate phases can be absorbed
by their own independent words. The comparison constant depends only on
the chosen words and probabilities, for all real phases, directions and radii. -/
theorem physical_integer_phase_peak {k : ℕ} (I : Fin k → Type) [∀ i, Fintype (I i)]
    (μ : Fin k → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] (p : (i : Fin k) → I i → ℝ≥0∞)
    (d : (i : Fin k) → I i → ℝ) (L : Fin k → ℝ)
    (stat : ∀ i, μ i = ∑ j,p i j • (μ i).map (fun y => Real.exp (-L i)*y+d i j))
    (n : Fin k → ℕ) (z : (i : Fin k) → Fin (n i) → I i) (θ v : Fin k → ℝ) (r : ℝ) :
    let P (t : Fin k → ℝ) := peakWindow (differenceLaw
      (projectedAxes μ (fun i => v i*Real.exp (L i*t i)))) r
    (∏ i,∏ j,p i (z i j))^2*P θ ≤ P (fun i => θ i+n i) ∧
      P (fun i => θ i+n i) ≤ P θ := by
  let u (i : Fin k) := (Real.exp (-L i))^(n i)
  let w (i : Fin k) := v i*Real.exp (L i*(θ i+n i))
  let w' (i : Fin k) := v i*Real.exp (L i*θ i)
  let J (i : Fin k) := Fin (n i) → I i
  let prob (i : Fin k) (t : J i) := ∏ j,p i (t j)
  let tr (i : Fin k) (t : J i) := prefixShift (Real.exp (-L i)) (d i) t
  have ax (i) : μ i = ∑ j,prob i j • (μ i).map (fun x => u i*x+tr i j) :=
    stationary_prefix_split _ _ _ _ (stat i) (n i)
  have aspect (i) : w i*u i=1*w' i := by
    dsimp [w,u,w']
    rw [← Real.exp_nat_mul,mul_assoc,← Real.exp_add,one_mul]
    congr 2
    ring
  have h := projected_axes_split J μ μ prob tr u w w' 1 ax aspect
  exact translated_prefix_peak _ _ _ _ h z r

#print axioms translated_prefix_peak
#print axioms physical_integer_phase_peak

end
end BanajiYu.Continue45
