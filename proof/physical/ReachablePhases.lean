import ActualClock
import FifthsResonance

/-! Only the phases reached by the physical clock are needed for the window
recursion. Freely varying every phase can create exact overlaps. -/

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace BanajiYu.Continue45

noncomputable section

def phaseAt {k : ℕ} (a : ℝ) (L : Fin k → ℝ) (θ : ClockPhases k) (n : ℕ) : ClockPhases k :=
  fun i => ⟨Int.fract ((θ i:ℝ)+(n:ℝ)*(a/L i)),Int.fract_nonneg _,Int.fract_lt_one _⟩

theorem phaseAt_zero {k : ℕ} (a : ℝ) (L : Fin k → ℝ) (θ : ClockPhases k) :
    phaseAt a L θ 0 = θ := by
  funext i
  apply Subtype.ext
  simpa [phaseAt] using Int.fract_eq_self.mpr (θ i).property

theorem phaseAt_step {k : ℕ} (a : ℝ) (L : Fin k → ℝ) (θ : ClockPhases k) (n : ℕ) :
    nextPhase a L (phaseAt a L θ n) = phaseAt a L θ (n+1) := by
  funext i
  apply Subtype.ext
  let u := (θ i:ℝ)+(n:ℝ)*(a/L i)
  change Int.fract (Int.fract u+a/L i) = _
  rw [show Int.fract u + a/L i = (u+a/L i)-(⌊u⌋:ℝ) by rw [Int.fract]; ring,
    Int.fract_sub_intCast]
  change Int.fract (u+a/L i) = Int.fract _
  congr 1
  dsimp [u]
  push_cast
  ring

/-- The total number of actual coordinate words equals the single canonical
floor appearing in the exponential-separation theorem. -/
theorem elapsed_clock_depth {k : ℕ} {a : ℝ} (ha : 0 ≤ a) {L : Fin k → ℝ}
    (hL : ∀ i, 0 < L i) (θ : ClockPhases k) (n : ℕ) (i : Fin k) :
    (∑ j ∈ Finset.range n, clockDepth a L (phaseAt a L θ j) i) =
      ⌊(θ i:ℝ)+(n:ℝ)*(a/L i)⌋₊ := by
  have v0 := div_nonneg ha (hL i).le
  have step (j : ℕ) : (clockDepth a L (phaseAt a L θ j) i:ℝ) +
      (phaseAt a L θ (j+1) i:ℝ) = (phaseAt a L θ j i:ℝ)+a/L i := by
    rw [← phaseAt_step]
    let u := (phaseAt a L θ j i:ℝ)+a/L i
    have hu : 0 ≤ u := add_nonneg (phaseAt a L θ j i).property.1 v0
    change (⌊u⌋₊:ℝ) + Int.fract u = u
    rw [natCast_floor_eq_intCast_floor hu,Int.floor_add_fract]
  have counts (j : ℕ) : ((∑ t ∈ Finset.range j, clockDepth a L (phaseAt a L θ t) i : ℕ):ℝ) +
      (phaseAt a L θ j i:ℝ) = (θ i:ℝ)+(j:ℝ)*(a/L i) := by
    induction j with
    | zero => simp [phaseAt_zero]
    | succ j ih =>
      rw [Finset.sum_range_succ,Nat.cast_add,Nat.cast_succ]
      linarith [step j]
  let u := (θ i:ℝ)+(n:ℝ)*(a/L i)
  have hu : 0 ≤ u := add_nonneg (θ i).property.1 (mul_nonneg (Nat.cast_nonneg _) v0)
  have he : (⌊u⌋₊:ℝ) + (phaseAt a L θ n i:ℝ) = u := by
    rw [natCast_floor_eq_intCast_floor hu]
    exact Int.floor_add_fract u
  exact_mod_cast add_right_cancel ((counts n).trans he.symm)

/-- Transfer the exact same projected-law model to any phase parameter that
respects the clock step, including its actual orbit or an invariant subgroup. -/
def CoordinateBlock.reindex {k : ℕ} {Θ Φ : Type*} (C : CoordinateBlock k Θ)
    (index : Φ → Θ) (next : Φ → Φ) (commutes : ∀ φ, C.T (index φ) = index (next φ)) :
    CoordinateBlock k Φ where
  J φ := C.J (index φ)
  finite φ := C.finite (index φ)
  μ := C.μ
  prob := C.prob
  T := next
  b := C.b
  p φ := C.p (index φ)
  digit φ := C.digit (index φ)
  scale φ := C.scale (index φ)
  aspect φ := C.aspect (index φ)
  advance φ i := (C.advance (index φ) i).trans (by rw [commutes φ])
  split φ := C.split (index φ)

theorem CoordinateBlock.reindex_projection {k : ℕ} {Θ Φ : Type*} (C : CoordinateBlock k Θ)
    (index : Φ → Θ) (next : Φ → Φ) (commutes : ∀ φ, C.T (index φ) = index (next φ))
    (w : Fin k → ℝ) (φ : Φ) :
    (C.reindex index next commutes).projection w φ = C.projection w (index φ) := rfl

/-- Every physical point of the shift-one hull has a phase in the full box
off the diagonal at which two labels agree and the thick range has zero
length. Equal clocks started at zero never reach this choice. -/
theorem fifths_off_orbit_overlap (x : Fin 3 → ℝ) (hx : ∀ i, x i ∈ Icc (1:ℝ) (5/4)) :
    ∃ θ : ClockPhases 3, θ 1 ≠ θ 2 ∧
      let y := fun i => x i / Real.exp (Real.log 125*(θ i:ℝ))
      (∃ j k : Label, j ≠ k ∧ digit y j = digit y k) ∧ volume (range (projectedSeries y)) = 0 := by
  classical
  let A : Fin 3 → ℝ := ![12*x 0/(5*x 1),2,1]
  have x1 : 0 < x 1 := zero_lt_one.trans_le (hx 1).1
  have limits (i : Fin 3) : 1 ≤ A i ∧ A i < 125 := by
    fin_cases i
    · change 1 ≤ 12*x 0/(5*x 1) ∧ 12*x 0/(5*x 1) < 125
      rw [le_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
      constructor <;> linarith [(hx 0).1,(hx 0).2,(hx 1).1,(hx 1).2]
    · norm_num [A]
    · norm_num [A]
  have hl : 0 < Real.log 125 := Real.log_pos (by norm_num)
  let θ : ClockPhases 3 := fun i => ⟨Real.log (A i)/Real.log 125,
    div_nonneg (Real.log_nonneg (limits i).1) hl.le,
    (div_lt_one hl).mpr (Real.log_lt_log (zero_lt_one.trans_le (limits i).1) (limits i).2)⟩
  have val (i : Fin 3) : Real.exp (Real.log 125*(θ i:ℝ)) = A i := by
    change Real.exp (Real.log 125*(Real.log (A i)/Real.log 125)) = _
    rw [show Real.log 125*(Real.log (A i)/Real.log 125)=Real.log (A i) by field_simp,
      Real.exp_log (zero_lt_one.trans_le (limits i).1)]
  refine ⟨θ,?_,?_⟩
  · intro he
    have h : A 1 = A 2 := (val 1).symm.trans (by rw [he,val 2])
    change (2:ℝ) = 1 at h
    norm_num at h
  simp only [val]
  let y := fun i => x i/A i
  have rel : 5*(y 0)⁻¹ = 6*(y 1)⁻¹ := by
    change 5*(x 0/(12*x 0/(5*x 1)))⁻¹ = 6*(x 1/2)⁻¹
    have x0 : x 0 ≠ 0 := (zero_lt_one.trans_le (hx 0).1).ne'
    field_simp [x0,x1.ne']
    ring
  obtain ⟨S,hcard,rep⟩ := fifths_resonant_alphabet y rel
  obtain ⟨j,hj⟩ : ∃ j : Label, j ∉ S := by
    by_contra! h
    rw [Finset.eq_univ_of_forall h,Finset.card_univ,thick_alphabet_above_threshold.1] at hcard
    omega
  obtain ⟨i,hi,he⟩ := rep j
  exact ⟨⟨j,i,fun h => hj (h ▸ hi),he⟩,fifths_resonant_projection_null y rel⟩

#print axioms phaseAt_step
#print axioms elapsed_clock_depth
#print axioms CoordinateBlock.reindex
#print axioms CoordinateBlock.reindex_projection
#print axioms fifths_off_orbit_overlap

end
end BanajiYu.Continue45
