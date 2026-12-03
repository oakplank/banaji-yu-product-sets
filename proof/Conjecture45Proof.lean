import ProductLength
import AxisDimension

/-! The unconditional set theorem. The reduction to homogeneous,
separated positive cylinders is the canonical reduction for Conjecture 4.5. -/

open MeasureTheory Set Real
open scoped ENNReal

namespace BanajiYu.Continue45
noncomputable section

theorem homogeneous_set_theorem : Review45.HomogeneousSetTheorem := by
  intro n K N ρ hk dimension
  choose A count ratio mass inside maps inv using fun i => axis_for_attractor (hk i)
  have supercrit : 1 < ∑ i,log (A i).N/log (1/(A i).ρ) := by simpa only [count,ratio] using dimension
  have nonempty (i) : (K i).Nonempty := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,ne,_,_,_⟩ := hk i
    exact ne
  cases n with
  | zero => simp at supercrit; norm_num at supercrit
  | succ n =>
    cases n with
    | zero =>
      rw [Fin.sum_univ_succ (fun i : Fin 1 => log (A i).N/log (1/(A i).ρ))] at supercrit
      have h : 1 < log (A 0).N/log (1/(A 0).ρ) := by simpa using supercrit
      exact ((not_lt_of_ge (A 0).similarity_dimension_le_one) h).elim
    | succ k => exact homogeneous_product_length A K (fun i => (hk i).isCompact) nonempty mass inside maps inv supercrit

theorem conjecture45 : BanajiYu.Conjecture45 :=
  Review45.conjecture45_of_homogeneousSetTheorem homogeneous_set_theorem

example : ∀ (n : ℕ) (A : Fin n → Set ℝ),
    (∀ i,(A i).Nonempty ∧ IsCompact (A i) ∧ ∃ S : Similarities,A i=⋃ j,S.act j '' A i) →
    1 < ∑ i,dimH (A i) → 0 < volume ((fun x : Fin n → ℝ => ∏ i,x i) '' (univ.pi A)) :=
  conjecture45

#check conjecture45
#print BanajiYu.Conjecture45
#print axioms homogeneous_set_theorem
#print axioms conjecture45
end
end BanajiYu.Continue45
