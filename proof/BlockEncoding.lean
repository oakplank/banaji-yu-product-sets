import PhysicalPressure
import PhysicalSeparation

/-! Expand a stopped thick word back into the original coordinate letters.
A common translation per block cancels in each same-length difference. -/

open MeasureTheory

namespace BanajiYu.Continue45

noncomputable section

structure BlockCode (A : Axis) (J : Type) (M : ℕ) (d : J → ℝ) where
  letters : J ↪ List (Fin A.N)
  length : ∀ j, (letters j).length=M
  offset : ℝ
  translation : ∀ j, A.word (letters j) 0=d j+offset

namespace BlockCode

variable {A : Axis} {J : Type} {M : ℕ} {d : J → ℝ} (C : BlockCode A J M d)

def expand : List J → List (Fin A.N)
  | [] => []
  | j::u => C.letters j ++ expand u

theorem expand_length (u : List J) : (C.expand u).length=M*u.length := by
  induction u with
  | nil => simp [expand]
  | cons j u ih => simp only [expand,List.length_append,C.length,ih,List.length_cons,Nat.mul_succ]; omega

theorem expand_inj_length {u w : List J} (hlen : u.length=w.length) (eq : C.expand u=C.expand w) :
    u=w := by
  induction u generalizing w with
  | nil => exact (List.length_eq_zero_iff.mp hlen.symm).symm
  | cons j u ih =>
    cases w with
    | nil => simp at hlen
    | cons l w =>
      obtain ⟨head,tail⟩ := List.append_inj eq ((C.length j).trans (C.length l).symm)
      exact congrArg₂ List.cons (C.letters.injective head) (ih (by simpa using hlen) tail)

private theorem word_append (A : Axis) (s t : List (Fin A.N)) (x : ℝ) :
    A.word (s++t) x=A.word s (A.word t x) := by
  induction s with
  | nil => rfl
  | cons j s ih => simpa only [List.cons_append,Axis.word,Function.comp_apply] using congrArg (A.act j) ih

private theorem expand_diff_lists {u w : List J} (hlen : u.length=w.length) :
    A.word (C.expand u) 0-A.word (C.expand w) 0 =
    physicalWord (A.ρ^M) d u 0-physicalWord (A.ρ^M) d w 0 := by
  induction u generalizing w with
  | nil =>
    have e := List.length_eq_zero_iff.mp hlen.symm
    subst w; simp
  | cons j u ih =>
    cases w with
    | nil => simp at hlen
    | cons l w =>
      have s (j : J) (u : List J) :
          A.word (C.expand (j::u)) 0=(A.ρ^M)*A.word (C.expand u) 0+(d j+C.offset) := by
        have h := A.word_sub (C.letters j) (A.word (C.expand u) 0) 0
        rw [C.length,C.translation,sub_zero] at h
        rw [expand,word_append]
        linarith
      rw [s,s]
      have diff := ih (by simpa using hlen)
      change _ = A.ρ^M*physicalWord (A.ρ^M) d u 0+d j-(A.ρ^M*physicalWord (A.ρ^M) d w 0+d l)
      linear_combination A.ρ^M*diff

private theorem physical_prefixShift {J : Type} (r : ℝ) (d : J → ℝ) {n : ℕ} (u : Fin n → J) :
    prefixShift r d u=physicalWord r d (List.ofFn u) 0 := by
  induction n with
  | zero => simp [prefixShift,physicalWord]
  | succ n ih =>
    rw [List.ofFn_succ]
    change (∑ i : Fin (n+1), r^(i:ℕ)*d (u i)) =
      r*physicalWord r d (List.ofFn (fun i : Fin n => u i.succ)) 0+d (u 0)
    rw [← ih,Fin.sum_univ_succ]
    simp only [prefixShift,Fin.val_zero,pow_zero,one_mul,Fin.val_succ,pow_succ',Finset.mul_sum,mul_assoc]
    ring

theorem prefix_difference {n : ℕ} (u w : Fin n → J) :
    A.word (C.expand (List.ofFn u)) 0-A.word (C.expand (List.ofFn w)) 0 =
    prefixShift (A.ρ^M) d u-prefixShift (A.ρ^M) d w := by
  rw [physical_prefixShift,physical_prefixShift]
  exact C.expand_diff_lists (by simp)

end BlockCode

theorem axis_word_physicalWord (A : Axis) (u : List (Fin A.N)) (x : ℝ) :
    A.word u x=physicalWord A.ρ A.b u x := by
  induction u with
  | nil => rfl
  | cons j u ih =>
    change A.ρ*A.word u x+A.b j=A.ρ*physicalWord A.ρ A.b u x+A.b j
    rw [ih]

/-- Remove the first digit from every block. Reinserting one fixed original
digit recovers a genuine original block up to its constant translation. -/
def reservedCode (A : Axis) (anchor : Fin A.N) (m : ℕ) :
    BlockCode A (Fin (m+1) → Fin A.N) (m+2) (fun u => A.ρ*physicalWord A.ρ A.b (List.ofFn u) 0) where
  letters := ⟨fun u => anchor::List.ofFn u,fun _ _ h => List.ofFn_injective (List.cons.inj h).2⟩
  length _ := by simp
  offset := A.b anchor
  translation u := by
    change A.ρ*A.word (List.ofFn u) 0+A.b anchor=_
    rw [axis_word_physicalWord]

#print axioms BlockCode.prefix_difference
#print axioms BlockCode.expand_inj_length
#print axioms reservedCode

end
end BanajiYu.Continue45
