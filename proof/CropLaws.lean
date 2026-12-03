import PhysicalCrop
import SamplePrefixes

/-! A prefix uses the selected original maps. Its exact slope includes
both the first localization and the extra stopped blocks. -/

open Set MeasureTheory
open scoped ENNReal

namespace BanajiYu.Continue45
noncomputable section

theorem Axis.word_preserves (A : Axis) {K : Set ℝ} (maps : ∀ i, MapsTo (A.act i) K K)
    (w : List (Fin A.N)) : MapsTo (A.word w) K K := by
  induction w with
  | nil => exact mapsTo_id _
  | cons i w ih => exact (maps i).comp ih

theorem Axis.word_affine (A : Axis) (w : List (Fin A.N)) (x : ℝ) :
    A.word w x=A.ρ^w.length*x+A.word w 0 := by
  simpa only [sub_zero,sub_eq_iff_eq_add] using A.word_sub w x 0

private theorem Axis.physical_word (A : Axis) (w : List (Fin A.N)) (x : ℝ) :
    physicalWord A.ρ A.b w x=A.word w x := by
  induction w with
  | nil => rfl
  | cons i w ih => exact congrArg (A.act i) ih

def stoppedInput (A : Axis) (first : Fin 2 → Fin A.N) (m : ℕ) {n : ℕ}
    (w : Fin n → sampleAlphabet A m) (x : ℝ) :=
  (A.ρ^(m+2))^n*x+prefixShift (A.ρ^(m+2)) (sampleDigit A first m) w

theorem stoppedInput_maps (A : Axis) (first : Fin 2 → Fin A.N) (m : ℕ)
    {K : Set ℝ} (maps : ∀ i,MapsTo (A.act i) K K) {n : ℕ} (w : Fin n → sampleAlphabet A m) :
    MapsTo (stoppedInput A first m w) K K := by
  let b := A.ρ^(m+2)
  let d := sampleDigit A first m
  have block (u : sampleAlphabet A m) : MapsTo (fun x => b*x+d u) K K := by
    intro x hx
    have h := maps (first u.1) (A.word_preserves maps (List.ofFn u.2) hx)
    change A.ρ*A.word (List.ofFn u.2) x+A.b (first u.1) ∈ K at h
    rw [A.word_affine _ x,List.length_ofFn] at h
    change A.ρ^(m+2)*x+(A.b (first u.1)+A.ρ*physicalWord A.ρ A.b (List.ofFn u.2) 0) ∈ K
    rw [A.physical_word,show m+2=(m+1)+1 by omega,pow_succ]
    convert h using 1
    ring
  induction n with
  | zero =>
    intro x hx
    simpa [stoppedInput,prefixShift] using hx
  | succ n ih =>
    intro x hx
    let v (j : Fin n) := w j.succ
    have split : prefixShift b d w=b*prefixShift b d v+d (w 0) := by
      unfold prefixShift
      rw [Fin.sum_univ_succ]
      simp [v,pow_succ',Finset.mul_sum,mul_assoc,add_comm]
    have hv := block (w 0) (ih v hx)
    change b*(b^n*x+prefixShift b d v)+d (w 0) ∈ K at hv
    change b^(n+1)*x+prefixShift b d w ∈ K
    rw [split,pow_succ]
    convert hv using 1
    ring

theorem cropped_stop_diff {k : ℕ} (A : Fin k → Axis) (m n₀ n : ℕ) (after : n₀ ≤ n)
    (first : (i : Fin k) → Fin 2 → Fin (A i).N) (crop : (i : Fin k) → List (Fin (A i).N))
    (len : ∀ i,(crop i).length=(m+2)*absoluteDepth (blockLengths A (m+2)) n₀ i) (i : Fin k)
    (w : Fin (absoluteDepth (blockLengths A (m+2)) n i-absoluteDepth (blockLengths A (m+2)) n₀ i) → sampleAlphabet (A i) m)
    (x z : ℝ) :
    (A i).word (crop i) (stoppedInput (A i) (first i) m w x)-
      (A i).word (crop i) (stoppedInput (A i) (first i) m w z)=
      (1/(2:ℝ)^n)*absoluteAspect (blockLengths A (m+2)) n i*(x-z) := by
  rw [(A i).word_sub,len,pow_mul,stoppedInput,stoppedInput,add_sub_add_right_eq_sub,← mul_sub,← mul_assoc]
  rw [relative_stop_scale A (show 0 < m+2 by omega) after]

theorem independent_prefix_push {k : ℕ} (J : Fin k → Type*) [∀ i,Fintype (J i)]
    (μ ν : Fin k → Measure ℝ) [∀ i,IsProbabilityMeasure (μ i)] [∀ i,IsProbabilityMeasure (ν i)]
    (p : (i : Fin k) → J i → ℝ≥0∞) (F : (i : Fin k) → J i → ℝ → ℝ)
    (mf : ∀ i j,Measurable (F i j)) (axis : ∀ i,μ i=∑ j,p i j • (ν i).map (F i j))
    (f : (Fin k → ℝ) → ℝ) (hm : Measurable f) :
    (Measure.pi μ).map f=∑ j : (i : Fin k) → J i,(∏ i,p i (j i)) •
      (Measure.pi ν).map (fun x => f (fun i => F i (j i) (x i))) := by
  let T (j : (i : Fin k) → J i) (x : Fin k → ℝ) := fun i => F i (j i) (x i)
  have meas (j) : Measurable (T j) := Measurable.of_eval (fun i => (mf i (j i)).comp (measurable_pi_apply i))
  have eq : Measure.pi μ=∑ j : (i : Fin k) → J i,(∏ i,p i (j i)) • (Measure.pi ν).map (T j) := by
    apply Measure.pi_eq
    intro s hs
    have vals (i : Fin k) : μ i (s i)=∑ j,p i j*ν i (F i j ⁻¹' s i) := by
      conv_lhs => rw [axis i]
      simp only [Measure.finsetSum_apply,Measure.smul_apply,smul_eq_mul,Measure.map_apply (mf _ _) (hs i)]
    simp only [Measure.finsetSum_apply,Measure.smul_apply,smul_eq_mul,vals,Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Measure.map_apply (meas j) (MeasurableSet.univ_pi hs)]
    change (∏ i,p i (j i))*Measure.pi ν (univ.pi (fun i => F i (j i) ⁻¹' s i))=_
    rw [Measure.pi_pi,Finset.prod_mul_distrib]
  rw [eq,Measure.map_finset_sum' hm.aemeasurable]
  apply Finset.sum_congr rfl
  intro j _
  rw [Measure.map_smul _ hm.aemeasurable,Measure.map_map hm (meas j)]
  rfl

#print axioms stoppedInput_maps
#print axioms cropped_stop_diff
#print axioms independent_prefix_push
end
end BanajiYu.Continue45
