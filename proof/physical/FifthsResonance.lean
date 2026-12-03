import FixedProjection
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! A whole slice of physical gradients is exceptional. Two different thick
prefixes agree whenever five times the first reciprocal equals six times the
second. The scalar image at such a gradient has zero Lebesgue measure. -/

open Set Filter MeasureTheory FractalGeometry
open scoped BigOperators ENNReal Topology Pointwise

namespace BanajiYu.Continue45

private def redundant (j : Label) : Bool := j 0 == 1 && j 2 == 0 && j 3 == 0

private def kept : Finset Label := Finset.univ.filter (fun j => redundant j = false)

private def replaceDigit (j : Label) : Label :=
  if redundant j then ![0,j 1,1,1,j 4,j 5,j 6] else j

private theorem kept_card : kept.card = 112 := by decide +kernel

private theorem replacement_kept (j : Label) : replaceDigit j ∈ kept := by
  by_cases hj : redundant j = true
  · simp only [replaceDigit,hj,ite_true]
    simp [kept,redundant]
  · have hj' : redundant j = false := Bool.eq_false_iff.mpr hj
    simp [kept,replaceDigit,hj']

private lemma transfer_digit (x : Fin 3 → ℝ) (rel : 5*(x 0)⁻¹ = 6*(x 1)⁻¹) (j : Label) :
    digit x j = digit x (replaceDigit j) := by
  by_cases h : redundant j = true
  · have hj : (j 0 = 1 ∧ j 2 = 0) ∧ j 3 = 0 := by simpa [redundant] using h
    simp [digit,Fin.sum_univ_three,block,replaceDigit,h,hj.1.1,hj.1.2,hj.2,
      Axis.word,Axis.act]
    linear_combination ((fifthsAxis.b 1-fifthsAxis.b 0)/25) * rel
  · simp [replaceDigit,h]

/-- An explicit collision occurs for an entire family of gradients, independent
of the third coordinate. A re-labeling of every infinite sequence retains
only 112 of the 128 possible digits. -/
theorem fifths_resonant_alphabet (x : Fin 3 → ℝ) (rel : 5*(x 0)⁻¹ = 6*(x 1)⁻¹) :
    ∃ S : Finset Label, S.card = 112 ∧ ∀ j : Label, ∃ i ∈ S, digit x j = digit x i :=
  ⟨kept,kept_card,fun j => ⟨replaceDigit j,replacement_kept j,transfer_digit x rel j⟩⟩

private theorem series_bound (x : Fin 3 → ℝ) :
    ∃ M : ℝ, ∀ ω : ℕ → Label,
      Summable (fun n : ℕ => (1/125:ℝ)^n * digit x (ω n)) ∧ |projectedSeries x ω| ≤ M := by
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun z => |digit x z|) Finset.univ_nonempty
  have geom := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/125)
    (by norm_num : (1/125:ℝ) < 1)).mul_right |digit x j|
  refine ⟨∑' n : ℕ, (1/125:ℝ)^n * |digit x j|, fun ω => ?_⟩
  have bound (n : ℕ) : ‖(1/125:ℝ)^n * digit x (ω n)‖ ≤ (1/125:ℝ)^n * |digit x j| := by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ (1/125)^n)]
    exact mul_le_mul_of_nonneg_left (hj _ (Finset.mem_univ _)) (by positivity)
  have s := Summable.of_norm_bounded geom bound
  refine ⟨s,?_⟩
  exact (norm_tsum_le_tsum_norm s.norm).trans (s.norm.tsum_le_tsum bound geom)

private lemma volume_child (S : Set ℝ) (d : ℝ) :
    volume ((fun y : ℝ => (1/125)*y+d) '' S) = ENNReal.ofReal (1/125:ℝ) * volume S := by
  have he : ((fun y : ℝ => (1/125)*y+d) '' S) = (fun y : ℝ => y+(-d)) ⁻¹' ((1/125:ℝ) • S) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      change (1/125)*y+d+-d ∈ (1/125:ℝ) • S
      simpa using (smul_mem_smul_set hy : (1/125:ℝ) • y ∈ (1/125:ℝ) • S)
    · rintro ⟨y,hy,he⟩
      refine ⟨y,hy,?_⟩
      change (1/125)*y = x+-d at he
      linarith
  rw [he,measure_preimage_add_right,Measure.addHaar_smul_of_nonneg _ (by norm_num)]
  simp

/-- The range of the genuine infinite thick series has zero length on this
slice. This is a statement about the linear thick projection. -/
theorem fifths_resonant_projection_null (x : Fin 3 → ℝ) (rel : 5*(x 0)⁻¹ = 6*(x 1)⁻¹) :
    volume (Set.range (projectedSeries x)) = 0 := by
  classical
  let F := Set.range (projectedSeries x)
  obtain ⟨M,bounds⟩ := series_bound x
  have fin : volume F ≠ ⊤ := by
    apply ne_top_of_le_ne_top (measure_Icc_lt_top (μ := (volume : Measure ℝ)) (a := -M) (b := M)).ne
    apply measure_mono
    rintro y ⟨ω,rfl⟩
    exact abs_le.mp (bounds ω).2
  obtain ⟨S,card,sub⟩ := fifths_resonant_alphabet x rel
  have hc : F ⊆ ⋃ j ∈ S, (fun y : ℝ => (1/125)*y+digit x j) '' F := by
    rintro y ⟨ω,rfl⟩
    obtain ⟨j,hj,he⟩ := sub (ω 0)
    refine mem_iUnion₂.mpr ⟨j,hj,projectedSeries x (fun n => ω (n+1)),⟨_,rfl⟩,?_⟩
    unfold projectedSeries
    dsimp only
    rw [(bounds ω).1.tsum_eq_zero_add,← tsum_mul_left]
    simp only [pow_zero,one_mul,pow_succ',mul_assoc,he,add_comm]
  have hle : volume F ≤ ENNReal.ofReal (112/125:ℝ) * volume F := calc
    _ ≤ _ := measure_mono hc
    _ ≤ _ := measure_biUnion_finset_le _ _
    _ = _ := by
      simp only [volume_child,Finset.sum_const,card,nsmul_eq_mul,← mul_assoc]
      congr 1
      norm_num [ENNReal.ofReal_div_of_pos,div_eq_mul_inv]
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top fin) hle
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by norm_num)] at hr
  by_contra hpos
  have hp := ENNReal.toReal_pos hpos fin
  linarith

#print axioms fifths_resonant_alphabet
#print axioms fifths_resonant_projection_null

end BanajiYu.Continue45
