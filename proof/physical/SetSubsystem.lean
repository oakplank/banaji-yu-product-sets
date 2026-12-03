import ProductMeasures
import Mathlib.Analysis.SpecificLimits.Basic

open Set Filter MeasureTheory
open scoped NNReal Topology

namespace BanajiYu

/-- Changing affine coordinates preserves the defining finite similarity system,
including the condition that its maps have no common fixed point. -/
theorem SelfSimilarSet.affine_image {A : Set ℝ} (hA : SelfSimilarSet A)
    {a : ℝ} (ha : a ≠ 0) (b : ℝ) : SelfSimilarSet ((fun x => a*x+b) '' A) := by
  obtain ⟨hne, hcomp, S, hfix⟩ := hA
  let T : Similarities := {
    count := S.count
    slope := S.slope
    offset := fun i => a*S.offset i + b - S.slope i*b
    contracting := S.contracting
    noCommonFixedPoint := by
      rintro ⟨y, hy⟩
      apply S.noCommonFixedPoint
      refine ⟨(y-b)/a, fun i => ?_⟩
      field_simp
      linarith [hy i] }
  have equiv (i : Fin S.count) (x : ℝ) :
      T.act i (a*x+b) = a*S.act i x+b := by
    dsimp [Similarities.act, T]
    ring
  refine ⟨hne.image _, hcomp.image (by fun_prop), T, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [hfix] at hx
    obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i, a*y+b, ⟨y, hy, rfl⟩, equiv i y⟩
  · rintro z hz
    obtain ⟨i, _, ⟨x, hx, rfl⟩, rfl⟩ := mem_iUnion.mp hz
    refine ⟨S.act i x, ?_, (equiv i x).symm⟩
    rw [hfix]
    exact mem_iUnion.mpr ⟨i, x, hx, rfl⟩

theorem dimH_affine_image (A : Set ℝ) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    dimH ((fun x => a*x+b) '' A) = dimH A := by
  have lip (p q : ℝ) : LipschitzWith ‖p‖₊ (fun x : ℝ => p*x+q) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simp [Real.dist_eq, ← mul_sub, abs_mul]
  apply le_antisymm ((lip a b).dimH_image_le _)
  have heq : (fun y : ℝ => a⁻¹*y+(-a⁻¹*b)) '' ((fun x : ℝ => a*x+b) '' A) = A := by
    have hinv : (fun x : ℝ => a⁻¹*(a*x+b)+(-a⁻¹*b)) = id := by
      funext x
      change a⁻¹*(a*x+b)+(-a⁻¹*b) = x
      field_simp
      ring
    rw [image_image, hinv, image_id]
  simpa only [heq] using (lip a⁻¹ (-a⁻¹*b)).dimH_image_le ((fun x : ℝ => a*x+b) '' A)

/-- Every admissible set contains, up to a sign, a strictly positive affine copy
of the same Hausdorff dimension. This also covers exact overlaps and reflections.
The last inclusion keeps its multiplicative relation to the original set. -/
theorem exists_positive_selfSimilar_copy {A : Set ℝ} (hA : SelfSimilarSet A) :
    ∃ (B : Set ℝ) (c : ℝ), SelfSimilarSet B ∧ B ⊆ Ioi 0 ∧ dimH B = dimH A ∧
       (c = 1 ∨ c = -1) ∧ (c * ·) '' B ⊆ A := by
  obtain ⟨S, hfix⟩ := hA.2.2
  obtain ⟨i, hi⟩ : ∃ i, S.offset i ≠ 0 := by
    by_contra! h
    exact S.noCommonFixedPoint ⟨0, fun i => by simp [h i]⟩
  let a := S.slope i
  have hca : |a| < 1 := (S.contracting i).2
  have ha : a ≠ 0 := abs_pos.mp (S.contracting i).1
  have hden : 1-a ≠ 0 := ne_of_gt (sub_pos.mpr ((le_abs_self _).trans_lt hca))
  let p := S.offset i / (1-a)
  have hp : p ≠ 0 := div_ne_zero hi hden
  have hpfix : a*p + S.offset i = p := by
    dsimp [p]
    field_simp
    ring
  have iter_mem (n : ℕ) (x : ℝ) (hx : x ∈ A) : p + a^n*(x-p) ∈ A := by
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      have hmem : S.act i (p+a^n*(x-p)) ∈ A := by
        rw [hfix]
        exact mem_iUnion.mpr ⟨i, _, ih, rfl⟩
      convert! hmem using 1
      change p + a^(n+1)*(x-p) = a*(p+a^n*(x-p)) + S.offset i
      rw [pow_succ]
      linarith only [hpfix]
  obtain ⟨M, hM, hbound⟩ := hA.2.1.isBounded.exists_pos_norm_le
  have hsmall : Tendsto (fun n : ℕ => |a|^n*(M+|p|)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg a) hca).mul_const (M+|p|)
  obtain ⟨n, hn⟩ := (hsmall.eventually_lt_const (abs_pos.mpr hp)).exists
  let c : ℝ := if 0 < p then 1 else -1
  have hsign : c = 1 ∨ c = -1 := by dsimp [c]; split <;> simp
  have hc : c ≠ 0 := hsign.elim (fun h => by rw [h]; norm_num) (fun h => by rw [h]; norm_num)
  have hcabs : |c| = 1 := hsign.elim (fun h => by simp [h]) (fun h => by simp [h])
  have hcp : c*p = |p| := by
    by_cases h : 0 < p
    · simp [c, h, abs_of_pos h]
    · simp [c, h, abs_of_nonpos (le_of_not_gt h)]
  let B := (fun x : ℝ => (c*a^n)*x + c*(p-a^n*p)) '' A
  have hf (x : ℝ) : (c*a^n)*x + c*(p-a^n*p) = c*(p+a^n*(x-p)) := by ring
  have hcoef := mul_ne_zero hc (pow_ne_zero n ha)
  refine ⟨B, c, hA.affine_image hcoef _, ?_, dimH_affine_image A hcoef _, hsign, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    change 0 < (c*a^n)*x + c*(p-a^n*p)
    have hxb : |x| ≤ M := hbound x hx
    have hb : |x-p| ≤ M+|p| := (abs_sub x p).trans (add_le_add hxb le_rfl)
    have herr : |c*(a^n*(x-p))| < |p| := by
      rw [abs_mul, hcabs, one_mul, abs_mul, abs_pow]
      exact (mul_le_mul_of_nonneg_left hb (pow_nonneg (abs_nonneg a) _)).trans_lt hn
    rw [hf, mul_add, hcp]
    linarith [(abs_lt.mp herr).1]
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    change c*((c*a^n)*x + c*(p-a^n*p)) ∈ A
    rw [hf, ← mul_assoc]
    have hcc : c*c = 1 := by rcases hsign with h|h <;> simp [h]
    simpa only [hcc, one_mul] using iter_mem n x hx

#print axioms SelfSimilarSet.affine_image
#print axioms dimH_affine_image
#print axioms exists_positive_selfSimilar_copy

/-- It suffices to approximate strictly positive sets by measures carried by those
sets themselves. Passing from a signed set to this case loses no dimension. -/
theorem subsystemApproximation_of_positive_sets
    (positive : ∀ B : Set ℝ, SelfSimilarSet B → B ⊆ Ioi 0 → ∀ ε > (0 : ℝ),
      ∃ μ : Measure ℝ, SelfSimilarLaw μ ∧ μ B = 1 ∧
        (dimH B).toReal - ε < lowerCorrelationDimension μ) :
    SubsystemApproximation := by
  intro A hA ε hε
  obtain ⟨B, c, hB, hBpos, hdim, hc, hsub⟩ := exists_positive_selfSimilar_copy hA
  obtain ⟨μ, hμ, hmass, hκ⟩ := positive B hB hBpos ε hε
  have : IsProbabilityMeasure μ := hμ.1
  have hfull : ∀ᵐ x ∂μ, x ∈ B := by
    rw [ae_iff]
    change μ Bᶜ = 0
    rw [measure_compl hB.2.1.isClosed.measurableSet (measure_ne_top _ _), hmass, measure_univ,
      tsub_self]
  have hsupport : μ.support ⊆ B := Measure.support_subset_of_isClosed hB.2.1.isClosed hfull
  refine ⟨μ, c, hμ, hsupport.trans hBpos, ?_, ?_, by simpa [hdim] using hκ⟩
  · rcases hc with h|h <;> simp [h]
  · exact le_antisymm (prob_le_one) (hmass ▸ measure_mono (show B ⊆ (c * ·) ⁻¹' A from
      fun x hx => hsub ⟨x, hx, rfl⟩))

#print axioms subsystemApproximation_of_positive_sets

end BanajiYu
