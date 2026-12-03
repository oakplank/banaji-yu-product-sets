import HomogeneousReduction

/-!
Review of the set conjecture (Banaji–Yu 4.5): one concrete three-factor instance.

`fifths` is the set of numbers `1 + ∑ e_j 5^(-j)` with digits `e_j ∈ {0, 1}`. Three
copies have similarity dimensions summing to `3 log 2 / log 5 > 1`, and two copies
fall below one. The arithmetic sum of three copies is Lebesgue null. Both facts are
proved here. Positive length of the arithmetic product of the same three copies is an
instance of `HomogeneousSetTheorem`, which is not proved.
-/

open Set MeasureTheory FractalGeometry
open scoped ENNReal

namespace BanajiYu.Review45

open BanajiYu

/-- The maps `y ↦ y/5` and `y ↦ y/5 + 4/5` of the unit interval. -/
noncomputable def fifthsSystem : System (Fin 2) where
  ratio := fun _ => 1/5
  shift := fun i => if (i:ℕ) = 0 then 0 else 4/5
  ratio_pos := fun _ => by norm_num
  ratio_lt_one := fun _ => by norm_num
  mapsTo := by
    intro i y hy
    have h1 := hy.1
    have h2 := hy.2
    by_cases hi : (i:ℕ) = 0
    · simp only [hi, if_true, mem_Icc]
      constructor <;> linarith
    · simp only [hi, if_false, mem_Icc]
      constructor <;> linarith

theorem fifthsSystem_map (i : Fin 2) (y : ℝ) :
    fifthsSystem.map i y = 1/5*y + (if (i:ℕ) = 0 then 0 else 4/5) := rfl

/-- The numbers `1 + ∑ e_j 5^(-j)` with digits zero and one, inside the interval
from 1 to 5/4. -/
noncomputable def fifths : Set ℝ :=
  (fun x : ℝ => (1/4)*x + 1) '' Hutchinson.attractorSet fifthsSystem

theorem fifths_isHomogeneousSeparatedAttractor :
    IsHomogeneousSeparatedAttractor fifths 2 (1/5) := by
  have hgap : ∀ i j : Fin 2, i ≠ j → ∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1,
      (3/5:ℝ) ≤ |fifthsSystem.map i u - fifthsSystem.map j v| := by
    intro i j hij u hu v hv
    rw [fifthsSystem_map, fifthsSystem_map]
    by_cases hi : (i:ℕ) = 0 <;> by_cases hj : (j:ℕ) = 0
    · exact absurd (Fin.ext (hi.trans hj.symm)) hij
    · simp only [hi, hj, if_true, if_false]
      rw [abs_sub_comm]
      exact (le_abs_self _).trans' (by linarith [hu.1, hu.2, hv.1, hv.2])
    · simp only [hi, hj, if_true, if_false]
      exact (le_abs_self _).trans' (by linarith [hu.1, hu.2, hv.1, hv.2])
    · exact absurd (Fin.ext (by omega)) hij
  exact isHomogeneousSeparatedAttractor_image fifthsSystem le_rfl (fun _ => rfl)
    (by norm_num) hgap (by norm_num) (by norm_num)

private theorem log_five : Real.log (1/(1/5:ℝ)) = Real.log 5 := by norm_num

/-- Three copies exceed the threshold: `8 > 5`. -/
theorem three_fifths_exceed_one :
    1 < ∑ _i : Fin 3, Real.log ((2:ℕ):ℝ) / Real.log (1/(1/5:ℝ)) := by
  have hpos : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8:ℝ) = 2^(3:ℕ) by norm_num, Real.log_pow]
    push_cast
    ring
  have hlt : Real.log 5 < Real.log 8 := Real.log_lt_log (by norm_num) (by norm_num)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, log_five,
    Nat.cast_ofNat]
  rw [← mul_div_assoc, lt_div_iff₀ hpos]
  linarith

/-- Every pair is below the threshold: `4 < 5`. -/
theorem each_pair_of_fifths_below_one :
    ∑ _i : Fin 2, Real.log ((2:ℕ):ℝ) / Real.log (1/(1/5:ℝ)) < 1 := by
  have hpos : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2^(2:ℕ) by norm_num, Real.log_pow]
    push_cast
    ring
  have hlt : Real.log 4 < Real.log 5 := Real.log_lt_log (by norm_num) (by norm_num)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, log_five,
    Nat.cast_ofNat]
  rw [← mul_div_assoc, div_lt_iff₀ hpos]
  linarith

/-- The unproved homogeneous statement applies to this triple. -/
theorem fifths_triple_product_of_homogeneousSetTheorem (h : HomogeneousSetTheorem) :
    0 < volume (arithmeticProduct (fun _ : Fin 3 => fifths)) :=
  h 3 (fun _ => fifths) (fun _ => 2) (fun _ => 1/5)
    (fun _ => fifths_isHomogeneousSeparatedAttractor) three_fifths_exceed_one

theorem fifths_subset_Icc : fifths ⊆ Icc 1 (5/4) := by
  rintro _ ⟨y, hy, rfl⟩
  have h := Hutchinson.attractorSet_subset_Icc fifthsSystem hy
  constructor
  · change (1:ℝ) ≤ 1/4*y + 1
    linarith [h.1]
  · change 1/4*y + 1 ≤ (5/4:ℝ)
    linarith [h.2]

/-- Each point is one fifth of another point of the set, plus 4/5 or 1. -/
theorem fifths_decompose {x : ℝ} (hx : x ∈ fifths) :
    ∃ x' ∈ fifths, ∃ e : ℕ, e ≤ 1 ∧ x = x'/5 + (4 + (e:ℝ))/5 := by
  obtain ⟨y, hy, rfl⟩ := hx
  have hy' : y ∈ ⋃ i, fifthsSystem.map i '' Hutchinson.attractorSet fifthsSystem :=
    (Hutchinson.attractorSet_eq_iUnion fifthsSystem).le hy
  obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.mp hy'
  by_cases hi : (i:ℕ) = 0
  · refine ⟨(1/4)*w + 1, ⟨w, hw, rfl⟩, 0, by omega, ?_⟩
    change 1/4*(fifthsSystem.map i w) + 1 = _
    rw [fifthsSystem_map]
    simp only [hi, if_true]
    push_cast
    ring
  · refine ⟨(1/4)*w + 1, ⟨w, hw, rfl⟩, 1, le_rfl, ?_⟩
    change 1/4*(fifthsSystem.map i w) + 1 = _
    rw [fifthsSystem_map]
    simp only [hi, if_false]
    push_cast
    ring

/-- The arithmetic sum of three copies is covered by four copies of itself at ratio
one fifth, so its length is at most four fifths of itself. It is Lebesgue null. -/
theorem fifths_triple_sum_null :
    volume {s : ℝ | ∃ x ∈ fifths, ∃ y ∈ fifths, ∃ z ∈ fifths, s = x + y + z} = 0 := by
  obtain ⟨S, hS⟩ : ∃ S : Set ℝ,
      S = {s : ℝ | ∃ x ∈ fifths, ∃ y ∈ fifths, ∃ z ∈ fifths, s = x + y + z} := ⟨_, rfl⟩
  rw [← hS]
  have hmem (s : ℝ) : s ∈ S ↔ ∃ x ∈ fifths, ∃ y ∈ fifths, ∃ z ∈ fifths, s = x + y + z := by
    rw [hS]; rfl
  have hbound : S ⊆ Icc 3 (15/4) := by
    intro s hs
    obtain ⟨x, hx, y, hy, z, hz, rfl⟩ := (hmem s).mp hs
    have hx' := fifths_subset_Icc hx
    have hy' := fifths_subset_Icc hy
    have hz' := fifths_subset_Icc hz
    constructor <;> linarith [hx'.1, hx'.2, hy'.1, hy'.2, hz'.1, hz'.2]
  have hfin : volume S ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      (measure_mono hbound)
  have hcover : S ⊆ ⋃ d ∈ Finset.range 4, (fun t : ℝ => 5*t + (-(12 + (d:ℝ)))) ⁻¹' S := by
    intro s hs
    obtain ⟨x, hx, y, hy, z, hz, rfl⟩ := (hmem s).mp hs
    obtain ⟨x', hx', e₁, he₁, rfl⟩ := fifths_decompose hx
    obtain ⟨y', hy', e₂, he₂, rfl⟩ := fifths_decompose hy
    obtain ⟨z', hz', e₃, he₃, rfl⟩ := fifths_decompose hz
    refine mem_iUnion₂.mpr ⟨e₁+e₂+e₃, Finset.mem_range.mpr (by omega), ?_⟩
    rw [Set.mem_preimage, hmem]
    refine ⟨x', hx', y', hy', z', hz', ?_⟩
    push_cast
    ring
  have hpiece (d : ℕ) : volume ((fun t : ℝ => 5*t + (-(12 + (d:ℝ)))) ⁻¹' S)
      = ENNReal.ofReal (1/5) * volume S := by
    have hsplit : (fun t : ℝ => 5*t + (-(12 + (d:ℝ)))) ⁻¹' S
        = (fun t : ℝ => 5*t) ⁻¹' ((fun u : ℝ => u + (-(12 + (d:ℝ)))) ⁻¹' S) := rfl
    rw [hsplit, Real.volume_preimage_mul_left (by norm_num : (5:ℝ) ≠ 0),
      measure_preimage_add_right, abs_of_pos (by norm_num : (0:ℝ) < 5⁻¹), one_div]
  have hle : volume S ≤ ∑ _d ∈ Finset.range 4, ENNReal.ofReal (1/5) * volume S := by
    calc volume S
        ≤ volume (⋃ d ∈ Finset.range 4, (fun t : ℝ => 5*t + (-(12 + (d:ℝ)))) ⁻¹' S) :=
          measure_mono hcover
      _ ≤ ∑ d ∈ Finset.range 4, volume ((fun t : ℝ => 5*t + (-(12 + (d:ℝ)))) ⁻¹' S) :=
          measure_biUnion_finset_le _ _
      _ = ∑ _d ∈ Finset.range 4, ENNReal.ofReal (1/5) * volume S :=
          Finset.sum_congr rfl fun d _ => hpiece d
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle
  by_contra hne
  have hpos : 0 < (volume S).toReal := ENNReal.toReal_pos hne hfin
  have h2 := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top 4)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)) hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (by norm_num)] at h2
  push_cast at h2
  linarith

#print axioms fifths_isHomogeneousSeparatedAttractor
#print axioms three_fifths_exceed_one
#print axioms each_pair_of_fifths_below_one
#print axioms fifths_triple_product_of_homogeneousSetTheorem
#print axioms fifths_triple_sum_null

end BanajiYu.Review45
