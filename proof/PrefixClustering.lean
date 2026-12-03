import FractalGeometry.Entropy.Lq.Flattening

/-! A bounded tail only mixes finitely many neighboring unit cells of the
rescaled prefix. Fine separation lets us count every raw word, including
unequal weights, without assuming any fixed system. -/

open MeasureTheory Set FractalGeometry FractalGeometry.Lq
open scoped ENNReal

namespace BanajiYu.Continue45

noncomputable section

def prefixGroup {ι : Type*} (S : Finset ι) (y : ι → ℝ) (k : ℤ) : Finset ι :=
  S.filter (fun i => ⌊y i⌋=k)

/-- Group translations by their integer part. The price of recombining the
true conditional convolutions is independent of the number of occupied cells. -/
theorem prefix_cluster_moment {ι : Type*} (S : Finset ι) (w y : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hull : ν (Icc (-1:ℝ) 1)ᶜ=0) {q : ℝ} (hq : 1 ≤ q) (m : ℕ) :
    lqSum ((atomicMeasure S w y).conv ν) q m ≤
      (5:ℝ)^(q-1)*∑ k ∈ S.image (fun i => ⌊y i⌋),lqSum ((atomicMeasure (prefixGroup S y k) w y).conv ν) q m := by
  classical
  let K := S.image (fun i => ⌊y i⌋)
  let piece (k : ℤ) := (atomicMeasure (prefixGroup S y k) w y).conv ν
  have hw' (k : ℤ) : ∀ i ∈ prefixGroup S y k, 0 ≤ w i := fun i hi => hw i (Finset.mem_filter.mp hi).1
  have split (j : ℤ) : ((atomicMeasure S w y).conv ν).real (dyadicIco m j) =
      ∑ k ∈ K,(piece k).real (dyadicIco m j) := by
    rw [measureReal_atomicMeasure_conv S hw y ν (measurableSet_dyadicIco _ _),
      ← Finset.sum_fiberwise_of_maps_to (g := fun i => ⌊y i⌋)
        (fun i hi => Finset.mem_image_of_mem (fun i => ⌊y i⌋) hi)]
    exact Finset.sum_congr rfl (fun k _ => (measureReal_atomicMeasure_conv _ (hw' k) y ν
      (measurableSet_dyadicIco _ _)).symm)
  have loc (k : ℤ) : piece k (Icc ((k:ℝ)-1) (k+2))ᶜ=0 := by
    apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    rw [show (piece k).real _ = _ from
      measureReal_atomicMeasure_conv _ (hw' k) y ν (measurableSet_Icc.compl)]
    apply Finset.sum_eq_zero
    intro i hi
    obtain ⟨_,hk⟩ := Finset.mem_filter.mp hi
    change ⌊y i⌋=k at hk
    have lo := Int.floor_le (y i)
    have high := Int.lt_floor_add_one (y i)
    rw [hk] at lo high
    have zero : ν ((fun z => y i+z) ⁻¹' (Icc ((k:ℝ)-1) (k+2))ᶜ)=0 := by
      apply measure_mono_null _ hull
      intro z hz hz1
      exact hz ⟨by linarith [hz1.1],by linarith [hz1.2]⟩
    rw [measureReal_def,zero,ENNReal.toReal_zero,mul_zero]
  have bound (j : ℤ) : ((K.filter (fun k => (piece k).real (dyadicIco m j) ≠ 0)).card:ℝ) ≤ 5 := by
    let a := (j:ℝ)/(2:ℝ)^m
    let b := ⌊a⌋
    have subset : K.filter (fun k => (piece k).real (dyadicIco m j) ≠ 0) ⊆ Finset.Icc (b-2) (b+2) := by
      intro k hk
      obtain ⟨_,positive⟩ := Finset.mem_filter.mp hk
      have hit : ∃ z ∈ Icc ((k:ℝ)-1) (k+2), z ∈ dyadicIco m j := by
        by_contra none
        apply positive
        apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mpr
        exact measure_mono_null (fun z hz h => none ⟨z,h,hz⟩) (loc k)
      obtain ⟨z,hkz,hz⟩ := hit
      have zlow : a ≤ z := hz.1
      have zhigh : z < a+1/(2:ℝ)^m := by simpa only [a,← add_div] using hz.2
      have width : 1/(2:ℝ)^m ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
      have bl : (b:ℝ) ≤ a := Int.floor_le _
      have bh : a < (b:ℝ)+1 := Int.lt_floor_add_one _
      have kl : (b:ℝ)-2 ≤ k := by linarith [hkz.2]
      have ku : (k:ℝ) < b+3 := by linarith [hkz.1]
      have ku' : k < b+3 := by exact_mod_cast ku
      exact Finset.mem_Icc.mpr ⟨by exact_mod_cast kl,by omega⟩
    have count : (Finset.Icc (b-2) (b+2)).card = 5 := by simp only [Int.card_Icc]; omega
    exact_mod_cast (Finset.card_le_card subset).trans_eq count
  change _ ≤ (5:ℝ)^(q-1)*∑ k ∈ K,lqSum (piece k) q m
  unfold lqSum
  rw [← Summable.tsum_finsetSum fun k _ => summable_lq (piece k) hq m,← tsum_mul_left]
  apply (summable_lq _ hq m).tsum_le_tsum _ ((summable_sum fun k _ => summable_lq (piece k) hq m).mul_left _)
  intro j
  rw [split,← Finset.sum_filter_ne_zero]
  let f (k : ℤ) := (piece k).real (dyadicIco m j)
  let U := K.filter (fun k => f k ≠ 0)
  have hol := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg U (f := f) hq (fun _ _ => measureReal_nonneg)
  refine hol.trans (mul_le_mul (Real.rpow_le_rpow (Nat.cast_nonneg _) (bound j) (by linarith)) ?_
    (Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg measureReal_nonneg _)) (by positivity))
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
    Real.rpow_nonneg measureReal_nonneg _

/-- At a sufficiently fine mesh there is one cell per separated translation.
The exact moment is the raw word weight sum. -/
theorem separated_prefix_moment {ι : Type*} (S : Finset ι) (w y : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (m : ℕ)
    (sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1/(2:ℝ)^m ≤ |y i-y j|) {q : ℝ} (hq : 0 < q) :
    lqSum (atomicMeasure S w y) q m = ∑ i ∈ S,(w i)^q := by
  classical
  let g (i : ι) := ⌊y i*2^m⌋
  have inj (i : ι) (hi : i ∈ S) (j : ι) (hj : j ∈ S) (he : g i=g j) : i=j := by
    by_contra ne
    have dlo := (div_le_iff₀ (pow_pos (by norm_num : (0:ℝ)<2) m)).mp (sep i hi j hj ne)
    have lo (i : ι) : (g i:ℝ) ≤ y i*2^m := Int.floor_le _
    have up (i : ι) : y i*2^m < (g i:ℝ)+1 := Int.lt_floor_add_one _
    have gap : |(y i-y j)*2^m| < 1 := by
      rw [sub_mul,abs_lt]; constructor <;> linarith [lo i,up i,lo j,up j,congrArg (fun v : ℤ => (v:ℝ)) he]
    rw [abs_mul,abs_of_pos (pow_pos (by norm_num : (0:ℝ)<2) m)] at gap
    linarith
  rw [show lqSum (atomicMeasure S w y) q m = _ from lqSum_sum_dirac S w hw y hq m,
    ← Finset.sum_fiberwise_of_maps_to (s := S) (t := S.image g) (g := g)
      (fun i hi => Finset.mem_image_of_mem _ hi) (fun i => (w i)^q)]
  apply Finset.sum_congr rfl
  intro k _
  apply rpow_sum_eq_sum_rpow_of_card_le_one _ _ hq.ne'
  rw [Finset.card_le_one]
  intro i hi j hj
  exact inj i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1
    ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)

#print axioms prefix_cluster_moment
#print axioms separated_prefix_moment

end
end BanajiYu.Continue45
