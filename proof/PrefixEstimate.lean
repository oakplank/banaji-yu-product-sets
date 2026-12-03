import PrefixClustering
import MomentComparison

/-! A one-scale estimate connecting real-line flattening at the terminal
phase to the fine energies of exponentially separated raw prefix words. -/

open MeasureTheory Set FractalGeometry FractalGeometry.Lq
open scoped ENNReal

namespace BanajiYu.Continue45

/-- Dropping a terminal displacement of magnitude at most one cell
changes the coarse moment by a factor at most 3^q. -/
theorem prefix_coarse_moment (η ν : Measure ℝ) [IsFiniteMeasure η] [IsProbabilityMeasure ν]
    (hull : ν (Icc (-1:ℝ) 1)ᶜ=0) {q : ℝ} (hq : 1 ≤ q) :
    lqSum η q 0 ≤ 3^(q-1)*(3*lqSum (η.conv ν) q 0) := by
  have near : ∀ᵐ z ∂η.prod ν, |z.1-(z.1+z.2)| ≤ 1/(2:ℝ)^0 := by
    have h : ∀ᵐ x ∂ν, x ∈ Icc (-1:ℝ) 1 := hull
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae h] with z hz
    simpa only [sub_add_cancel_left,abs_neg,pow_zero,div_one,abs_le,Set.mem_Icc] using hz
  have step := coupled_dyadic_moment (η.prod ν) (f := Prod.fst) (g := fun z => z.1+z.2)
    measurable_fst (by fun_prop) 0 hq near
  simpa only [Measure.map_fst_prod,measure_univ,one_smul,Measure.conv] using step

/-- The threshold separates two kinds of coarse prefix cells. Diffuse
conditional laws admit the terminal flattening estimate. The other cells
are bounded by their exact raw prefix moment at fine resolution. -/
theorem flattened_separated_prefix {ι : Type*} (S : Finset ι) (w y : ι → ℝ)
    (weight : ∀ i ∈ S, 0 < w i) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hull : ν (Icc (-1:ℝ) 1)ᶜ=0) {q : ℝ} (hq : 1 ≤ q) (m : ℕ)
    (sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1/(2:ℝ)^m ≤ |y i-y j|)
    {θ B : ℝ} (hθ : 0 < θ) (hB : 0 ≤ B)
    (flat : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ],
      (∃ Y : Finset ℝ, ρ (↑Y)ᶜ=0) → (∃ a : ℝ, ρ (Icc a (a+1))ᶜ=0) →
      lqSum ρ q m ≤ θ → lqSum (ρ.conv ν) q m ≤ B) :
    let η := atomicMeasure S w y
    lqSum (η.conv ν) q m ≤ (5:ℝ)^(q-1)*
      (B*(3^(q-1)*(3*lqSum (η.conv ν) q 0)) +
       (4^q*lqSum ν q m/θ)*∑ i ∈ S,(w i)^q) := by
  classical
  intro η
  let K := S.image (fun i => ⌊y i⌋)
  let G := prefixGroup S y
  let W (k : ℤ) := ∑ i ∈ G k,w i
  let A := (4:ℝ)^q*lqSum ν q m
  have a0 : 0 ≤ A := mul_nonneg (by positivity) (lqSum_nonneg _ _ _)
  have h0 (i : ι) (hi : i ∈ S) := (weight i hi).le
  have piece (k : ℤ) (hk : k ∈ K) :
      lqSum ((atomicMeasure (G k) w y).conv ν) q m ≤
        B*(W k)^q+(A/θ)*∑ i ∈ G k,(w i)^q := by
    obtain ⟨j,hj,hjk⟩ := Finset.mem_image.mp hk
    have inside (i : ι) (hi : i ∈ G k) : i ∈ S := (Finset.mem_filter.mp hi).1
    have wpos : 0 < W k := Finset.sum_pos (fun i hi => weight i (inside i hi))
      ⟨j,Finset.mem_filter.mpr ⟨hj,hjk⟩⟩
    let v (i : ι) := w i/W k
    have vn : ∀ i ∈ G k, 0 ≤ v i := fun i hi => div_nonneg (h0 i (inside i hi)) wpos.le
    have total : ∑ i ∈ G k,v i=1 := by dsimp [v]; rw [← Finset.sum_div]; exact div_self wpos.ne'
    let ρ := atomicMeasure (G k) v y
    let _ : IsProbabilityMeasure ρ := ⟨by
      rw [← ofReal_measureReal]; change ENNReal.ofReal ((atomicMeasure _ _ _).real univ)=1
      rw [atomicMeasure_univ _ vn,total,ENNReal.ofReal_one]⟩
    have scaled : (fun i => W k*v i)=w := funext fun i => by dsimp [v]; field_simp
    have decomp : lqSum ((atomicMeasure (G k) w y).conv ν) q m=(W k)^q*lqSum (ρ.conv ν) q m := by
      simpa only [scaled] using lqSum_atomicMeasure_smul_conv (G k) vn y ν wpos.le q m
    have raw : (W k)^q*lqSum ρ q m=∑ i ∈ G k,(w i)^q := by
      rw [← separated_prefix_moment (G k) w y (fun i hi => h0 i (inside i hi)) m
        (fun i hi j hj ne => sep i (inside i hi) j (inside j hj) ne) (by linarith : 0 < q)]
      simpa only [scaled] using (lqSum_atomicMeasure_smul (G k) vn y wpos.le q m).symm
    have wq : 0 ≤ (W k)^q := Real.rpow_nonneg wpos.le _
    have raw0 : 0 ≤ ∑ i ∈ G k,(w i)^q := Finset.sum_nonneg fun i hi => Real.rpow_nonneg (h0 i (inside i hi)) _
    rw [decomp]
    by_cases small : lqSum ρ q m ≤ θ
    · have gain := flat ρ ⟨(G k).image y,atomicMeasure_compl_eq_zero _ _ _ (Finset.measurableSet _)
          (fun i hi => Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hi))⟩
        ⟨k,atomicMeasure_compl_eq_zero _ _ _ measurableSet_Icc (fun i hi => by
          have eq : ⌊y i⌋=k := (Finset.mem_filter.mp hi).2
          exact ⟨eq ▸ Int.floor_le _,(eq ▸ Int.lt_floor_add_one _).le⟩)⟩ small
      calc
        _ ≤ (W k)^q*B := mul_le_mul_of_nonneg_left gain wq
        _ ≤ _ := by linarith [mul_nonneg (div_nonneg a0 hθ.le) raw0]
    · have trivial := lqSum_atomicMeasure_conv_le (G k) vn total y ν hq m
      have high : (W k)^q*θ ≤ ∑ i ∈ G k,(w i)^q :=
        (mul_le_mul_of_nonneg_left (le_of_not_ge small) wq).trans_eq raw
      have term : (W k)^q*A ≤ (A/θ)*∑ i ∈ G k,(w i)^q := by
        have h := mul_le_mul_of_nonneg_left high (div_nonneg a0 hθ.le)
        calc _ = (A/θ)*((W k)^q*θ) := by field_simp
             _ ≤ _ := h
      calc _ ≤ (W k)^q*A := mul_le_mul_of_nonneg_left trivial wq
           _ ≤ _ := term.trans (le_add_of_nonneg_left (mul_nonneg hB wq))
  have rawsum : ∑ k ∈ K,∑ i ∈ G k,(w i)^q = ∑ i ∈ S,(w i)^q :=
    Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem (fun i => ⌊y i⌋) hi) _
  have coarse : ∑ k ∈ K,(W k)^q=lqSum η q 0 := by
    simpa [K,W,G,prefixGroup,η,atomicMeasure] using
      (lqSum_sum_dirac S w h0 y (by linarith : 0 < q) 0).symm
  refine (prefix_cluster_moment S w y h0 ν hull hq m).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  calc _ ≤ ∑ k ∈ K,(B*(W k)^q+(A/θ)*∑ i ∈ G k,(w i)^q) := Finset.sum_le_sum piece
       _ = B*lqSum η q 0 + (A/θ)*∑ i ∈ S,(w i)^q := by
         rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,coarse,rawsum]
       _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (prefix_coarse_moment η ν hull hq) hB) le_rfl

#print axioms prefix_coarse_moment
#print axioms flattened_separated_prefix

end BanajiYu.Continue45
