import DrivenCocycle
import FractalGeometry.Entropy.Lq.Prop68

/-! All real Lq moments are stable under one cell of displacement and
under a finite independent prefix. Constants do not depend on the mesh. -/

open MeasureTheory Set FractalGeometry FractalGeometry.Lq
open scoped ENNReal

namespace BanajiYu.Continue45

theorem coupled_dyadic_moment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    (s : ℕ) {q : ℝ} (hq : 1 ≤ q) (near : ∀ᵐ x ∂P, |f x-g x| ≤ 1/(2:ℝ)^s) :
    lqSum (P.map f) q s ≤ 3^(q-1)*(3*lqSum (P.map g) q s) := by
  let ν := P.map g
  have cell (k : ℤ) : (P.map f).real (dyadicIco s k) ≤
      ν.real (dyadicIco s (k-1))+ν.real (dyadicIco s k)+ν.real (dyadicIco s (k+1)) := by
    let U := (dyadicIco s (k-1) ∪ dyadicIco s k) ∪ dyadicIco s (k+1)
    have mU : MeasurableSet U := ((measurableSet_dyadicIco _ _).union (measurableSet_dyadicIco _ _)).union
      (measurableSet_dyadicIco _ _)
    have subset : (f ⁻¹' dyadicIco s k) ≤ᵐ[P] (g ⁻¹' U) := by
      filter_upwards [near] with x h hx
      obtain ⟨h1,h2⟩ := abs_le.mp h
      change (k:ℝ)/2^s ≤ f x ∧ f x < ((k:ℝ)+1)/2^s at hx
      have lo : ((k:ℝ)-1)/2^s ≤ g x := by
        rw [sub_div]; linarith [hx.1]
      have hi : g x < ((k:ℝ)+2)/2^s := by
        have e : ((k:ℝ)+2)/2^s=((k:ℝ)+1)/2^s+1/2^s := by ring
        rw [e]; linarith [hx.2]
      by_cases b : g x < (k:ℝ)/2^s
      · left; left; simpa [dyadicIco] using And.intro lo b
      by_cases b' : g x < ((k:ℝ)+1)/2^s
      · exact Or.inl (Or.inr ⟨le_of_not_gt b,b'⟩)
      · right
        simpa [dyadicIco,add_assoc,show (1:ℝ)+1=2 by norm_num] using And.intro (le_of_not_gt b') hi
    have masses : P.map f (dyadicIco s k) ≤ ν U := by
      change _ ≤ P.map g U
      rw [Measure.map_apply hf (measurableSet_dyadicIco _ _),Measure.map_apply hg mU]
      exact measure_mono_ae subset
    exact (ENNReal.toReal_mono (measure_ne_top _ _) masses).trans
      ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))
  exact Real.tsum_le_of_sum_le (fun k => Real.rpow_nonneg measureReal_nonneg _)
    (sum_neighbor_moments ν s _ (fun _ => measureReal_nonneg) cell hq)

private theorem translated_moment (ν : Measure ℝ) [IsFiniteMeasure ν] (y : ℝ)
    {q : ℝ} (hq : 1 ≤ q) (s : ℕ) : lqSum (ν.map (y+·)) q s ≤ 4^q*lqSum ν q s := by
  have h := lqSum_atomicMeasure_conv_le (Finset.univ : Finset Unit) (w := fun _ => (1:ℝ))
    (fun _ _ => zero_le_one) (by simp) (fun _ => y) ν hq s
  simpa [atomicMeasure,Measure.dirac_conv] using h

/-- A cylinder retained in both copies supplies a quantitative lower
bound. Both directions hold at every real moment order at least one. -/
theorem prefix_dyadic_moment {ι : Type*} (S : Finset ι) (w y : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (total : ∑ i ∈ S,w i = 1) (j : ι) (hj : j ∈ S)
    (ν : Measure ℝ) [IsFiniteMeasure ν] {q : ℝ} (hq : 1 ≤ q) (s : ℕ) :
    (w j)^q*lqSum ν q s ≤ 4^q*lqSum ((atomicMeasure S w y).conv ν) q s ∧
      lqSum ((atomicMeasure S w y).conv ν) q s ≤ 4^q*lqSum ν q s := by
  classical
  refine ⟨?_,lqSum_atomicMeasure_conv_le S hw total y ν hq s⟩
  let ρ := ν.map (y j+·)
  let μ := (atomicMeasure S w y).conv ν
  have term (k : ℤ) : w j*ρ.real (dyadicIco s k) ≤ μ.real (dyadicIco s k) := by
    dsimp [ρ,μ]
    rw [map_measureReal_apply (by fun_prop) (measurableSet_dyadicIco _ _),
      measureReal_atomicMeasure_conv S hw y ν (measurableSet_dyadicIco _ _)]
    exact Finset.single_le_sum (f := fun i => w i*ν.real ((y i+·) ⁻¹' dyadicIco s k))
      (fun i hi => mul_nonneg (hw i hi) measureReal_nonneg) hj
  have lower : (w j)^q*lqSum ρ q s ≤ lqSum μ q s := by
    unfold lqSum
    rw [← tsum_mul_left]
    apply ((summable_lq ρ hq s).mul_left _).tsum_le_tsum _ (summable_lq μ hq s)
    intro k
    rw [← Real.mul_rpow (hw j hj) measureReal_nonneg]
    exact Real.rpow_le_rpow (mul_nonneg (hw j hj) measureReal_nonneg) (term k) (by linarith)
  have inv : ρ.map ((-y j)+·)=ν := by
    dsimp [ρ]
    rw [Measure.map_map (by fun_prop) (by fun_prop),
      show ((-y j)+·) ∘ (y j+·) = id by funext x; dsimp; abel,Measure.map_id]
  have back := translated_moment ρ (-y j) hq s
  rw [inv] at back
  calc
    _ ≤ (w j)^q*(4^q*lqSum ρ q s) := mul_le_mul_of_nonneg_left back (Real.rpow_nonneg (hw j hj) _)
    _ = 4^q*((w j)^q*lqSum ρ q s) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left lower (by positivity)

#print axioms coupled_dyadic_moment
#print axioms prefix_dyadic_moment

end BanajiYu.Continue45
