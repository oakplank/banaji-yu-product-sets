import CenteredTransfer

/-! Combine the affine estimates after rescaling each test set. The true
output is the same probability at both smoothing radii. -/

open Set MeasureTheory Real
open scoped ENNReal

namespace BanajiYu.Continue45
noncomputable section

theorem convolved_mixture_real {J : Type*} [Fintype J] (p : J → ℝ) (pp : ∀ i,0 ≤ p i)
    (μ : Measure ℝ) (ν : J → Measure ℝ) [∀ i,IsProbabilityMeasure (ν i)]
    (split : μ=∑ i,ENNReal.ofReal (p i) • ν i) (κ : Measure ℝ) [IsFiniteMeasure κ] (S : Set ℝ) :
    (μ ∗ κ).real S=∑ i,p i*(ν i ∗ κ).real S := by
  have h : μ=Measure.sum (fun i => ENNReal.ofReal (p i) • ν i) := split.trans (Measure.sum_fintype _).symm
  have sums : μ ∗ κ=∑ i,ENNReal.ofReal (p i) • (ν i ∗ κ) := by
    change (μ.prod κ).map (fun z => z.1+z.2)=_
    rw [h,Measure.prod_sum_left,Measure.sum_fintype,Measure.map_finset_sum' measurable_add.aemeasurable]
    apply Finset.sum_congr rfl
    intro i _
    rw [Measure.prod_smul_left,Measure.map_smul _ measurable_add.aemeasurable]
    rfl
  rw [sums,measureReal_def,Measure.finsetSum_apply,ENNReal.toReal_sum (fun i _ => ?_)]
  · apply Finset.sum_congr rfl
    intro i _
    simp only [Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (pp i),measureReal_def]
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

theorem mixture_box_transfer {J Ω : Type*} [Fintype J] [MeasurableSpace Ω]
    (p : J → ℝ) (pp : ∀ i,0 ≤ p i) (total : ∑ i,p i=1)
    (μ : Measure ℝ) (P : Measure Ω) [IsProbabilityMeasure P]
    (f g : J → Ω → ℝ) (mf : ∀ i,Measurable (f i)) (mg : ∀ i,Measurable (g i))
    (Z : J → Measure ℝ) [∀ i,IsProbabilityMeasure (Z i)] (a : J → ℝ)
    {h u E W : ℝ} (hp : 0 < h) (up : 0 < u) (E0 : 0 ≤ E)
    (split : μ=∑ i,ENNReal.ofReal (p i) • P.map (f i))
    (tangent : ∀ i,P.map (g i)=(Z i).map (fun x => h*x+a i))
    (close : ∀ i,∀ᵐ x ∂P,|f i x-g i x| ≤ E)
    (gain : ∀ T : J → Set ℝ,(∀ i,MeasurableSet (T i)) →
      ∑ i,p i*|((Z i) ∗ centeredBox u).real (T i)-((Z i) ∗ centeredBox (u/2)).real (T i)| ≤ W)
    {S : Set ℝ} (hs : MeasurableSet S) :
    (μ ∗ centeredBox ((h*u)/2)).real S ≤
      (μ ∗ centeredBox (h*u)).real S+(3*E/(2*(h*u))+W) := by
  have r0 := mul_pos hp up
  let (i : J) : IsProbabilityMeasure (P.map (f i)) := Measure.isProbabilityMeasure_map (mf i).aemeasurable
  have sum (r : ℝ) (hr : 0 < r) : (μ ∗ centeredBox r).real S=∑ i,p i*(P.map (f i) ∗ centeredBox r).real S := by
    let := centeredBox_probability hr
    exact convolved_mixture_real p pp μ _ split _ S
  let T (i : J) := (fun x => h*x+a i) ⁻¹' S
  have mt (i : J) : Measurable (fun x : ℝ => h*x+a i) := by fun_prop
  have eval (i : J) (r : ℝ) (hr : 0 < r) :
      (P.map (g i) ∗ centeredBox (h*r)).real S=((Z i) ∗ centeredBox r).real (T i) := by
    rw [tangent,affine_box_rescale _ hp hr,measureReal_def,Measure.map_apply (mt i) hs]
    rfl
  have one (i : J) : (P.map (f i) ∗ centeredBox (h*u/2)).real S ≤
      (P.map (f i) ∗ centeredBox (h*u)).real S+
      |(Z i ∗ centeredBox u).real (T i)-(Z i ∗ centeredBox (u/2)).real (T i)|+3*E/(2*(h*u)) := by
    have large := coupled_box_mass P (f i) (g i) (mf i) (mg i) r0 E0 (close i) hs
    have small := coupled_box_mass P (f i) (g i) (mf i) (mg i) (half_pos r0) E0 (close i) hs
    rw [eval i u up] at large
    rw [show h*u/2=h*(u/2) by ring,eval i (u/2) (half_pos up)] at small
    have add : E/(2*(h*u))+E/(2*(h*(u/2)))=3*E/(2*(h*u)) := by field_simp; ring
    rw [show h*u/2=h*(u/2) by ring]
    linarith only [(abs_le.mp large).1,(abs_le.mp small).2,neg_abs_le ((Z i ∗ centeredBox u).real (T i)-
      (Z i ∗ centeredBox (u/2)).real (T i)),add]
  rw [sum _ (half_pos r0),sum _ r0]
  have combine := Finset.sum_le_sum (s := Finset.univ) (fun i _ => mul_le_mul_of_nonneg_left (one i) (pp i))
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,total,one_mul] at combine
  linarith only [combine,gain T (fun i => mt i hs)]

#print axioms convolved_mixture_real
#print axioms mixture_box_transfer
end
end BanajiYu.Continue45
