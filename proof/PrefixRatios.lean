import MiddleBand
import Mathlib.Probability.Independence.Basic

/-! A stopped prefix need not be a function of its endpoint. Use its
finite law and the true conditional continuation supported near its center. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace BanajiYu.Continue45

noncomputable section

private theorem dirac_miss {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {x : α} {s : Set α} (hx : x ∉ s) : Measure.dirac x s=0 := by
  simp only [Measure.dirac_apply,indicator_of_notMem hx]

theorem prefixRatioLaw_probability {ι : Type*} [Fintype ι] (p : ι → ℝ≥0∞) (c : ι → ℝ)
    (total : ∑ i,p i=1) : IsProbabilityMeasure (prefixRatioLaw p c) := by
  constructor
  simpa only [prefixRatioLaw,Measure.finsetSum_apply,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one] using total

theorem prefix_center_window {ι : Type*} [Fintype ι] (p : ι → ℝ≥0∞) (c : ι → ℝ)
    (μ : Measure ℝ) (tail : ι → Measure ℝ) [∀ i,IsProbabilityMeasure (tail i)]
    (split : μ=∑ i,p i • tail i) {e u : ℝ} (pos : 0 < u+e)
    (close : ∀ i,∀ᵐ x ∂tail i, |x-c i| ≤ e) (z : ℝ) :
    prefixRatioLaw p c {v | |v-z| ≤ u} ≤ μ (Metric.ball z (2*(u+e))) := by
  rw [split,prefixRatioLaw,Measure.finsetSum_apply,Measure.finsetSum_apply]
  apply Finset.sum_le_sum
  intro i _
  simp only [Measure.smul_apply,smul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ bot_le
  by_cases hit : |c i-z| ≤ u
  · rw [Measure.dirac_apply_of_mem (s := {v | |v-z| ≤ u}) hit]
    apply le_of_eq
    symm
    apply (mem_ae_iff_prob_eq_one Metric.isOpen_ball.measurableSet).mp
    filter_upwards [close i] with x hx
    apply Metric.mem_ball.mpr
    rw [Real.dist_eq]
    have h := abs_sub_le x (c i) z
    linarith
  · rw [dirac_miss (s := {v | |v-z| ≤ u}) hit]
    exact bot_le

private theorem dirac_rectangle {k : ℕ} (v : Fin k → ℝ) (s : Fin k → Set ℝ) :
    Measure.dirac v (univ.pi s)=∏ i,Measure.dirac (v i) (s i) := by
  classical
  by_cases inside : ∀ i,v i ∈ s i
  · have hit : v ∈ univ.pi s := fun i _ => inside i
    simp only [Measure.dirac_apply_of_mem hit,Measure.dirac_apply_of_mem (inside _),Finset.prod_const_one]
  · obtain ⟨i,hi⟩ := not_forall.mp inside
    have miss : v ∉ univ.pi s := fun h => hi (h i (mem_univ i))
    rw [dirac_miss miss,Finset.prod_eq_zero (Finset.mem_univ i) (dirac_miss hi)]

theorem joint_centers_map {k : ℕ} (J : Fin k → Type*) [∀ i,Fintype (J i)]
    (p : (i : Fin k) → J i → ℝ≥0∞) (tot : ∀ i,∑ j,p i j=1) (c : (i : Fin k) → J i → ℝ)
    (f : (Fin k → ℝ) → ℝ) (hf : Measurable f) :
    (Measure.pi (fun i => prefixRatioLaw (p i) (c i))).map f =
      prefixRatioLaw (fun j : (i : Fin k) → J i => ∏ i,p i (j i)) (fun j => f (fun i => c i (j i))) := by
  let η i := prefixRatioLaw (p i) (c i)
  let (i : Fin k) : IsProbabilityMeasure (η i) := prefixRatioLaw_probability (p i) (c i) (tot i)
  have piEq : Measure.pi η = ∑ j : (i : Fin k) → J i,
      (∏ i,p i (j i)) • Measure.dirac (fun i => c i (j i)) := by
    apply Measure.pi_eq
    intro s _
    simp only [η,prefixRatioLaw,Measure.finsetSum_apply,Measure.smul_apply,smul_eq_mul,Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [dirac_rectangle,Finset.prod_mul_distrib]
  change (Measure.pi η).map f=_
  rw [piEq,Measure.map_finset_sum' hf.aemeasurable]
  apply Finset.sum_congr rfl
  intro j _
  rw [Measure.map_smul _ hf.aemeasurable,Measure.map_dirac' hf]

theorem distinct_prefix_ratio {k : ℕ} (J : Fin k → Type*) [∀ i,Fintype (J i)]
    (p : (i : Fin k) → J i → ℝ≥0∞) (tot : ∀ i,∑ j,p i j=1) (c : (i : Fin k) → J i → ℝ)
    (i j : Fin k) (ne : i ≠ j) {a D u : ℝ} (a0 : a ≠ 0)
    (den : ∀ᵐ y ∂prefixRatioLaw (p j) (c j),y ≠ 0 ∧ |y| ≤ D)
    {M : ℝ≥0∞} (win : ∀ z : ℝ,prefixRatioLaw (p i) (c i) {x | |x-z| ≤ D/|a| * u} ≤ M)
    (z : ℝ) :
    prefixRatioLaw (fun w : (l : Fin k) → J l => ∏ l,p l (w l))
      (fun w => a*c i (w i)/c j (w j)) {v | |v-z| ≤ u} ≤ M := by
  let η l := prefixRatioLaw (p l) (c l)
  let (l : Fin k) : IsProbabilityMeasure (η l) := prefixRatioLaw_probability (p l) (c l) (tot l)
  let f (xy : ℝ × ℝ) := a*xy.1/xy.2
  have fm : Measurable f := by dsimp [f]; fun_prop
  let pair (x : Fin k → ℝ) := (x i,x j)
  have pm : Measurable pair := (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have ind := iIndepFun_pi (μ := η) (X := fun _ => id) (fun _ => aemeasurable_id)
  have joint : (Measure.pi η).map pair=(η i).prod (η j) := by
    have h := (ind.indepFun ne).map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable
    simpa only [id_eq,(measurePreserving_eval η i).map_eq,(measurePreserving_eval η j).map_eq,pair] using h
  have eq := joint_centers_map J p tot c (f ∘ pair) (fm.comp pm)
  change (Measure.pi η).map (f ∘ pair)=prefixRatioLaw (fun w : (l : Fin k) → J l => ∏ l,p l (w l))
    (fun w => a*c i (w i)/c j (w j)) at eq
  rw [← eq,← Measure.map_map fm pm,joint]
  apply physical_prefix_ratio_window (η i) (η j) a0 f fm den (e := 0)
  · exact ae_of_all _ (fun _ => ae_of_all _ (fun _ => by simp [f]))
  · simpa only [add_zero] using win

#print axioms prefix_center_window
#print axioms joint_centers_map
#print axioms distinct_prefix_ratio

end
end BanajiYu.Continue45
