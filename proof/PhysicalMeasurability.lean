import PhysicalRate

/-! Measurability of the actual reachable phase representatives, projected
moments and word-gap cutoff sets, including possible phase seams. -/

open MeasureTheory Set FractalGeometry FractalGeometry.Lq

namespace BanajiYu.Continue45

theorem measurable_clock_lift {k : ℕ} (turn : UnitTorus k) (i : Fin k) :
    Measurable (fun x : clockGroup turn => (phaseLift ((x:UnitTorus k) i):ℝ)) := by
  have rep : Measurable (fun z : AddCircle (1:ℝ) => ((AddCircle.measurableEquivIco 1 0 z):ℝ)) :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable
  exact rep.comp ((measurable_pi_apply i).comp measurable_subtype_coe)

theorem measurable_projected_moment {k : ℕ} {X : Type*} [MeasurableSpace X]
    (μ : Fin k → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] (v : X → Fin k → ℝ)
    (vm : ∀ i, Measurable (fun x => v x i)) (m : ℕ) (q : ℝ) :
    Measurable (fun x => lqSum (projectedAxes μ (v x)) q m) := by
  let f (z : X × (Fin k → ℝ)) := ∑ i,v z.1 i*z.2 i
  have fm : Measurable f := Finset.measurable_sum _ fun i _ =>
    ((vm i).comp measurable_fst).mul ((measurable_pi_apply i).comp measurable_snd)
  apply Measurable.tsum
  intro j
  have sets := measurable_measure_prodMk_left (ν := Measure.pi μ)
    (fm (measurableSet_dyadicIco m j))
  have vals : Measurable (fun x => (projectedAxes μ (v x)) (dyadicIco m j)) := by
    convert sets using 1
    funext x
    exact Measure.map_apply (by fun_prop : Measurable (fun y : Fin k → ℝ => ∑ i,v x i*y i))
      (measurableSet_dyadicIco m j)
  exact vals.ennreal_toReal.pow_const q

theorem measurable_raw_word_gap {k : ℕ} {X : Type*} [MeasurableSpace X] (A : Fin k → Axis)
    (v : Fin k → ℝ) (depth : X → Fin k → ℕ) (aspect : X → Fin k → ℝ)
    (dm : ∀ i, Measurable (fun x => depth x i)) (am : ∀ i, Measurable (fun x => aspect x i))
    (r : ℝ) :
    MeasurableSet {x | ∀ u w : (i : Fin k) → List (Fin (A i).N),
      (∀ i, (u i).length=depth x i) → (∀ i, (w i).length=depth x i) → u ≠ w →
      r ≤ |∑ i,aspect x i*((A i).word (u i) 0-(A i).word (w i) 0)*v i|} := by
  simp only [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro u
  apply MeasurableSet.iInter
  intro w
  have matchDepth (u : (i : Fin k) → List (Fin (A i).N)) :
      MeasurableSet {x | ∀ i,(u i).length=depth x i} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter (fun i => measurableSet_eq_fun measurable_const (dm i))
  apply (matchDepth u).imp
  apply (matchDepth w).imp
  by_cases eq : u=w
  · simp [eq]
  · have same : {x : X | u≠w → r ≤ |∑ i,aspect x i*((A i).word (u i) 0-(A i).word (w i) 0)*v i|} =
          {x : X | r ≤ |∑ i,aspect x i*((A i).word (u i) 0-(A i).word (w i) 0)*v i|} := by
        ext x; simp [eq]
    rw [same]
    apply measurableSet_le measurable_const
    apply Measurable.abs
    exact Finset.measurable_sum _ fun i _ => ((am i).mul_const _).mul_const _

#print axioms measurable_clock_lift
#print axioms measurable_projected_moment
#print axioms measurable_raw_word_gap

end BanajiYu.Continue45
