import DrivenProjection

/-! A reference-direction window test for true projections of independent
coordinate laws. Prefixes and their alphabets may change at every phase. -/

open Set Filter MeasureTheory
open scoped BigOperators ENNReal Topology

namespace BanajiYu.Continue45

/-- A block of coordinate words taken to a common physical scale. -/
structure CoordinateBlock (k : ℕ) (Θ : Type*) where
  J : Θ → Fin k → Type
  finite : ∀ θ i, Fintype (J θ i)
  μ : Fin k → Measure ℝ
  prob : ∀ i, IsProbabilityMeasure (μ i)
  T : Θ → Θ
  b : ℝ
  p : (θ : Θ) → (i : Fin k) → J θ i → ℝ≥0∞
  digit : (θ : Θ) → (i : Fin k) → J θ i → ℝ
  scale : Θ → Fin k → ℝ
  aspect : Θ → Fin k → ℝ
  advance : ∀ θ i, aspect θ i * scale θ i = b * aspect (T θ) i
  split : ∀ θ i, μ i = ∑ j, p θ i j • (μ i).map (fun x => scale θ i*x+digit θ i j)

attribute [instance] CoordinateBlock.finite CoordinateBlock.prob

namespace CoordinateBlock

variable {k : ℕ} {Θ : Type*} (C : CoordinateBlock k Θ)

abbrev Word (θ : Θ) := (i : Fin k) → C.J θ i

noncomputable def shift (v : Fin k → ℝ) (θ : Θ) (j : C.Word θ) :=
  ∑ i, v i*(C.aspect θ i*C.digit θ i (j i))

noncomputable def projection (v : Fin k → ℝ) (θ : Θ) :=
  projectedAxes C.μ (fun i => v i*C.aspect θ i)

instance (v : Fin k → ℝ) (θ : Θ) : IsProbabilityMeasure (C.projection v θ) :=
  inferInstanceAs (IsProbabilityMeasure (projectedAxes _ _))

theorem projection_split (v : Fin k → ℝ) (θ : Θ) :
    C.projection v θ = ∑ j : C.Word θ, (∏ i, C.p θ i (j i)) •
      (C.projection v (C.T θ)).map (fun y => C.b*y+C.shift v θ j) := by
  simpa only [projection,shift,mul_assoc] using
    projected_axes_split (C.J θ) C.μ C.μ (C.p θ) (C.digit θ) (C.scale θ)
      (fun i => v i*C.aspect θ i) (fun i => v i*C.aspect (C.T θ) i) C.b (C.split θ)
      (fun i => by rw [mul_assoc,C.advance θ i]; ring)

noncomputable def pairs (v : Fin k → ℝ) :
    BlockFamily Θ (fun θ => C.Word θ × C.Word θ) C.b C.T
      (fun θ j => (∏ i, C.p θ i (j.1 i))*(∏ i, C.p θ i (j.2 i))) where
  law θ := differenceLaw (C.projection v θ)
  prob _ := inferInstance
  shift θ j := C.shift v θ j.1-C.shift v θ j.2
  split θ := differenceLaw_block _ _ (fun j : C.Word θ => ∏ i, C.p θ i (j i))
    (C.shift v θ) C.b (C.projection_split v θ)

private theorem abs_linear (w z : Fin k → ℝ) {D : ℝ} (hz : ∀ i, |z i| ≤ D) :
    |∑ i, w i*z i| ≤ ∑ i, |w i| * D := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hz i) (abs_nonneg _)

private theorem shift_change (v w : Fin k → ℝ) {D : ℝ}
    (hd : ∀ θ i j, |C.aspect θ i*C.digit θ i j| ≤ D) (θ : Θ) (j : C.Word θ) :
    |C.shift w θ j-C.shift v θ j| ≤ ∑ i, |w i-v i| * D := by
  unfold shift
  rw [← Finset.sum_sub_distrib]
  simp only [← sub_mul]
  exact abs_linear _ _ (fun i => hd θ i (j i))

private theorem pair_bound (w : Fin k → ℝ) {D : ℝ}
    (ht : ∀ θ i, ∀ᵐ x ∂C.μ i, |C.aspect θ i*x| ≤ D) (θ : Θ) :
    ∀ᵐ z ∂(C.pairs w).law θ, |z| ≤ 2*(∑ i, |w i| * D) := by
  let M := ∑ i, |w i| * D
  have m : Measurable (fun x : Fin k → ℝ => ∑ i, (w i*C.aspect θ i)*x i) := by fun_prop
  have hp : ∀ᵐ z ∂C.projection w θ, |z| ≤ M := by
    apply (ae_map_iff m.aemeasurable (measurableSet_le continuous_abs.measurable measurable_const)).mpr
    have hc : ∀ᵐ x ∂Measure.pi C.μ, ∀ i, |C.aspect θ i*x i| ≤ D :=
      ae_all_iff.mpr (fun i => (measurePreserving_eval C.μ i).quasiMeasurePreserving.ae (ht θ i))
    filter_upwards [hc] with x hx
    simpa only [mul_assoc,M] using abs_linear w _ hx
  change ∀ᵐ z ∂differenceLaw (C.projection w θ), |z| ≤ 2*M
  apply (ae_map_iff (by fun_prop : Measurable (fun z : ℝ × ℝ => z.1-z.2)).aemeasurable
    (measurableSet_le continuous_abs.measurable measurable_const)).mpr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hp,Measure.quasiMeasurePreserving_snd.ae hp] with z hx hy
  calc |z.1-z.2| ≤ |z.1|+|z.2| := by simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le z.1 0 z.2
       _ ≤ _ := by change |z.1| ≤ M at hx; change |z.2| ≤ M at hy; linarith

/-- A window bound at one sufficiently long reference block, uniform over
phase and center, implies (1) on an open neighborhood of the direction.
The only dimension input is the explicit one-scale hypothesis. -/
theorem neighborhood_windows (v : Fin k → ℝ) {D s : ℝ} (hD : 0 ≤ D)
    (hb : 0 < C.b) (hb1 : C.b < 1) (hs : 0 ≤ s)
    (hd : ∀ θ i j, |C.aspect θ i*C.digit θ i j| ≤ D)
    (ht : ∀ θ i, ∀ᵐ x ∂C.μ i, |C.aspect θ i*x| ≤ D)
    (ref : ∀ θ t, differenceLaw (C.projection v θ)
      (window t ((4*((∑ i, |v i| * D)+1)+2)*C.b)) ≤ ENNReal.ofReal (C.b^s)) :
    ∃ V : Set (Fin k → ℝ), IsOpen V ∧ v ∈ V ∧ ∀ w ∈ V, ∀ θ t u, 0 < u → u ≤ 1 →
      differenceLaw (C.projection w θ) (window t u) ≤ ENNReal.ofReal ((u/C.b)^s) := by
  let Δ (w : Fin k → ℝ) := ∑ i, |w i-v i| * D
  let V := {w | Δ w < min 1 (C.b/2)}
  have cv : Continuous Δ := by dsimp [Δ]; fun_prop
  refine ⟨V, isOpen_lt cv continuous_const, ?_, ?_⟩
  · change Δ v < _
    simp [Δ,hb]
  intro w hw
  have hn := lt_min_iff.mp (show Δ w < min 1 (C.b/2) from hw)
  let M := ∑ i, |v i| * D
  let H := 2*(M+1)
  have hwM : ∑ i, |w i| * D ≤ M+1 := by
    calc
      _ ≤ ∑ i, (|v i|+|w i-v i|)*D := by
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_right _ hD
        simpa only [zero_sub,sub_zero,abs_neg,add_comm] using abs_sub_le (w i) (v i) 0
      _ = M+Δ w := by simp only [M,Δ,add_mul,Finset.sum_add_distrib]
      _ ≤ _ := by linarith
  apply stable_all_windows (C.pairs v) (C.pairs w) hb hb1 hs (H := H)
  · intro θ
    filter_upwards [C.pair_bound v ht θ] with y hy
    change |y| ≤ 2*M at hy
    dsimp only [H]
    linarith
  · intro θ
    filter_upwards [C.pair_bound w ht θ] with y hy
    dsimp only [H]
    linarith
  · intro θ j
    change |(C.shift w θ j.1-C.shift w θ j.2)-(C.shift v θ j.1-C.shift v θ j.2)| ≤ _
    have h1 := C.shift_change v w hd θ j.1
    have h2 := C.shift_change v w hd θ j.2
    change _ ≤ Δ w at h1 h2
    have h3 := abs_sub_le (C.shift w θ j.1-C.shift v θ j.1) 0 (C.shift w θ j.2-C.shift v θ j.2)
    simp only [zero_sub,sub_zero,abs_neg] at h3
    rw [show (C.shift w θ j.1-C.shift w θ j.2)-(C.shift v θ j.1-C.shift v θ j.2) =
      (C.shift w θ j.1-C.shift v θ j.1)-(C.shift w θ j.2-C.shift v θ j.2) by ring]
    linarith
  · intro θ t
    convert! ref θ t using 2
    congr 1
    dsimp [H,M]
    ring

end CoordinateBlock

#print axioms CoordinateBlock.projection_split
#print axioms CoordinateBlock.neighborhood_windows

end BanajiYu.Continue45
