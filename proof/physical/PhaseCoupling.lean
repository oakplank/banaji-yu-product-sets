import PhaseBoundary

/-! Compare two nearby real lifts of the physical clock. With bounded
coordinate tails, moving a projected difference by one window radius costs
at most a factor of two, even if the windows have atoms on their boundary. -/

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace BanajiYu.Continue45

noncomputable section

theorem peak_of_coupled_maps {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g) {r : ℝ}
    (near : ∀ᵐ x ∂P, |f x-g x| ≤ r) :
    peakWindow (P.map f) r ≤ 2*peakWindow (P.map g) r := by
  refine le_trans ?_ (peak_double (P.map g) r)
  apply iSup_le
  intro t
  refine le_trans ?_ (le_iSup (fun s => P.map g (window s (2*r))) t)
  rw [Measure.map_apply hf (window_meas _ _),Measure.map_apply hg (window_meas _ _)]
  apply measure_mono_ae
  filter_upwards [near] with x hx h
  change |f x-t| ≤ r at h
  change |g x-t| ≤ 2*r
  have tri := abs_sub_le (g x) (f x) t
  rw [abs_sub_comm (g x) (f x)] at tri
  linarith

private def projectionPair {k : ℕ} (u : Fin k → ℝ) (z : (Fin k → ℝ) × (Fin k → ℝ)) :=
  ∑ i,u i*(z.1 i-z.2 i)

private lemma physical_pairs {k : ℕ} (μ : Fin k → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (u : Fin k → ℝ) :
    differenceLaw (projectedAxes μ u) =
      ((Measure.pi μ).prod (Measure.pi μ)).map (projectionPair u) := by
  let eval (x : Fin k → ℝ) := ∑ i,u i*x i
  have hm : Measurable eval := by dsimp [eval]; fun_prop
  unfold differenceLaw projectedAxes
  rw [Measure.map_prod_map _ _ hm hm,Measure.map_map (by fun_prop) (hm.prodMap hm)]
  congr 1
  funext z
  change (∑ i,u i*z.1 i)-(∑ i,u i*z.2 i) = _
  simp [projectionPair,mul_sub,Finset.sum_sub_distrib]

theorem physical_nearby_peak {k : ℕ} (μ : Fin k → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    {H : ℝ} (hull : ∀ i, ∀ᵐ x ∂μ i, |x| ≤ H) (u v : Fin k → ℝ) {r : ℝ}
    (near : (∑ i, |u i-v i| * (2*H)) ≤ r) :
    peakWindow (differenceLaw (projectedAxes μ u)) r ≤ 2*peakWindow (differenceLaw (projectedAxes μ v)) r := by
  rw [physical_pairs,physical_pairs]
  apply peak_of_coupled_maps _ (f := projectionPair u) (g := projectionPair v)
    (by unfold projectionPair; fun_prop) (by unfold projectionPair; fun_prop)
  have hpi : ∀ᵐ x ∂Measure.pi μ, ∀ i, |x i| ≤ H := ae_all_iff.mpr
    (fun i => (measurePreserving_eval μ i).quasiMeasurePreserving.ae (hull i))
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hpi,
    Measure.quasiMeasurePreserving_snd.ae hpi] with z h1 h2
  have bd (i : Fin k) : |z.1 i-z.2 i| ≤ 2*H := by
    have e := abs_sub_le (z.1 i) 0 (z.2 i)
    simp only [sub_zero,zero_sub,abs_neg] at e
    linarith [h1 i,h2 i]
  unfold projectionPair
  rw [← Finset.sum_sub_distrib]
  simp_rw [← sub_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum ?_) near)
  intro i _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (bd i) (abs_nonneg _)

/-- Compare neighboring phases at opposite sides of any collection of
integer boundaries. Each crossing prepends actual physical words. The
factor of two and the selected word mass are independent of the scale. -/
theorem physical_wrapped_peak {k : ℕ} (I : Fin k → Type) [∀ i, Fintype (I i)]
    (μ : Fin k → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] (p : (i : Fin k) → I i → ℝ≥0∞)
    (d : (i : Fin k) → I i → ℝ) (L : Fin k → ℝ)
    (stat : ∀ i, μ i = ∑ j,p i j • (μ i).map (fun y => Real.exp (-L i)*y+d i j))
    {H : ℝ} (hull : ∀ i, ∀ᵐ x ∂μ i, |x| ≤ H) (θ ψ v : Fin k → ℝ)
    (n m : Fin k → ℕ) (z : (i : Fin k) → Fin (n i) → I i)
    (w : (i : Fin k) → Fin (m i) → I i) {r : ℝ}
    (near : (∑ i, |v i*Real.exp (L i*(θ i+n i))-v i*Real.exp (L i*(ψ i+m i))| * (2*H)) ≤ r) :
    let P (t : Fin k → ℝ) := peakWindow (differenceLaw
      (projectedAxes μ (fun i => v i*Real.exp (L i*t i)))) r
    (∏ i,∏ j,p i (z i j))^2*P θ ≤ 2*P ψ := by
  exact (physical_integer_phase_peak I μ p d L stat n z θ v r).1.trans
    ((physical_nearby_peak μ hull _ _ near).trans (mul_le_mul' le_rfl
      (physical_integer_phase_peak I μ p d L stat m w ψ v r).2))

#print axioms peak_of_coupled_maps
#print axioms physical_nearby_peak
#print axioms physical_wrapped_peak

end
end BanajiYu.Continue45
