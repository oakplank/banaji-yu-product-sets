import StoppedFamily
import FrameGain
import MixtureTransfer

/-! One fixed probability on the actual product. All later approximations
are conditional tails of this same probability. -/

open Set MeasureTheory Real
open scoped ENNReal

namespace BanajiYu.Continue45
noncomputable section

theorem measurable_word (A : Axis) (w : List (Fin A.N)) : Measurable (A.word w) := by
  have e : A.word w=(fun x => A.ρ^w.length*x+A.word w 0) := funext (A.word_affine w)
  rw [e]
  fun_prop

def cropProduct {k : ℕ} (A : Fin k → Axis) (crop : (i : Fin k) → List (Fin (A i).N)) (x : Fin k → ℝ) :=
  ∏ i,(A i).word (crop i) (x i)

theorem measurable_cropProduct {k : ℕ} (A : Fin k → Axis) (crop : (i : Fin k) → List (Fin (A i).N)) :
    Measurable (cropProduct A crop) := Finset.measurable_prod _ (fun i _ => (measurable_word _ _).comp (measurable_pi_apply i))

def croppedLaw {k : ℕ} (A : Fin k → Axis) (first : (i : Fin k) → Fin 2 → Fin (A i).N) (m : ℕ)
    (crop : (i : Fin k) → List (Fin (A i).N)) :=
  (Measure.pi (fun i => sampleLaw (A i) (first i) m)).map (cropProduct A crop)

instance {k : ℕ} (A : Fin k → Axis) (first : (i : Fin k) → Fin 2 → Fin (A i).N) (m : ℕ)
    (crop : (i : Fin k) → List (Fin (A i).N)) : IsProbabilityMeasure (croppedLaw A first m crop) :=
  Measure.isProbabilityMeasure_map (measurable_cropProduct A crop).aemeasurable

theorem cropped_product_carried {k : ℕ} (A : Fin k → Axis) (first : (i : Fin k) → Fin 2 → Fin (A i).N)
    (m : ℕ) (crop : (i : Fin k) → List (Fin (A i).N)) (K : Fin k → Set ℝ) (compact : ∀ i,IsCompact (K i))
    (maps : ∀ i j,MapsTo ((A i).act j) (K i) (K i)) (mass : ∀ i,sampleLaw (A i) (first i) m (K i)=1) :
    IsCompact (arithmeticProduct K) ∧ croppedLaw A first m crop (arithmeticProduct K)=1 := by
  have hc : IsCompact (arithmeticProduct K) := (isCompact_univ_pi compact).image (by fun_prop)
  refine ⟨hc,?_⟩
  apply (mem_ae_iff_prob_eq_one hc.isClosed.measurableSet).mp
  apply (ae_map_iff (p := fun x => x ∈ arithmeticProduct K) (measurable_cropProduct A crop).aemeasurable
    hc.isClosed.measurableSet).mpr
  have supp : ∀ᵐ x ∂Measure.pi (fun i => sampleLaw (A i) (first i) m),∀ i,x i ∈ K i :=
    ae_all_iff.mpr (fun i => (measurePreserving_eval _ i).quasiMeasurePreserving.ae
      ((mem_ae_iff_prob_eq_one (compact i).isClosed.measurableSet).mpr (mass i)))
  filter_upwards [supp] with x hx
  exact ⟨fun i => (A i).word (crop i) (x i),fun i _ => (A i).word_preserves (maps i) _ (hx i),rfl⟩

theorem stopped_product_step {k : ℕ} (A : Fin k → Axis) (first : (i : Fin k) → Fin 2 → Fin (A i).N)
    (m n₀ n : ℕ) (after : n₀ ≤ n) (crop : (i : Fin k) → List (Fin (A i).N))
    (len : ∀ i,(crop i).length=(m+2)*absoluteDepth (blockLengths A (m+2)) n₀ i)
    {M u T : ℝ} (M0 : 0 ≤ M) (u0 : 0 < u)
    (bounds : ∀ i,(A i).hi ≤ M ∧ (A i).lo⁻¹ ≤ M ∧ exp (blockLengths A (m+2) i) ≤ M)
    (tail : ∀ i,∀ᵐ x ∂sampleLaw (A i) (first i) m,x ∈ Icc (A i).lo (A i).hi)
    (small : (1/(2:ℝ)^n)*M^3 ≤ 1) :
    let I := (i : Fin k) → stopWords A m n₀ n i
    let p (w : I) := (∏ i,stopWeight A m n₀ n i (w i)).toReal
    let q := absoluteAspect (blockLengths A (m+2)) n
    let y (w : I) i := stopPosition A first crop m n₀ n i (w i) (A i).lo
    let Z (w : I) := projectedAxes (fun i => sampleLaw (A i) (first i) m) (frameWeight (y w) q)
    let h := 1/(2:ℝ)^n
    let E := (∏ i,(A i).hi)*(2:ℝ)^k*(M^3)^2
    (∀ S : I → Set ℝ,(∀ w,MeasurableSet (S w)) →
      (∑ w,p w*|(Z w ∗ centeredBox u).real (S w)-(Z w ∗ centeredBox (u/2)).real (S w)|)^2 ≤ T) →
    ∀ S : Set ℝ,MeasurableSet S →
      (croppedLaw A first m crop ∗ centeredBox (h*u/2)).real S ≤
      (croppedLaw A first m crop ∗ centeredBox (h*u)).real S+(3*(E*h^2)/(2*(h*u))+sqrt T) := by
  intro I p q y Z h E gain S hs
  let μ i := sampleLaw (A i) (first i) m
  let P := Measure.pi μ
  let z i := (A i).lo
  let a (w : I) := frameOffset (y w) q z h
  let F (w : I) (x : Fin k → ℝ) := fun i => stopPosition A first crop m n₀ n i (w i) (x i)
  let f (w : I) (x : Fin k → ℝ) := ∏ i,F w x i
  let g (w : I) (x : Fin k → ℝ) := h*(∑ i,frameWeight (y w) q i*x i)+a w
  let law := croppedLaw A first m crop
  have hp : 0 < h := by dsimp [h]; positivity
  have high : 0 < ∏ i,(A i).hi := Finset.prod_pos (fun i _ => (A i).away.trans (A i).wide)
  have E0 : 0 ≤ E := by dsimp only [E]; positivity
  have inner (i) (w : stopWords A m n₀ n i) : Measurable (stoppedInput (A i) (first i) m w) := by
    unfold stoppedInput
    fun_prop
  have fm (w) : Measurable (f w) := Finset.measurable_prod _ (fun i _ =>
    (measurable_word (A i) (crop i)).comp ((inner i (w i)).comp (measurable_pi_apply i)))
  have gm (w) : Measurable (g w) := by dsimp only [g]; fun_prop
  have pdata := stop_weight_data A first m n₀ n
  have split : law=∑ w,ENNReal.ofReal (p w) • P.map (f w) := by
    have iden (w : I) : ENNReal.ofReal (p w)=∏ i,stopWeight A m n₀ n i (w i) := pdata.2.2.2 w
    simp_rw [iden]
    exact independent_prefix_push (stopWords A m n₀ n) μ μ (stopWeight A m n₀ n) _ inner
      (fun i => (sample_prefix_data (A i) (first i) m (extraDepth A m n₀ n i)).1) _ (measurable_cropProduct A crop)
  have affine (w : I) : P.map (g w)=(Z w).map (fun x => h*x+a w) := by
    change P.map (g w)=((Measure.pi μ).map (fun x => ∑ i,frameWeight (y w) q i*x i)).map _
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have close (w : I) : ∀ᵐ x ∂P, |f w x-g w x| ≤ E*h^2 := by
    have inside (i) : y w i ∈ Icc (A i).lo (A i).hi := (A i).word_maps (crop i)
      (stoppedInput_maps (A i) (first i) m (A i).maps (w i) ⟨le_rfl,(A i).wide.le⟩)
    have yp (i) := (A i).away.trans_le (inside i).1
    have asp (i) := absolute_aspect_bounds (blockLengths A (m+2)) (blockLengths_pos A (by omega)) n i
    have ae : ∀ᵐ x ∂P, ∀ i,x i ∈ Icc (A i).lo (A i).hi :=
      ae_all_iff.mpr (fun i => (measurePreserving_eval μ i).quasiMeasurePreserving.ae (tail i))
    filter_upwards [ae] with x hx
    apply frame_taylor_bound (y w) q x z (F w x) hp.le M0 small
      (fun i => cropped_stop_diff A m n₀ n after first crop len i (w i) (x i) (z i)) yp
    · intro i
      have qpos := zero_lt_one.trans_le (asp i).1
      refine ⟨(abs_of_pos qpos).trans_le ((asp i).2.trans (bounds i).2.2),?_,
        (inv_anti₀ (A i).away (inside i).1).trans (bounds i).2.1⟩
      rw [abs_of_nonneg (sub_nonneg.mpr (hx i).1)]
      linarith [(hx i).2,(A i).away,(bounds i).1]
    · rw [abs_of_pos (Finset.prod_pos (fun i _ => yp i))]
      exact Finset.prod_le_prod₀ (fun i _ => (yp i).le) (fun i _ => (inside i).2)
  apply mixture_box_transfer p (fun w => (pdata.2.2.1 w).le) pdata.2.1 law P f g fm gm Z a hp u0
    (mul_nonneg E0 (sq_nonneg h)) split affine close _ hs
  intro S ms
  exact Real.le_sqrt_of_sq_le (gain S ms)

#print axioms cropped_product_carried
#print axioms stopped_product_step
end
end BanajiYu.Continue45
