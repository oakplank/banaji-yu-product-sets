import AlignedCrop

/-! Pick the block size before the Fourier exponent. Localize the
original attractors after that exponent has been selected. -/

open MeasureTheory Set Filter Real
open scoped ENNReal Topology

namespace BanajiYu.Continue45
noncomputable section

theorem regular_physical_point {k : ℕ} (A : Fin k → Axis) (K : Fin k → Set ℝ)
    (closed : ∀ i,IsClosed (K i)) (mass : ∀ i,(A i).μ (K i)=1)
    (P : (Fin k → ℝ) → Prop) (good : ∀ᵐ v ∂Measure.pi (fun i => (A i).gradient),P v) :
    ∃ x : Fin k → ℝ,(∀ i,x i ∈ K i) ∧ P (fun i => (x i)⁻¹) := by
  let μ i := (A i).μ
  let f := fun x : Fin k → ℝ => fun i => (x i)⁻¹
  have fm : Measurable f := by dsimp [f]; fun_prop
  have eq : (Measure.pi μ).map f=Measure.pi (fun i => (A i).gradient) :=
    Measure.pi_map_pi (fun i => (measurable_inv : Measurable (fun x : ℝ => x⁻¹)).aemeasurable)
  rw [← eq] at good
  have supported : ∀ᵐ x ∂Measure.pi μ, ∀ i,x i ∈ K i := ae_all_iff.mpr
    (fun i => (measurePreserving_eval μ i).quasiMeasurePreserving.ae
      ((mem_ae_iff_prob_eq_one (closed i).measurableSet).mpr (mass i)))
  exact (supported.and (ae_of_ae_map fm.aemeasurable good)).exists

theorem good_sample_block {k : ℕ} (A : Fin (k+1) → Axis) (K : Fin (k+1) → Set ℝ)
    (closed : ∀ i,IsClosed (K i)) (mass : ∀ i,(A i).μ (K i)=1)
    (inside : ∀ i,K i ⊆ Icc (A i).lo (A i).hi) (inv : ∀ i,K i=⋃ j,(A i).act j '' K i)
    (supercrit : 1 < ∑ i,log (A i).N/log (1/(A i).ρ)) :
    ∃ m : ℕ,(∀ i,(A i).ρ^(m+2) < 1/2) ∧ ∀ ε ∈ Ioo (0:ℝ) 1,
      let L := blockLengths A (m+2)
      ∃ n₀ : ℕ, ∃ w : (i : Fin (k+1)) → List (Fin (A i).N),
        (∀ i,(w i).length=(m+2)*absoluteDepth L n₀ i) ∧ ∃ B > (0:ℝ),
        ∀ y : Fin (k+1) → ℝ, (∀ i,y i ∈ (A i).word (w i) '' Icc (A i).lo (A i).hi) →
        ∀ n : ℕ,∀ U > (0:ℝ), (∫ t in Metric.ball (0:ℝ) U,‖charFun
          (projectedAxes (fun i => suffixLaw (A i) m) (fun i => (y i)⁻¹*absoluteAspect L n i)) t‖^2) ≤ B*U^ε := by
  have small : ∀ᶠ m : ℕ in atTop, ∀ i,(A i).ρ^(m+2) < 1/2 := by
    apply eventually_all.mpr
    intro i
    have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (A i).pos.le (A i).small).comp (tendsto_add_atTop_nat 2)
    exact lim.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))
  obtain ⟨m,half,reg⟩ := (small.and (reserved_gradient_fourier A supercrit)).exists
  obtain ⟨x,xK,hx⟩ := regular_physical_point A K closed mass _ reg
  refine ⟨m,half,?_⟩
  intro ε he L
  obtain ⟨V,Vopen,xV,B,B0,thick⟩ := hx ε he
  obtain ⟨n₀,w,len,_,crop⟩ := aligned_gradient_crop A K inside inv (M := m+2) (by omega) x xK Vopen xV
  exact ⟨n₀,w,len,B,B0,fun y hy n U U0 => thick _ (crop y hy) (absolutePhase L n) U U0⟩

#print axioms regular_physical_point
#print axioms good_sample_block
end
end BanajiYu.Continue45
