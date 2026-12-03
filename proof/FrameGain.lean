import TangentFrame
import ProductFrequency

/-! Apply the signed Fourier estimate to the normalized physical tangent.
The coefficients and their ratio come from the same anchor. -/

open Set MeasureTheory Real
open scoped ENNReal

namespace BanajiYu.Continue45
noncomputable section

def frameFloor {k : ℕ} (A : Fin k → Axis) (M : ℝ) := (∏ i,(A i).lo)/M

theorem projection_carried {k : ℕ} (μ : Fin k → Measure ℝ) [∀ i,IsProbabilityMeasure (μ i)]
    (v : Fin k → ℝ) {D M : ℝ} (D0 : 0 ≤ D) (coef : ∀ i,|v i| ≤ D) (tail : ∀ i,∀ᵐ x ∂μ i,|x| ≤ M) :
    ∀ᵐ z ∂projectedAxes μ v, |z| ≤ (k:ℝ)*(D*M) := by
  have meas : Measurable (fun x : Fin k → ℝ => ∑ i,v i*x i) := by fun_prop
  apply (ae_map_iff (p := fun z => |z| ≤ (k:ℝ)*(D*M)) meas.aemeasurable
    (measurableSet_le (by fun_prop) measurable_const)).mpr
  have all : ∀ᵐ x ∂Measure.pi μ,∀ i,|x i| ≤ M := ae_all_iff.mpr (fun i =>
    (measurePreserving_eval μ i).quasiMeasurePreserving.ae (tail i))
  filter_upwards [all] with x hx
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin k,D*M := Finset.sum_le_sum (fun i _ => by
      rw [abs_mul]; exact mul_le_mul (coef i) (hx i) (abs_nonneg _) D0)
    _ = _ := by simp

theorem physical_affine_gain {k : ℕ} (A : Fin k → Axis) (σ η : Fin k → Measure ℝ)
    [∀ l,IsProbabilityMeasure (σ l)] [∀ l,IsProbabilityMeasure (η l)]
    (i j : Fin k) (ne : i ≠ j) (sp₁ : SparseBands (σ i)) (sp₂ : SparseBands (σ j)) {s M : ℝ}
    (s0 : 0 < s) (M0 : 0 < M) (bounds : ∀ l,(A l).hi ≤ M ∧ (A l).lo⁻¹ ≤ M)
    (tail : ∀ l,∀ᵐ x ∂(σ l ∗ η l),|x| ≤ M) :
    ∃ ε ∈ Ioo (0:ℝ) 1, ∃ γ > (0:ℝ), ∃ H > (0:ℝ), ∃ J > (0:ℝ),
    ∀ B ≥ (0:ℝ), ∀ F ≥ (0:ℝ), ∃ W ≥ (0:ℝ), ∀ X ≥ (1:ℝ),
      let R := frameFloor A M*X^(3:ℝ)
      H ≤ R/2 → ∀ {I : Type*} [Fintype I] (p : I → ℝ), (∀ u,0 < p u) → (∑ u,p u=1) →
      ∀ (y : I → Fin k → ℝ) (q : Fin k → ℝ), (∀ l,1 ≤ q l ∧ q l ≤ M) →
      (∀ u l,y u l ∈ Icc (A l).lo (A l).hi) →
      (∀ u,∀ Y > (0:ℝ), (∫ t in Metric.ball (0:ℝ) Y,‖charFun
        (projectedAxes η (fun l => (y u l)⁻¹*q l)) t‖^2) ≤ B*Y^ε) →
      (∀ t : ℝ, prefixRatioLaw (fun u => ENNReal.ofReal (p u)) (fun u => (q j/q i)*y u i/y u j)
        {v | |v-t| ≤ 2*(M^3*H+J)/R} ≤ ENNReal.ofReal (F*X^(-3*s))) →
      let Z u := projectedAxes (fun l => σ l ∗ η l) (frameWeight (y u) q)
      let a := 1/X^(4:ℝ)
      ∀ S : I → Set ℝ, (∀ u,MeasurableSet (S u)) →
        (∑ u,p u*|(Z u ∗ centeredBox a).real (S u)-(Z u ∗ centeredBox (a/2)).real (S u)|)^2 ≤ W*X^(-γ) := by
  let lo := ∏ l,(A l).lo
  let hi := ∏ l,(A l).hi
  let D := hi*(M*M)
  let K := (k:ℝ)*(D*M)
  have lo0 : 0 < lo := Finset.prod_pos (fun l _ => (A l).away)
  have hi0 : 0 < hi := Finset.prod_pos (fun l _ => (A l).away.trans (A l).wide)
  have D0 : 0 ≤ D := mul_nonneg hi0.le (mul_nonneg M0.le M0.le)
  have K0 : 0 ≤ K := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg D0 M0.le)
  have floor0 : 0 < frameFloor A M := div_pos lo0 M0
  obtain ⟨ε,he,γ,γ0,H,H0,J,J0,C,C0,gain⟩ := affine_prefix_box_gain (σ i) (σ j) sp₁ sp₂ s0 (L := M^3) D0
  refine ⟨ε,he,γ,γ0,H,H0,J,J0,?_⟩
  intro B B0 F F0
  let B' := lo⁻¹*B*hi^ε
  have Bp : 0 ≤ B' := mul_nonneg (mul_nonneg (inv_nonneg.mpr lo0.le) B0) (rpow_nonneg hi0.le _)
  let W := 2*(K+1)*(1/(2*π))*(41*B'+4*C*F*B')
  have W0 : 0 ≤ W := by dsimp only [W]; positivity
  refine ⟨W,W0,?_⟩
  intro X X1 R large I _ p pp total y q asp hull thick frost Z a S hs
  have X0 := zero_lt_one.trans_le X1
  have R0 : 0 < R := mul_pos floor0 (rpow_pos_of_pos X0 _)
  let w (u : I) := (q j/q i)*y u i/y u j
  let v (u : I) := frameWeight (y u) q
  let μ (u : I) := residualAxes σ η (v u) i j
  have yp (u l) := (A l).away.trans_le (hull u l).1
  have wb (u l) : frameFloor A M ≤ v u l ∧ v u l ≤ D :=
    frame_weight_bounds A (y u) q M0 (hull u) bounds asp l
  have wp (u l) := floor0.trans_le (wb u l).1
  have ratio (u) := frame_ratio_bounds (y u) q M0 (yp u) (fun l => ⟨(hull u l).2.trans (bounds l).1,
    (inv_anti₀ (A l).away (hull u l).1).trans (bounds l).2⟩) asp i j
  have eff (u : I) (Y : ℝ) (Y0 : 0 < Y) : bandEnergy (μ u) (Metric.ball 0 Y) ≤ ENNReal.ofReal (B'*Y^ε) := by
    have h₁ : lo ≤ ∏ l,y u l := Finset.prod_le_prod₀ (fun l _ => (A l).away.le) (fun l _ => (hull u l).1)
    have h₂ : (∏ l,y u l) ≤ hi := Finset.prod_le_prod₀ (fun l _ => (yp u l).le) (fun l _ => (hull u l).2)
    exact product_thick_energy σ η _ i j he.1.le lo0 h₁ h₂ B0 (thick u) Y Y0
  have identity (u : I) : Z u=reservedAffine (μ u) (σ i) (σ j) (v u i) (v u j) 0 :=
    projected_reserved_axes σ η _ i j ne
  have support (u : I) : ∀ᵐ z ∂Z u,|z| ≤ K :=
    projection_carried _ _ D0 (fun l => (abs_of_pos (wp u l)) ▸ (wb u l).2) tail
  have geom (u : I) (t : ℝ) (ht : t ∈ frequencyAnnulus (X^(3:ℝ)) (X^(5:ℝ))) :
      R ≤ |v u i*t| ∧ |v u i*t| ≤ D*X^(5:ℝ) ∧ |v u j*t| ≤ D*X^(5:ℝ) := by
    have upper (l) : |v u l*t| ≤ D*X^(5:ℝ) := by
      rw [abs_mul,abs_of_pos (wp u l)]
      exact mul_le_mul (wb u l).2 ht.2.le (abs_nonneg _) D0
    refine ⟨?_,upper i,upper j⟩
    rw [abs_mul,abs_of_pos (wp u i)]
    exact mul_le_mul (wb u i).1 ht.1 (rpow_nonneg X0.le _) (wp u i).le
  have est := gain X X1 p pp total μ (fun u => v u i) (fun u => v u j) (fun _ => 0) w R0 large Bp F0 K0
    (fun u => (ratio u).2.2.2) (fun u => (ratio u).2.2.1) geom frost eff
    (fun u => by dsimp only; rw [← identity u]; exact support u) S hs
  simp_rw [← identity] at est
  exact est.trans_eq (by dsimp only [W]; ring)

#print axioms projection_carried
#print axioms physical_affine_gain
end
end BanajiYu.Continue45
