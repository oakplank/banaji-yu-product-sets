import SparseRatios
import BlockRealization
import BoxBands

/-! Both sparse peaks must occur at the same frequency inside the same
physical prefix. Estimate the weight of all such prefixes before integrating. -/

open MeasureTheory Set
open scoped ENNReal

namespace BanajiYu.Continue45

noncomputable section

def prefixRatioLaw {ι : Type*} [Fintype ι] (p : ι → ℝ≥0∞) (w : ι → ℝ) : Measure ℝ :=
  ∑ i,p i • Measure.dirac (w i)

theorem finite_middle_energy {ι : Type*} [Fintype ι] (p : ι → ℝ≥0∞)
    (total : ∑ i,p i=1) (μ : ι → Measure ℝ) [∀ i,IsProbabilityMeasure (μ i)]
    (ν σ : Measure ℝ) [IsProbabilityMeasure ν] [IsProbabilityMeasure σ]
    (a b c w : ι → ℝ) {B : Set ℝ} (hB : MeasurableSet B)
    (F G : Finset ℝ) {H J R L τ : ℝ} {M E : ℝ≥0∞}
    (rpos : 0 < R) (size : H ≤ R/2)
    (ratio : ∀ i, b i=w i*a i) (lim : ∀ i, |w i| ≤ L)
    (away : ∀ i,∀ t ∈ B,R ≤ |a i*t|)
    (peaks₁ : ∀ i,∀ t ∈ B, τ < ‖charFun ν (a i*t)‖ → ∃ l ∈ F,|a i*t-l| ≤ H)
    (peaks₂ : ∀ i,∀ t ∈ B, τ < ‖charFun σ (b i*t)‖ → ∃ l ∈ G,|b i*t-l| ≤ J)
    (frost : ∀ z : ℝ, prefixRatioLaw p w {u | |u-z| ≤ 2*(L*H+J)/R} ≤ M)
    (thick : ∀ i,bandEnergy (μ i) B ≤ E) :
    ∑ i, p i*bandEnergy (reservedAffine (μ i) ν σ (a i) (b i) (c i)) B ≤
      (ENNReal.ofReal (τ^2)+(F.card:ℝ≥0∞)*G.card*M)*E := by
  classical
  let bad := Finset.univ.filter (fun i => ∃ t ∈ B,τ < ‖charFun ν (a i*t)‖ ∧ τ < ‖charFun σ (b i*t)‖)
  let S : Set ℝ := ↑(bad.image w)
  have mem (i) : i ∈ bad ↔ ∃ t ∈ B,τ < ‖charFun ν (a i*t)‖ ∧ τ < ‖charFun σ (b i*t)‖ := by simp [bad]
  have cover : (prefixRatioLaw p w) S ≤ (F.card:ℝ≥0∞)*G.card*M := by
    apply simultaneous_peak_mass F G id id S (prefixRatioLaw p w) rpos size _ frost
    rintro v hv
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨t,ht,p₁,p₂⟩ := (mem i).mp hi
    refine ⟨lim i,a i*t,away i t ht,peaks₁ i t ht p₁,?_⟩
    simpa only [ratio i,mul_assoc,id_eq] using peaks₂ i t ht p₂
  have weight : ∑ i ∈ bad,p i ≤ (prefixRatioLaw p w) S := by
    dsimp only [prefixRatioLaw]
    rw [Measure.finsetSum_apply]
    calc
      _ = ∑ i ∈ bad,(p i • Measure.dirac (w i)) S := by
        apply Finset.sum_congr rfl
        intro i hi
        have hit : w i ∈ S := Finset.mem_image_of_mem w hi
        simp only [Measure.smul_apply,Measure.dirac_apply_of_mem hit,smul_eq_mul,mul_one]
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ bad)
  apply reserved_prefix_band_energy p total bad (weight.trans cover) μ ν σ a b c hB thick
  intro i hi t ht
  by_contra! fail
  exact hi ((mem i).mpr ⟨t,ht,fail.1,fail.2⟩)

/-- Choose two covers at the same outer frequency scale. The coefficient
and ratio bounds may differ from one another. -/
theorem sparse_middle_energy
    (ν σ : Measure ℝ) [IsProbabilityMeasure ν] [IsProbabilityMeasure σ]
    (sp₁ : SparseBands ν) (sp₂ : SparseBands σ) {δ D L : ℝ}
    (δ0 : 0 < δ) (D0 : 0 ≤ D) :
    ∃ H > (0:ℝ), ∃ J > (0:ℝ), ∃ γ > (0:ℝ), ∃ C > (0:ℝ),
    ∀ T ≥ (1:ℝ), ∀ {ι : Type*} [Fintype ι], ∀ (p : ι → ℝ≥0∞), (∑ i,p i=1) →
    ∀ (μ : ι → Measure ℝ) [∀ i,IsProbabilityMeasure (μ i)],
    ∀ (a b c w : ι → ℝ) {B : Set ℝ}, MeasurableSet B → ∀ {R : ℝ} {M E : ℝ≥0∞},
    0 < R → H ≤ R/2 → (∀ i,b i=w i*a i) → (∀ i, |w i| ≤ L) →
    (∀ i, ∀ t ∈ B,R ≤ |a i*t| ∧ |a i*t| ≤ D*T ∧ |b i*t| ≤ D*T) →
    (∀ z : ℝ, prefixRatioLaw p w {u | |u-z| ≤ 2*(L*H+J)/R} ≤ M) →
    (∀ i,bandEnergy (μ i) B ≤ E) →
    ∑ i,p i*bandEnergy (reservedAffine (μ i) ν σ (a i) (b i) (c i)) B ≤
      (ENNReal.ofReal ((T^(-γ))^2)+ENNReal.ofReal (C*T^(2*δ))*M)*E := by
  obtain ⟨H,H0,one⟩ := sp₁
  obtain ⟨J,J0,two⟩ := sp₂
  obtain ⟨u,u0,C₁,C₁0,peaks₁⟩ := one δ δ0 D D0
  obtain ⟨v,v0,C₂,C₂0,peaks₂⟩ := two δ δ0 D D0
  refine ⟨H,H0,J,J0,min u v,lt_min u0 v0,C₁*C₂,mul_pos C₁0 C₂0,?_⟩
  intro T T1 ι _ p total μ _ a b c w B hB R M E R0 hs ratio lim band frost thick
  have T0 : 0 < T := zero_lt_one.trans_le T1
  obtain ⟨F,Fcard,one⟩ := peaks₁ T T1
  obtain ⟨G,Gcard,two⟩ := peaks₂ T T1
  have τ₁ := Real.rpow_le_rpow_of_exponent_le T1 (neg_le_neg (min_le_left u v))
  have τ₂ := Real.rpow_le_rpow_of_exponent_le T1 (neg_le_neg (min_le_right u v))
  have en := finite_middle_energy p total μ ν σ a b c w hB F G R0 hs ratio lim
    (fun i t ht => (band i t ht).1)
    (fun i t ht h => one _ (band i t ht).2.1 (τ₁.trans_lt h))
    (fun i t ht h => two _ (band i t ht).2.2 (τ₂.trans_lt h)) frost thick
  refine en.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ bot_le)) bot_le)
  have cards : (F.card:ℝ)*G.card ≤ C₁*C₂*T^(2*δ) := by
    refine (mul_le_mul Fcard Gcard (Nat.cast_nonneg _) (mul_nonneg C₁0.le (Real.rpow_nonneg T0.le _))).trans_eq ?_
    rw [two_mul,Real.rpow_add T0]; ring
  simpa only [ENNReal.ofReal_mul (Nat.cast_nonneg F.card),ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal cards

#print axioms finite_middle_energy
#print axioms sparse_middle_energy

end
end BanajiYu.Continue45
