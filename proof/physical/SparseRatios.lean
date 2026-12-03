import SparseFrequencies

/-! Two reserved laws can both have a large Fourier coefficient only at one
of a short list of coefficient ratios. The physical prefix ratio can be an
approximation, and its error enlarges each test interval explicitly. -/

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace BanajiYu.Continue45

private lemma ratio_centers {w p l m R H J L : ℝ} (hR : 0 < R) (hH : H ≤ R/2)
    (hw : |w| ≤ L) (hp : R ≤ |p|) (hl : |p-l| ≤ H) (hm : |w*p-m| ≤ J) :
    |w-m/l| ≤ 2*(L*H+J)/R := by
  have hL : 0 ≤ L := (abs_nonneg w).trans hw
  have hlo : R/2 ≤ |l| := by
    have := abs_sub_le p l 0
    simp only [sub_zero] at this
    linarith
  have hlpos : 0 < |l| := by linarith
  have hn : |w*l-m| ≤ L*H+J := by
    calc
      _ = |w*(l-p)+(w*p-m)| := by congr 1; ring
      _ ≤ |w*(l-p)| + |w*p-m| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul,abs_sub_comm l p]
        exact add_le_add (mul_le_mul hw hl (abs_nonneg _) hL) hm
  have hnn : 0 ≤ L*H+J := (abs_nonneg _).trans hn
  rw [show w-m/l = (w*l-m)/l by field_simp [abs_pos.mp hlpos],
    abs_div,div_le_div_iff₀ hlpos hR]
  nlinarith [mul_le_mul_of_nonneg_right hn hR.le,mul_le_mul_of_nonneg_right hlo hnn]

/-- `S` may contain any coefficient ratios for which both large peaks occur.
A single-scale interval bound on their law suffices. -/
theorem simultaneous_peak_mass {ι κ : Type*} (F : Finset ι) (G : Finset κ)
    (l : ι → ℝ) (m : κ → ℝ) (S : Set ℝ) (ν : Measure ℝ)
    {R H J L : ℝ} {M : ℝ≥0∞} (hR : 0 < R) (hH : H ≤ R/2)
    (hit : ∀ w ∈ S, |w| ≤ L ∧ ∃ p : ℝ, R ≤ |p| ∧
      (∃ i ∈ F, |p-l i| ≤ H) ∧ (∃ j ∈ G, |w*p-m j| ≤ J))
    (frost : ∀ t : ℝ, ν {w | |w-t| ≤ 2*(L*H+J)/R} ≤ M) :
    ν S ≤ (F.card : ℝ≥0∞)*G.card*M := by
  classical
  let W (ij : ι × κ) := {w : ℝ | |w-m ij.2/l ij.1| ≤ 2*(L*H+J)/R}
  have sub : S ⊆ ⋃ ij ∈ F ×ˢ G, W ij := by
    intro w hw
    obtain ⟨hL,p,hp,⟨i,hi,hl⟩,⟨j,hj,hm⟩⟩ := hit w hw
    exact Set.mem_iUnion.mpr ⟨(i,j),Set.mem_iUnion.mpr ⟨Finset.mem_product.mpr ⟨hi,hj⟩,
      ratio_centers hR hH hL hp hl hm⟩⟩
  calc
    _ ≤ _ := measure_mono sub
    _ ≤ _ := measure_biUnion_finset_le (F ×ˢ G) W
    _ ≤ ∑ _ij ∈ F ×ˢ G, M := Finset.sum_le_sum (fun ij _ => frost (m ij.2/l ij.1))
    _ = _ := by simp [nsmul_eq_mul]

/-- Interval mass for an approximate physical ratio. Only the numerator
needs an interval estimate. Both input laws are independent. -/
theorem physical_prefix_ratio_window (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {a D e u t : ℝ} {M : ℝ≥0∞} (ha : a ≠ 0)
    (f : ℝ × ℝ → ℝ) (hf : Measurable f)
    (den : ∀ᵐ y ∂ν, y ≠ 0 ∧ |y| ≤ D)
    (approx : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, |f (x,y)-a*x/y| ≤ e)
    (frost : ∀ z : ℝ, μ {x | |x-z| ≤ (D/|a|)*(u+e)} ≤ M) :
    ((μ.prod ν).map f) {w | |w-t| ≤ u} ≤ M := by
  let W := {w : ℝ | |w-t| ≤ u}
  have hW : MeasurableSet W := measurableSet_le (by fun_prop) measurable_const
  rw [Measure.map_apply hf hW,Measure.prod_apply_symm (hf hW)]
  calc
    _ ≤ ∫⁻ _y, M ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [den,approx] with y hy hxy
      apply le_trans _ (frost ((y/a)*t))
      apply measure_mono_ae
      filter_upwards [hxy] with x hx
      intro hit
      change |f (x,y)-t| ≤ u at hit
      change |x-(y/a)*t| ≤ (D/|a|)*(u+e)
      have hdif : |a*x/y-t| ≤ u+e := by
        have hh := abs_sub_le (a*x/y) (f (x,y)) t
        rw [abs_sub_comm (a*x/y) (f (x,y))] at hh
        linarith
      have ident : x-y/a*t = (y/a)*(a*x/y-t) := by field_simp [ha,hy.1]
      rw [ident,abs_mul,abs_div]
      exact mul_le_mul (div_le_div_of_nonneg_right hy.2 (abs_nonneg _)) hdif
        (abs_nonneg _) (div_nonneg ((abs_nonneg _).trans hy.2) (abs_nonneg _))
    _ = _ := by simp

open scoped Convolution

/-- The squared Fourier integral on a measurable frequency band. -/
noncomputable def bandEnergy (μ : Measure ℝ) (B : Set ℝ) : ℝ≥0∞ :=
  ∫⁻ ξ in B, ENNReal.ofReal (‖charFun μ ξ‖^2)

/-- The affine law inside a prefix. The two independent reserved digits
convolve with the thick projection, followed by an arbitrary translation. -/
noncomputable def reservedAffine (μ ν σ : Measure ℝ) (a b c : ℝ) : Measure ℝ :=
  ((μ ∗ ν.map (a * ·)) ∗ σ.map (b * ·)).map (·+c)

private lemma reserved_modulus (μ ν σ : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure σ]
    (a b c ξ : ℝ) :
    ‖charFun (reservedAffine μ ν σ a b c) ξ‖ =
      ‖charFun μ ξ‖ * (‖charFun ν (a*ξ)‖ * ‖charFun σ (b*ξ)‖) := by
  rw [reservedAffine,charFun_map_add_const,charFun_conv,charFun_conv,charFun_map_mul,charFun_map_mul]
  simp only [norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,mul_assoc]

private lemma reserved_band_le (μ ν σ : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure σ]
    (a b c : ℝ) {B : Set ℝ} (hB : MeasurableSet B) {v : ℝ}
    (h : ∀ ξ ∈ B, ‖charFun ν (a*ξ)‖ * ‖charFun σ (b*ξ)‖ ≤ v) :
    bandEnergy (reservedAffine μ ν σ a b c) B ≤ ENNReal.ofReal (v^2) * bandEnergy μ B := by
  unfold bandEnergy
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hB] with ξ hξ
  rw [reserved_modulus, ← ENNReal.ofReal_mul (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_pow,mul_comm (v^2)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (h ξ hξ) _) (sq_nonneg _)

/-- The nonlinear manuscript's estimate (3), before rescaling. A common
bound `E` on the thick projections, exceptional prefix weight at most `M`,
and one good reserved factor at each remaining frequency give the stated
averaged energy of the actual affine laws. -/
theorem reserved_prefix_band_energy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ≥0∞) (total : ∑ i, p i = 1) (bad : Finset ι) {M E : ℝ≥0∞}
    (mass : ∑ i ∈ bad, p i ≤ M) (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (ν σ : Measure ℝ) [IsProbabilityMeasure ν] [IsProbabilityMeasure σ]
    (a b c : ι → ℝ) {B : Set ℝ} (hB : MeasurableSet B) (thick : ∀ i, bandEnergy (μ i) B ≤ E)
    {τ : ℝ}
    (good : ∀ i ∉ bad, ∀ ξ ∈ B, ‖charFun ν (a i*ξ)‖ ≤ τ ∨ ‖charFun σ (b i*ξ)‖ ≤ τ) :
    ∑ i, p i * bandEnergy (reservedAffine (μ i) ν σ (a i) (b i) (c i)) B ≤
      (ENNReal.ofReal (τ^2) + M)*E := by
  let T := ENNReal.ofReal (τ^2)
  have hh (i : ι) : bandEnergy (reservedAffine (μ i) ν σ (a i) (b i) (c i)) B ≤
      (T+(if i ∈ bad then 1 else 0))*E := by
    by_cases hb : i ∈ bad
    · have h := reserved_band_le (μ i) ν σ (a i) (b i) (c i) hB (v := 1)
          fun ξ _ => mul_le_one₀ (norm_charFun_le_one _) (norm_nonneg _) (norm_charFun_le_one _)
      simp only [one_pow,ENNReal.ofReal_one,one_mul] at h
      simp only [hb,if_true]
      have h1 : (1 : ℝ≥0∞) ≤ T+1 := le_add_self
      have hE : 1*E ≤ (T+1)*E := mul_le_mul_of_nonneg_right h1 bot_le
      exact (h.trans (thick i)).trans (by simpa only [one_mul] using hE)
    · have h := reserved_band_le (μ i) ν σ (a i) (b i) (c i) hB (v := τ) (fun ξ hξ => by
          rcases good i hb ξ hξ with h|h
          · exact (mul_le_mul_of_nonneg_left (norm_charFun_le_one _) (norm_nonneg _)).trans
              (by simpa using h)
          · exact (mul_le_mul_of_nonneg_right (norm_charFun_le_one _) (norm_nonneg _)).trans
              (by simpa using h))
      simpa [hb,T] using h.trans (mul_le_mul_of_nonneg_left (thick i) bot_le)
  calc
    _ ≤ ∑ i, p i * ((T+(if i ∈ bad then 1 else 0))*E) :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hh i) bot_le)
    _ = (T + ∑ i ∈ bad, p i)*E := by
      simp only [← mul_assoc,← Finset.sum_mul,mul_add,Finset.sum_add_distrib]
      simp [total]
    _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add (le_refl T) mass) bot_le

#print axioms reserved_prefix_band_energy
#print axioms simultaneous_peak_mass
#print axioms physical_prefix_ratio_window

end BanajiYu.Continue45

