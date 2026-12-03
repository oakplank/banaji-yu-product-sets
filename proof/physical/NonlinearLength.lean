import TangentOccupancy

/-! A set endpoint for nonlinear approximations on a single cylinder. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace BanajiYu.Continue45

private theorem mass_steps (ν : ℕ → Measure ℝ) (e : ℕ → ℝ≥0∞)
    (step : ∀ n s, MeasurableSet s → ν (n+1) s ≤ ν n s + e n)
    (m j : ℕ) (s : Set ℝ) (hs : MeasurableSet s) :
    ν (m+j) s ≤ ν m s + ∑ i ∈ Finset.range j, e (m+i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    simpa only [Nat.add_succ,Finset.sum_range_succ,← add_assoc] using
      (step (m+j) s hs).trans (add_le_add ih (le_refl (e (m+j))))

/-- Positive mass close to the true compact image is enough. The test only
compares successive smoothing scales on measurable sets and allows mass loss. -/
theorem volume_pos_of_smoothing_steps {F : Set ℝ} (hF : IsCompact F)
    (ν : ℕ → Measure ℝ) [∀ n, IsFiniteMeasure (ν n)] (ac : ∀ n, ν n ≪ volume)
    (e : ℕ → ℝ≥0∞) (hsum : ∑' n, e n ≠ ∞)
    (step : ∀ n s, MeasurableSet s → ν (n+1) s ≤ ν n s + e n)
    (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0)) {c : ℝ≥0∞} (hc : 0 < c)
    (hit : ∃ᶠ n in atTop, c ≤ ν n (Metric.cthickening (r n) F)) :
    0 < volume F := by
  by_contra! h
  have hzero := nonpos_iff_eq_zero.mp h
  let tail (m : ℕ) := ∑' i, e (i+m)
  obtain ⟨m,hm⟩ : ∃ m, tail m < c :=
    ((ENNReal.tendsto_sum_nat_add e hsum).eventually (gt_mem_nhds hc)).exists
  have major : ∀ᶠ n in atTop, ν n (Metric.cthickening (r n) F) ≤
      ν m (Metric.cthickening (r n) F) + tail m := by
    filter_upwards [eventually_ge_atTop m] with n hn
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
    refine (mass_steps ν e step m j _ Metric.isClosed_cthickening.measurableSet).trans
      (add_le_add le_rfl ?_)
    calc _ = ∑ i ∈ Finset.range j, e (i+m) := by simp only [Nat.add_comm m]
         _ ≤ tail m := ENNReal.sum_le_tsum (Finset.range j)
  have ht := (tendsto_measure_cthickening_of_isCompact (μ := ν m) hF).comp hr
  have lower : c ≤ ν m F + tail m := ge_of_tendsto_of_frequently (ht.add_const (tail m))
    ((hit.and_eventually major).mono (fun n hn => hn.1.trans hn.2))
  rw [ac m hzero,zero_add] at lower
  exact (not_lt_of_ge lower) hm

/-- The approximating densities may take complex or negative values. An L1
bound on each difference controls the change on every measurable output set. -/
theorem volume_pos_of_summable_kernel_differences {F : Set ℝ} (hF : IsCompact F)
    (f : ℕ → ℝ → ℂ) (hf : ∀ n, Integrable (f n))
    (hsum : (∑' n, ∫⁻ x, ‖f (n+1) x-f n x‖ₑ) ≠ ∞)
    (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0)) {c : ℝ≥0∞} (hc : 0 < c)
    (hit : ∃ᶠ n in atTop, c ≤ ∫⁻ x in Metric.cthickening (r n) F, ‖f n x‖ₑ) :
    0 < volume F := by
  let ν (n : ℕ) := volume.withDensity (fun x => ‖f n x‖ₑ)
  let (n : ℕ) : IsFiniteMeasure (ν n) := isFiniteMeasure_withDensity (hf n).hasFiniteIntegral.ne
  apply volume_pos_of_smoothing_steps hF ν (fun _ => withDensity_absolutelyContinuous _ _)
    _ hsum _ r hr hc
  · simpa only [ν,withDensity_apply _ Metric.isClosed_cthickening.measurableSet] using hit
  intro n s hs
  simp only [ν,withDensity_apply _ hs]
  calc
    (∫⁻ x in s, ‖f (n+1) x‖ₑ) ≤ ∫⁻ x in s, ‖f n x‖ₑ + ‖f (n+1) x-f n x‖ₑ := by
      apply lintegral_mono
      intro x
      simpa only [add_sub_cancel] using enorm_add_le (f n x) (f (n+1) x-f n x)
    _ = (∫⁻ x in s, ‖f n x‖ₑ) + ∫⁻ x in s, ‖f (n+1) x-f n x‖ₑ :=
      lintegral_enorm_add_left (hf n).aestronglyMeasurable.restrict _
    _ ≤ _ := add_le_add le_rfl (lintegral_mono' Measure.restrict_le_self (le_refl _))

private theorem interval_piece (B : Set ℝ) {x y r : ℝ} (h : x ≤ y) :
    volume (B ∩ Ioc x (x+r)) ≤ volume (B ∩ Ioc y (y+r)) + ENNReal.ofReal (y-x) := by
  calc
    _ ≤ volume ((B ∩ Ioc y (y+r)) ∪ Ioc x y) := by
      apply measure_mono
      rintro t ⟨hB,hl,hr⟩
      by_cases ht : t ≤ y
      · exact Or.inr ⟨hl,ht⟩
      · exact Or.inl ⟨hB,lt_of_not_ge ht,hr.trans (add_le_add h (le_refl r))⟩
    _ ≤ _ := by simpa only [Real.volume_Ioc] using
                  measure_union_le (μ := volume) (B ∩ Ioc y (y+r)) (Ioc x y)

/-- Moving a uniform output kernel by e changes its mass on any test set by
at most |e| divided by its width. The bound holds at arbitrary displacements. -/
theorem box_kernel_shift (B : Set ℝ) (x y : ℝ) {r : ℝ} (hr : 0 < r) :
    volume (B ∩ Ioc x (x+r)) / ENNReal.ofReal r ≤
      volume (B ∩ Ioc y (y+r)) / ENNReal.ofReal r + ENNReal.ofReal (|x-y|/r) := by
  have raw : volume (B ∩ Ioc x (x+r)) ≤ volume (B ∩ Ioc y (y+r)) + ENNReal.ofReal |x-y| := by
    rcases le_total x y with h|h
    · simpa only [abs_of_nonpos (sub_nonpos.mpr h),neg_sub] using interval_piece B (r := r) h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      calc
        _ ≤ volume ((B ∩ Ioc y (y+r)) ∪ Ioc (y+r) (x+r)) := by
          apply measure_mono
          rintro t ⟨hB,hl,hr'⟩
          by_cases ht : t ≤ y+r
          · exact Or.inl ⟨hB,h.trans_lt hl,ht⟩
          · exact Or.inr ⟨lt_of_not_ge ht,hr'⟩
        _ ≤ _ := by simpa only [Real.volume_Ioc,add_sub_add_right_eq_sub] using
                     measure_union_le (μ := volume) (B ∩ Ioc y (y+r)) (Ioc (y+r) (x+r))
  rw [ENNReal.ofReal_div_of_pos hr]
  simpa only [div_eq_mul_inv,add_mul] using
    mul_le_mul' raw (le_refl (ENNReal.ofReal r)⁻¹)

/-- For the true product and its affine expansion at the physical prefix,
averaging over the same inputs costs at most the Taylor error in units of the
output kernel width. The anchor can vary with the input. -/
theorem product_box_perturbation {k : ℕ} (μ : Measure (Fin k → ℝ)) [IsProbabilityMeasure μ]
    (a : (Fin k → ℝ) → Fin k → ℝ) (B : Set ℝ) {r h H : ℝ} (hr : 0 < r)
    (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (input : ∀ᵐ x ∂μ, (∀ i, a x i ≠ 0) ∧ |∏ i, a x i| ≤ H ∧
      ∀ i, |(x i-a x i)/a x i| ≤ h) :
    (∫⁻ x, volume (B ∩ Ioc (∏ i, x i) ((∏ i, x i)+r)) / ENNReal.ofReal r ∂μ) ≤
    (∫⁻ x, volume (B ∩ Ioc (productTangent (a x) x) (productTangent (a x) x+r)) /
      ENNReal.ofReal r ∂μ) + ENNReal.ofReal ((H*(((2:ℝ)^k-1-k)*h^2))/r) := by
  let q := ((2:ℝ)^k-1-k)*h^2
  have hq : 0 ≤ q := by
    have bound := product_tangent_error (fun _ : Fin k => (1:ℝ)) (fun _ => 1)
      (fun _ => one_ne_zero) hh hh1 (fun _ => by simpa using hh)
    simpa [productTangent,q] using bound
  calc
    _ ≤ ∫⁻ x, volume (B ∩ Ioc (productTangent (a x) x) (productTangent (a x) x+r)) /
        ENNReal.ofReal r + ENNReal.ofReal (H*q/r) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [input] with x hx
      refine (box_kernel_shift B _ _ hr).trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))
      exact div_le_div_of_nonneg_right
        ((product_tangent_error (a x) x hx.1 hh hh1 hx.2.2).trans
          (mul_le_mul_of_nonneg_right hx.2.1 hq)) hr.le
    _ = _ := by rw [lintegral_add_right _ measurable_const]; simp [q]

/-- A positive smoothing kernel transfers its mass near zero to the same
neighborhood of the compact output. Its remaining mass is unrestricted. -/
theorem convolution_mass_near (μ κ : Measure ℝ) [IsProbabilityMeasure μ] [IsFiniteMeasure κ]
    {F : Set ℝ} (carried : μ F = 1) (r : ℝ) :
    κ (Icc (-r) r) ≤ (μ ∗ κ) (Metric.cthickening r F) := by
  rw [Measure.conv,Measure.map_apply (by fun_prop) Metric.isClosed_cthickening.measurableSet]
  calc _ = (μ.prod κ) (F ×ˢ Icc (-r) r) := by simp [Measure.prod_prod,carried]
       _ ≤ _ := by
         apply measure_mono
         intro z hz
         apply Metric.mem_cthickening_of_dist_le _ z.1 _ _ hz.1
         simpa [Real.dist_eq] using (abs_le.mpr hz.2 : |z.2| ≤ r)

/-- For the probability on the actual output, positive local kernel mass
and summable changes of the convolved laws suffice for positive length. -/
theorem volume_pos_of_convolved_steps {F : Set ℝ} (hF : IsCompact F)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (carried : μ F = 1)
    (κ : ℕ → Measure ℝ) [∀ n, IsFiniteMeasure (κ n)] (ac : ∀ n, κ n ≪ volume)
    (e : ℕ → ℝ≥0∞) (hsum : ∑' n, e n ≠ ∞)
    (step : ∀ n s, MeasurableSet s → (μ ∗ κ (n+1)) s ≤ (μ ∗ κ n) s + e n)
    (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0)) {c : ℝ≥0∞} (hc : 0 < c)
    (hit : ∃ᶠ n in atTop, c ≤ κ n (Icc (-(r n)) (r n))) : 0 < volume F :=
  volume_pos_of_smoothing_steps hF (fun n => μ ∗ κ n)
    (fun n => Measure.conv_absolutelyContinuous (ac n)) e hsum step r hr hc
    (hit.mono fun n hn => hn.trans (convolution_mass_near μ (κ n) carried (r n)))

#print axioms volume_pos_of_smoothing_steps
#print axioms volume_pos_of_summable_kernel_differences
#print axioms box_kernel_shift
#print axioms product_box_perturbation
#print axioms convolution_mass_near
#print axioms volume_pos_of_convolved_steps

end BanajiYu.Continue45
