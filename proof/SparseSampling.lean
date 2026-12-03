import SampleAxis

/-! The selected first letter is binary even when the original alphabet
has more symbols. Its own stationary law has a positive interval exponent. -/

open Set MeasureTheory Filter Real
open scoped ENNReal Topology

namespace BanajiYu.Continue45

noncomputable section

abbrev twoLaw (b : ℝ) (u : Fin 2 → ℝ) := blockLaw (J := Fin 2) (by decide) b u

theorem twoLaw_sparse {b : ℝ} (b0 : 0 < b) (b1 : b < 1) (u : Fin 2 → ℝ)
    (ne : u 0 ≠ u 1) : SparseBands (twoLaw b u) := by
  let c := (u 0+u 1)/2
  let d := (u 0-u 1)/2
  have d0 : d ≠ 0 := div_ne_zero (sub_ne_zero.mpr ne) (by norm_num)
  let σ := binaryBlockLaw b c d
  have code : (fun j : Fin 2 => if j=0 then c+d else c-d)=u := by
    funext j; fin_cases j <;> simp [c,d] <;> ring
  have eq : σ=twoLaw b u := by dsimp only [σ,binaryBlockLaw,twoLaw]; rw [code]
  rw [← eq]
  refine ⟨π/(2*|d|),by positivity,?_⟩
  intro δ δ0 D D0
  have a1 : 1 < b⁻¹ := (one_lt_inv₀ b0).mpr b1
  obtain ⟨γ,γ0,C,C0,hh⟩ := binary_physical_band_peaks σ (c := c) a1 d0 δ0 D0
    (by simpa only [inv_inv] using binary_blockLaw_stationary b0 b1 c d)
  refine ⟨γ,γ0,C,C0,?_⟩
  intro U U1
  obtain ⟨F,Fsize,h⟩ := hh U U1
  let center (i : ℤ) := (i:ℝ)*π/d
  refine ⟨F.image center,(Nat.cast_le.mpr Finset.card_image_le).trans Fsize,?_⟩
  intro ξ hξ hp
  obtain ⟨i,hi,near⟩ := h ξ hξ hp
  exact ⟨center i,Finset.mem_image.mpr ⟨i,hi,rfl⟩,near⟩

theorem twoLaw_ball_growth {b : ℝ} (b0 : 0 < b) (half : b < 1/2) (u : Fin 2 → ℝ)
    (u0 : 0 < u 0) (ord : u 0 < u 1) :
    ∃ s > (0:ℝ), ∃ C > (0:ℝ), ∀ y r,0 < r →
      twoLaw b u (Metric.ball y r) ≤ ENNReal.ofReal (C*r^s) := by
  have b1 : b < 1 := by linarith
  have den := sub_pos.mpr b1
  let lo := u 0/(1-b)
  let hi := u 1/(1-b)
  let K := Icc lo hi
  have lo0 : 0 < lo := div_pos u0 den
  have wide : lo < hi := (div_lt_div_iff_of_pos_right den).mpr ord
  have lfix : b*lo+u 0=lo := by dsimp [lo]; field_simp; ring
  have hfix : b*hi+u 1=hi := by dsimp [hi]; field_simp; ring
  have gap : b*hi+u 0 < b*lo+u 1 := by
    nlinarith [mul_pos (show 0 < 1-2*b by linarith) (sub_pos.mpr wide)]
  have between (i : Fin 2) : u 0 ≤ u i ∧ u i ≤ u 1 := by
    fin_cases i <;> simp [ord.le]
  have maps (i) : MapsTo (fun x => b*x+u i) K K := by
    intro x hx
    exact ⟨by linarith [(between i).1,mul_le_mul_of_nonneg_left hx.1 b0.le],
      by linarith [(between i).2,mul_le_mul_of_nonneg_left hx.2 b0.le]⟩
  have sep : Disjoint ((fun x => b*x+u 0) '' K) ((fun x => b*x+u 1) '' K) := by
    apply disjoint_left.mpr
    rintro z ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    linarith [mul_le_mul_of_nonneg_left hx.2 b0.le,mul_le_mul_of_nonneg_left hy.1 b0.le]
  let A : Axis := {
    N := 2, many := by decide, ρ := b, pos := b0, small := b1, b := u, lo := lo, hi := hi,
    away := lo0, wide := wide, maps := maps, disj := by
      intro i j ne
      fin_cases i <;> fin_cases j
      exacts [(ne rfl).elim,sep,sep.symm,(ne rfl).elim],
    μ := twoLaw b u, prob := inferInstance,
    mass := blockLaw_carried (by decide) b0.le b1 u isClosed_Icc (nonempty_Icc.mpr wide.le) maps,
    stationary := by simpa using blockLaw_stationary (by decide) b0.le b1 u }
  have near : ∀ᶠ t in 𝓝[>] (0:ℝ),1/2 < b^t := by
    have cont : ContinuousAt (fun t : ℝ => b^t) 0 :=
      continuousAt_const.rpow continuousAt_id (Or.inl b0.ne')
    exact (cont.tendsto.eventually (lt_mem_nhds (by norm_num : (1/2:ℝ) < b^(0:ℝ)))).filter_mono nhdsWithin_le_nhds
  have positive : ∀ᶠ t in 𝓝[>] (0:ℝ),0 < t := self_mem_nhdsWithin
  obtain ⟨s,s0,rt⟩ := (positive.and near).exists
  exact ⟨s,s0,A.ball_growth s0 rt.le⟩

theorem sparse_convolution_ball (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s C : ℝ} (growth : ∀ y r,0 < r → μ (Metric.ball y r) ≤ ENNReal.ofReal (C*r^s))
    (y r : ℝ) (r0 : 0 < r) : (μ ∗ ν) (Metric.ball y r) ≤ ENNReal.ofReal (C*r^s) := by
  rw [Measure.conv_comm,Measure.conv,Measure.map_apply measurable_add Metric.isOpen_ball.measurableSet,
    Measure.prod_apply (measurable_add Metric.isOpen_ball.measurableSet)]
  calc
    _ ≤ ∫⁻ _ : ℝ,ENNReal.ofReal (C*r^s) ∂ν := by
      apply lintegral_mono
      intro x
      refine le_trans (measure_mono ?_) (growth (y-x) r r0)
      intro z hz
      apply Metric.mem_ball.mpr
      change dist (x+z) y < r at hz
      simpa only [Real.dist_eq,show z-(y-x)=x+z-y by ring] using hz
    _ = _ := by simp

theorem actual_sparse_sample (A : Axis) (first : Fin 2 → Fin A.N) (pos : 0 < A.b (first 0))
    (ord : A.b (first 0) < A.b (first 1)) (m : ℕ) (half : A.ρ^(m+2) < 1/2)
    {K : Set ℝ} (closed : IsClosed K) (nonempty : K.Nonempty) (maps : ∀ i,MapsTo (A.act i) K K) :
    let σ := twoLaw (A.ρ^(m+2)) (fun j => A.b (first j))
    SparseBands σ ∧ (σ ∗ suffixLaw A m) K=1 ∧ ∃ s > (0:ℝ), ∃ C > (0:ℝ), ∀ y r,0 < r →
      (σ ∗ suffixLaw A m) (Metric.ball y r) ≤ ENNReal.ofReal (C*r^s) := by
  intro σ
  have b0 := pow_pos A.pos (m+2)
  refine ⟨twoLaw_sparse b0 (by linarith) _ ord.ne,?_,?_⟩
  · obtain ⟨_,h⟩ := reserved_words_carried A.many A.pos A.small A.b first closed nonempty maps m
    exact h
  · obtain ⟨s,s0,C,C0,bd⟩ := twoLaw_ball_growth b0 half (fun j => A.b (first j)) pos ord
    exact ⟨s,s0,C,C0,sparse_convolution_ball σ (suffixLaw A m) bd⟩

#print axioms twoLaw_sparse
#print axioms twoLaw_ball_growth
#print axioms sparse_convolution_ball
#print axioms actual_sparse_sample

end
end BanajiYu.Continue45
