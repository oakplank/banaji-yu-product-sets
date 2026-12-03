import PhaseOscillation

/-! A deterministic limit and a uniform upper rate for subadditive
families with jumps of bounded size. The raw functions need not be measurable. -/

open MeasureTheory Filter Topology Set FractalGeometry.Ergodic

namespace BanajiYu.Continue45

variable {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] {T : X → X}

/-- A continuous bounded-error majorant becomes subadditive after adding its
error once. Kingman's theorem gives the same finite rate for the original
family. Every larger rate eventually bounds every phase at once. -/
theorem phase_rate_exists (erg : Ergodic T μ) (motion : LipschitzWith 1 T)
    {g : ℕ → X → ℝ} (subadd : IsSubadditiveCocycle T g)
    (nonpos : ∀ n, 1 ≤ n → ∀ x, g n x ≤ 0)
    {A C : ℝ} (lower : ∀ n, 1 ≤ n → ∀ x, A*n ≤ g n x) (hC : 0 ≤ C)
    (osc : ∀ n, ∃ lo hi δ : ℝ, (∀ x, lo ≤ g n x ∧ g n x ≤ hi) ∧ 0 < δ ∧
      ∀ x y, dist x y < δ → g n y ≤ g n x+C) :
    ∃ a : ℝ, (∀ᵐ x ∂μ, Tendsto (fun n : ℕ => g n x/n) atTop (𝓝 a)) ∧
      ∀ b > a, ∀ᶠ n : ℕ in atTop, ∀ x, g n x/(n:ℝ) < b := by
  classical
  have major (n : ℕ) : ∃ h : X → ℝ, Continuous h ∧ ∀ x, g n x ≤ h x ∧ h x ≤ g n x+C := by
    obtain ⟨lo,hi,δ,bounds,hd,near⟩ := osc n
    exact majorant_of_local_oscillation _ bounds hC hd near
  choose H Hc HB using major
  let G (n : ℕ) (x : X) := H n x+C
  have cont (n : ℕ) : Continuous (G n) := (Hc n).add continuous_const
  have integ (n : ℕ) : Integrable (G n) μ :=
    (cont n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have approx (n : ℕ) (x : X) : g n x ≤ G n x ∧ G n x ≤ g n x+2*C := by
    dsimp [G]
    constructor <;> linarith [(HB n x).1,(HB n x).2]
  have subG : IsSubadditiveCocycle T G := by
    intro m n x
    dsimp [G]
    linarith [(HB (m+n) x).2,subadd m n x,(HB m x).1,(HB n (T^[m] x)).1]
  have bounded : BddBelow (range (fun n : ℕ => (∫ x, G n x ∂μ)/n)) := by
    refine ⟨min A 0,?_⟩
    rintro _ ⟨n,rfl⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    apply (min_le_left ..).trans
    apply (le_div_iff₀ (by positivity : (0:ℝ) < n)).mpr
    have bound := integral_mono (μ := μ) (integrable_const (A*(n:ℝ))) (integ n)
      (fun x => (lower n (by omega) x).trans (approx n x).1)
    simpa using bound
  let a := sInf ((fun n : ℕ => (∫ x, G n x ∂μ)/n) '' Ici 1)
  have point := kingman_ergodic erg subG (fun n => (cont n).measurable) integ bounded
  have raw : ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => g n x/n) atTop (𝓝 a) := by
    filter_upwards [point] with x hx
    change Tendsto (fun n : ℕ => G n x/n) atTop (𝓝 a) at hx
    have lo : Tendsto (fun n : ℕ => G n x/n-(2*C)/n) atTop (𝓝 a) := by
      simpa using hx.sub (tendsto_const_div_atTop_nhds_zero_nat (2*C))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le lo hx
    · intro n
      change G n x/n-(2*C)/n ≤ g n x/n
      rw [← sub_div]
      exact div_le_div_of_nonneg_right (by linarith [(approx n x).2]) (Nat.cast_nonneg _)
    · intro n
      exact div_le_div_of_nonneg_right (approx n x).1 (Nat.cast_nonneg _)
  refine ⟨a,raw,?_⟩
  intro b hab
  obtain ⟨a',haa',ha'b⟩ := exists_between hab
  apply uniform_phase_rate_of_ae erg motion subadd nonpos hC osc ha'b
  filter_upwards [raw] with x hx
  exact (hx.eventually (gt_mem_nhds haa')).mono fun _ h => le_of_lt h

#print axioms phase_rate_exists

end BanajiYu.Continue45
