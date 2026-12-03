import RegularReturns
import TerminalSpectrum

/-! The dimension step for an invertible dyadic clock. Exponential word
separation is needed at the initial phase; the inverse theorem applies at
the terminal phase. The laws in the middle need not be equal. -/

open MeasureTheory Filter Topology Set FractalGeometry FractalGeometry.Lq
open scoped ENNReal

namespace BanajiYu.Continue45

theorem rescaled_prefix_law {J : Type*} [Fintype J] (μ ν : Measure ℝ) [IsFiniteMeasure ν]
    (w d : J → ℝ) (n : ℕ) (h : μ=∑ i,ENNReal.ofReal (w i) • ν.map (fun x => (1/(2:ℝ)^n)*x+d i)) :
    μ=((atomicMeasure Finset.univ w (fun i => (2:ℝ)^n*d i)).conv ν).map (fun x => x/2^n+0) := by
  classical
  let y (i : J) := (2:ℝ)^n*d i
  have conv (S : Finset J) : (atomicMeasure S w y).conv ν =
      ∑ i ∈ S,ENNReal.ofReal (w i) • ν.map (y i+·) := by
    unfold atomicMeasure
    induction S using Finset.induction_on with
    | empty => simp [Measure.zero_conv]
    | insert j S out ih =>
      rw [Finset.sum_insert out,Finset.sum_insert out,Measure.add_conv,Measure.conv_smul_left,Measure.dirac_conv,ih]
  let f (x : ℝ) := x/(2:ℝ)^n+0
  have fm : Measurable f := by dsimp [f]; fun_prop
  change μ=((atomicMeasure Finset.univ w y).conv ν).map f
  rw [h,conv,Measure.map_finset_sum' fm.aemeasurable]
  apply Finset.sum_congr rfl
  intro i _
  rw [Measure.map_smul _ fm.aemeasurable,Measure.map_map fm (by fun_prop)]
  congr 2; funext x; dsimp [f,y]; field_simp; ring

/-- The common almost-sure exponent dominates the separated raw prefix
pressure at each terminal law for which real-line flattening holds. -/
theorem ae_clock_pressure_bound {X : Type*} [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]
    {T S : X → X} (undo : Function.LeftInverse T S) (preserve : MeasurePreserving S P P)
    (μ : X → Measure ℝ) [∀ x, IsProbabilityMeasure (μ x)] (hull : ∀ x, μ x (Icc (-1:ℝ) 1)ᶜ=0)
    (J : X → ℕ → Type) [∀ x n, Fintype (J x n)] (w y : (x : X) → (n : ℕ) → J x n → ℝ)
    (weight : ∀ x n i, 0 < w x n i)
    (split : ∀ x n, μ x=((atomicMeasure Finset.univ (w x n) (y x n)).conv (μ (T^[n] x))).map
      (fun z => z/(2:ℝ)^n+0)) (R : ℕ) (hR : 1 ≤ R)
    (sep : ℕ → Set X) (sm : ∀ n, MeasurableSet (sep n)) (sae : ∀ᵐ x ∂P, ∀ᶠ n : ℕ in atTop, x ∈ sep n)
    (gaps : ∀ n x, x ∈ sep n → ∀ i j, i ≠ j → 1/(2:ℝ)^(R*n) ≤ |y x n i-y x n j|)
    {q : ℝ} (hq : 1 < q) (em : ∀ n, Measurable (fun x => lqSum (μ x) q n))
    {τ d : ℝ} (lim : ∀ᵐ x ∂P, Tendsto (lqExponent (μ x) q) atTop (𝓝 τ))
    (upper : ∀ b < τ, ∀ᶠ n : ℕ in atTop, ∀ x, lqSum (μ x) q n ≤ dyadicDecay b n)
    (raw : ∀ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ x, (∑ i,(w x n i)^q) ≤ dyadicDecay (d-δ) n) :
    ∀ᵐ x ∂P, Flattening (μ x) q → d ≤ τ := by
  have lower : ∀ᵐ x ∂P, ∀ δ > 0, ∀ᶠ n : ℕ in atTop, dyadicDecay (τ+δ) n ≤ lqSum (μ x) q n := by
    filter_upwards [lim] with x hx
    exact actual_lower_rate zero_le_one (hull x) hq.le hx
  have returns := regular_returning_prefixes P undo preserve sep sm sae _ em τ lower
  filter_upwards [returns,lim] with x back hlim flat
  have eq : lqSpectrum (μ x) q=τ := hlim.liminf_eq
  rw [← eq]
  apply terminal_pressure_bound J w y weight (μ x) (hull x) hq flat R hR
  intro δ hd
  apply ((back δ hd R).and_eventually ((upper (τ-δ) (by linarith)).and (raw δ hd))).mono
  rintro n ⟨⟨z,endAt,hsep,lo⟩,coarse,words⟩
  let η := (atomicMeasure Finset.univ (w z n) (y z n)).conv (μ x)
  have law : μ z=η.map (fun t => t/2^n+0) := by simpa only [endAt,η] using split z n
  have res (m : ℕ) : lqSum (μ z) q (m+n)=lqSum η q m := by
    rw [law]; exact lqSum_map_dyadic η q m n (b := 0) (by simp)
  have fine : dyadicDecay ((τ+δ)*(1+R)) n ≤ lqSum η q (R*n) := by
    rw [← res,Nat.add_comm]; exact lo
  have coarse' : lqSum η q 0 ≤ dyadicDecay (τ-δ) n := by rw [← res,Nat.zero_add]; exact coarse z
  exact ⟨z,gaps n z hsep,by rwa [eq],by rwa [eq],words z⟩

/-- A single reference phase represents the whole spectrum at all orders
greater than one on a set of full measure. -/
theorem common_terminal_profile {X : Type*} [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]
    (μ : X → Measure ℝ) [∀ x, IsProbabilityMeasure (μ x)] {H : ℝ} (hH : 0 ≤ H)
    (hull : ∀ x, μ x (Icc (-H) H)ᶜ=0)
    (rates : ∀ r : ℚ, 1 < (r:ℝ) → ∃ τ : ℝ, (∀ᵐ x ∂P, Tendsto (lqExponent (μ x) r) atTop (𝓝 τ)) ∧
      ∀ b < τ, ∀ᶠ n : ℕ in atTop, ∀ x, lqSum (μ x) r n ≤ (2:ℝ)^(-(b*n))) :
    ∃ z : X, ∀ᵐ x ∂P, ∀ q : ℝ, 1 < q → lqSpectrum (μ x) q=lqSpectrum (μ z) q := by
  let Good (x : X) := ∀ q : ℝ, 1 < q →
      Tendsto (lqExponent (μ x) q) atTop (𝓝 (lqSpectrum (μ x) q)) ∧
      ∀ b < lqSpectrum (μ x) q, ∀ᶠ n : ℕ in atTop, ∀ y, lqSum (μ y) q n ≤ (2:ℝ)^(-(b*n))
  have ae : ∀ᵐ x ∂P, Good x := terminal_all_orders P μ hH hull rates
  have compare (x z : X) (hx : Good x) (hz : Good z) (q : ℝ) (hq : 1 < q) :
      lqSpectrum (μ x) q ≤ lqSpectrum (μ z) q := by
    by_contra no
    obtain ⟨b,lb,ub⟩ := exists_between (lt_of_not_ge no)
    have low : ∀ᶠ n : ℕ in atTop, b ≤ lqExponent (μ z) q n := by
      filter_upwards [(hx q hq).2 b ub,eventually_ge_atTop 1] with n h hn
      apply (le_div_iff₀ (show (0:ℝ)<n by exact_mod_cast hn)).mpr
      have le := (Real.logb_le_iff_le_rpow (b := 2) (by norm_num) (lqSum_pos hH (hull z) hq.le n)).mpr (h z)
      linarith
    exact (not_le_of_gt lb) (le_of_tendsto_of_tendsto tendsto_const_nhds (hz q hq).1 low)
  obtain ⟨z,hz⟩ := ae.exists
  refine ⟨z,?_⟩
  filter_upwards [ae] with x hx q hq
  exact le_antisymm (compare x z hx hz q hq) (compare z x hz hx q hq)

#print axioms rescaled_prefix_law
#print axioms ae_clock_pressure_bound
#print axioms common_terminal_profile

end BanajiYu.Continue45
