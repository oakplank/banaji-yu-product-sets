import ReachablePhases

/-! Submultiplicativity of the largest two-copy window along the real
coordinate clock, including the next phase of every stopped projection. -/

open MeasureTheory Set
open scoped ENNReal BigOperators Topology

namespace BanajiYu.Continue45

noncomputable section

def peakWindow (μ : Measure ℝ) (r : ℝ) : ℝ≥0∞ := ⨆ t : ℝ, μ (window t r)

private lemma peak_mono (μ : Measure ℝ) {r u : ℝ} (h : r ≤ u) :
    peakWindow μ r ≤ peakWindow μ u := by
  apply iSup_le
  intro t
  exact (measure_mono (show window t r ⊆ window t u from fun _ hx => hx.trans h)).trans
    (le_iSup (fun t => μ (window t u)) t)

lemma peak_double (μ : Measure ℝ) (r : ℝ) :
    peakWindow μ (2*r) ≤ 2*peakWindow μ r := by
  apply iSup_le
  intro t
  have cover : window t (2*r) ⊆ window (t-r) r ∪ window (t+r) r := by
    intro z hz
    change |z-t| ≤ 2*r at hz
    obtain ⟨hl,hr⟩ := abs_le.mp hz
    rcases le_total z t with hzt|htz
    · left
      change |z-(t-r)| ≤ r
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    · right
      change |z-(t+r)| ≤ r
      exact abs_le.mpr ⟨by linarith,by linarith⟩
  refine (measure_mono cover).trans ((measure_union_le _ _).trans ?_)
  rw [two_mul]
  exact add_le_add (le_iSup (fun a => μ (window a r)) _) (le_iSup (fun a => μ (window a r)) _)

private theorem peak_enlarge (μ : Measure ℝ) (r : ℝ) (n : ℕ) :
    peakWindow μ ((2:ℝ)^n*r) ≤ (2:ℝ≥0∞)^n*peakWindow μ r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc,pow_succ' (2:ℝ≥0∞),mul_assoc]
    exact (peak_double μ _).trans (mul_le_mul' le_rfl ih)

private lemma affine_window {J : Type*} [Fintype J] (μ ν : Measure ℝ)
    (p : J → ℝ≥0∞) (d : J → ℝ) {b : ℝ}
    (split : μ = ∑ j, p j • ν.map (fun y => b*y+d j)) (t r : ℝ) :
    μ (window t r) = ∑ j, p j * ν ((fun y => b*y+d j) ⁻¹' window t r) := by
  conv_lhs => rw [split]
  simp only [Measure.finsetSum_apply,Measure.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Measure.map_apply (by fun_prop) (window_meas _ _)]

/-- A fine window forces every contributing prefix into a coarse window.
Its remaining mass is bounded by the next-phase law at the normalized radius. -/
theorem stopped_window_product {J : Type*} [Fintype J] (μ ν : Measure ℝ)
    [IsProbabilityMeasure ν] (p : J → ℝ≥0∞) (d : J → ℝ) {b H : ℝ} (hb : 0 < b)
    (split : μ = ∑ j, p j • ν.map (fun y => b*y+d j)) (bounded : ∀ᵐ y ∂ν, |y| ≤ H)
    {u : ℝ} (hu : u ≤ 1) :
    peakWindow μ (b*u) ≤ peakWindow μ ((2*H+1)*b)*peakWindow ν u := by
  apply iSup_le
  intro t
  let f (j : J) (x : ℝ) := b*x+d j
  let coarse := window t ((2*H+1)*b)
  have term (j : J) : ν ((f j) ⁻¹' window t (b*u)) ≤
      ν ((f j) ⁻¹' coarse)*peakWindow ν u := by
    by_cases hex : ∃ x, |x| ≤ H ∧ f j x ∈ window t (b*u)
    · obtain ⟨x,hx,ht⟩ := hex
      have full : ν ((f j) ⁻¹' coarse) = 1 := by
        apply (mem_ae_iff_prob_eq_one ((by dsimp [f]; fun_prop : Measurable (f j))
          (window_meas t _))).mp
        filter_upwards [bounded] with y hy
        change |f j y-t| ≤ _
        have delta : |f j y-f j x| ≤ b*(2*H) := by
          rw [show f j y-f j x=b*(y-x) by dsimp [f]; ring,abs_mul,abs_of_pos hb]
          apply mul_le_mul_of_nonneg_left _ hb.le
          rw [abs_le] at hx hy ⊢
          constructor <;> linarith
        have h := abs_sub_le (f j y) (f j x) t
        change |f j x-t| ≤ b*u at ht
        nlinarith [mul_le_mul_of_nonneg_left hu hb.le]
      rw [full,one_mul]
      refine (measure_mono (t := window ((t-d j)/b) u) ?_).trans
        (le_iSup (fun z => ν (window z u)) _)
      intro y hy
      change |b*y+d j-t| ≤ b*u at hy
      change |y-(t-d j)/b| ≤ u
      rw [show y-(t-d j)/b=(b*y+d j-t)/b by field_simp; ring,abs_div,abs_of_pos hb,div_le_iff₀ hb]
      linarith
    · have zero : ν ((f j) ⁻¹' window t (b*u)) = 0 := by
        apply measure_mono_null_ae (t := (∅ : Set ℝ)) _ measure_empty
        filter_upwards [bounded] with x hx hmem
        exact (hex ⟨x,hx,hmem⟩).elim
      rw [zero]
      exact bot_le
  rw [affine_window μ ν p d split]
  calc
    _ ≤ ∑ j, p j*(ν ((f j) ⁻¹' coarse)*peakWindow ν u) :=
      Finset.sum_le_sum (fun j _ => mul_le_mul' le_rfl (term j))
    _ = μ coarse * peakWindow ν u := by
      rw [affine_window μ ν p d split,Finset.sum_mul]
      simp only [f,coarse,mul_assoc]
    _ ≤ _ := mul_le_mul' (le_iSup (fun z => μ (window z ((2*H+1)*b))) t) le_rfl

def phaseDifference {k : ℕ} (μ : Fin k → Measure ℝ) (L v : Fin k → ℝ) (θ : ClockPhases k) :=
  differenceLaw (projectedAxes μ (fun i => v i*Real.exp (L i*(θ i:ℝ))))

/-- The same finite enlargement constant works for every physical clock
phase and every two times n,m. No common power of the coordinate ratios is
assumed. -/
theorem physical_clock_window_product {k : ℕ} (I : Fin k → Type) [∀ i, Fintype (I i)]
    (μ : Fin k → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (p : (i : Fin k) → I i → ℝ≥0∞) (d : (i : Fin k) → I i → ℝ)
    {a : ℝ} (ha : 0 ≤ a) (L v : Fin k → ℝ) (hL : ∀ i, 0 < L i)
    (stat : ∀ i, μ i = ∑ j, p i j • (μ i).map (fun z => Real.exp (-L i)*z+d i j))
    {H : ℝ} (bounded : ∀ θ, ∀ᵐ y ∂phaseDifference μ L v θ, |y| ≤ H) :
    ∃ K : ℕ, ∀ n m : ℕ, ∀ θ : ClockPhases k,
      peakWindow (phaseDifference μ L v θ) ((Real.exp (-a))^(n+m)) ≤
        (2:ℝ≥0∞)^K * peakWindow (phaseDifference μ L v θ) ((Real.exp (-a))^n) *
          peakWindow (phaseDifference μ L v (phaseAt a L θ n)) ((Real.exp (-a))^m) := by
  obtain ⟨K,hK⟩ := pow_unbounded_of_one_lt (2*H+1) (by norm_num : (1:ℝ)<2)
  refine ⟨K,?_⟩
  intro n m θ
  let C := physicalClock I μ p d ((n:ℝ)*a) (mul_nonneg (Nat.cast_nonneg _) ha) L hL stat
  let A := C.pairs v
  have scale : C.b = (Real.exp (-a))^n := by
    change Real.exp (-(n*a)) = _
    rw [← Real.exp_nat_mul]; congr 1; ring
  have advance : C.T θ = phaseAt a L θ n := by
    funext i
    apply Subtype.ext
    change Int.fract (_+((n:ℝ)*a)/L i) = Int.fract _
    congr 1
    ring
  have fine := stopped_window_product (A.law θ) (A.law (C.T θ)) _ (A.shift θ)
    (show 0 < C.b from Real.exp_pos _) (A.split θ) (bounded (C.T θ))
    (u := (Real.exp (-a))^m) (pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith)))
  change peakWindow (phaseDifference μ L v θ) (C.b * (Real.exp (-a))^m) ≤
    peakWindow (phaseDifference μ L v θ) ((2*H+1)*C.b) *
      peakWindow (phaseDifference μ L v (C.T θ)) ((Real.exp (-a))^m) at fine
  rw [advance,scale] at fine
  rw [pow_add]
  refine fine.trans (mul_le_mul' ?_ le_rfl)
  exact (peak_mono _ (mul_le_mul_of_nonneg_right hK.le (by positivity))).trans (peak_enlarge _ _ _)

#print axioms stopped_window_product
#print axioms physical_clock_window_product

end
end BanajiYu.Continue45
