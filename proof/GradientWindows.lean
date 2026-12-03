import GradientClock
import ReferenceWindows

/-! The full reference exponent supplies one wide-window test. Its exact
block recurrence works on a neighborhood of the physical gradient and on
the whole reachable phase group. The final window has unscaled physical units. -/

open MeasureTheory Filter Topology Set FractalGeometry FractalGeometry.Lq
open scoped ENNReal

namespace BanajiYu.Continue45

noncomputable section

private theorem scaled_projection_window {k : ℕ} (μ : Fin k → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (L w : Fin k → ℝ) (θ : ClockPhases k) {c : ℝ} (hc : 0 < c)
    (t u : ℝ) : differenceLaw (clockProjection μ L w θ) (window t u)=
    differenceLaw (clockProjection μ L (fun i => c*w i) θ) (window (c*t) (c*u)) := by
  let ν := clockProjection μ L w θ
  have scaled : clockProjection μ L (fun i => c*w i) θ=ν.map (c*·) := by
    unfold ν clockProjection projectedAxes
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1; funext x
    dsimp; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; ring
  rw [scaled]
  change (ν.prod ν).map _ _=((ν.map (c*·)).prod (ν.map (c*·))).map _ _
  rw [Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_apply (by fun_prop) (window_meas t u),Measure.map_apply (by fun_prop) (window_meas (c*t) (c*u))]
  congr 1; ext z
  change |z.1-z.2-t| ≤ u ↔ |c*z.1-c*z.2-c*t| ≤ c*u
  rw [← mul_sub,← mul_sub,abs_mul,abs_of_pos hc,mul_le_mul_iff_right₀ hc]

private theorem scaled_carried {k : ℕ} (μ : Fin k → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (L v : Fin k → ℝ) {D c : ℝ} (hc : 0 < c)
    (ht : ∀ θ : ClockPhases k, ∀ i, ∀ᵐ z ∂μ i, |Real.exp (L i*(θ i:ℝ))*z| ≤ D)
    (small : c*(∑ i,|v i| * D) ≤ 1/8) (θ : ClockPhases k) :
    clockProjection μ L (fun i => c*v i) θ (Icc (-(1/8):ℝ) (1/8))ᶜ=0 := by
  unfold clockProjection projectedAxes
  rw [Measure.map_apply (by fun_prop) measurableSet_Icc.compl]
  apply measure_eq_zero_iff_ae_notMem.mpr
  have hp : ∀ᵐ x ∂Measure.pi μ, ∀ i, |Real.exp (L i*(θ i:ℝ))*x i| ≤ D := ae_all_iff.mpr
    (fun i => (measurePreserving_eval μ i).quasiMeasurePreserving.ae (ht θ i))
  filter_upwards [hp] with x hx
  apply not_not.mpr
  apply abs_le.mp
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun i => c*(|v i| * D)) ?_).trans ?_)
  · intro i _
    calc
      |c*v i*Real.exp (L i*(θ i:ℝ))*x i| = c*(|v i| * |Real.exp (L i*(θ i:ℝ))*x i|) := by
        rw [mul_assoc,mul_assoc,abs_mul,abs_of_pos hc,abs_mul]
      _ ≤ c*(|v i| * D) := by gcongr; exact hx i
  · rwa [← Finset.mul_sum]

theorem physical_nearby_gradient_windows {k : ℕ} (A : Fin (k+1) → Axis) (M : ℕ) (hM : 0 < M)
    (I : Fin (k+1) → Type) [∀ i, Fintype (I i)] (μ : Fin (k+1) → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (p : (i : Fin (k+1)) → I i → ℝ≥0∞)
    (d : (i : Fin (k+1)) → I i → ℝ) (code : ∀ i, BlockCode (A i) (I i) M (d i))
    (digit : (i : Fin (k+1)) → I i) (positive : ∀ i j, 0 < (p i j).toReal)
    {H : ℝ} (hH : 0 ≤ H) (hull : ∀ i, ∀ᵐ z ∂μ i, |z| ≤ H) :
    let L := blockLengths A M
    let turn := torusTurn (Real.log 2) L
    (∀ i, μ i=∑ j,p i j • (μ i).map (fun x => Real.exp (-L i)*x+d i j)) →
    1 < ∑ i, -Real.log (digitPair p i)/L i →
    ∀ᵐ v ∂Measure.pi (fun i => (A i).gradient), ∀ s ∈ Ico (0:ℝ) 1,
      ∃ V : Set (Fin (k+1) → ℝ), IsOpen V ∧ v ∈ V ∧ ∃ C > (0:ℝ), ∀ w ∈ V,
      ∀ x : clockGroup turn, ∀ t u : ℝ, 0 < u → u ≤ 1 →
        differenceLaw (clockProjection μ L w (torusPhases (x:UnitTorus (k+1)))) (window t u) ≤
          ENNReal.ofReal (C*u^s) := by
  intro L turn stat supercrit
  let θ (x : clockGroup turn) := torusPhases (x:UnitTorus (k+1))
  have hL := blockLengths_pos A hM
  obtain ⟨D,hD,wordBound,tail⟩ := uniform_axis_bounds I μ d L hL hH hull
  have rates := physical_ae_gradient_second_rate A M hM I μ p d code digit positive hH hull stat supercrit
  filter_upwards [rates] with v hv s hs
  let S := ∑ i, |v i| * D
  have S0 : 0 ≤ S := Finset.sum_nonneg (fun i _ => mul_nonneg (abs_nonneg _) hD)
  let c := 1/(8*(S+1))
  have hc : 0 < c := by dsimp [c]; positivity
  have c1 : c ≤ 1 := by dsimp [c]; rw [div_le_iff₀ (by positivity)]; linarith
  have small : c*S ≤ 1/8 := by
    dsimp [c]; rw [one_div_mul_eq_div,div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  let normalize (w : Fin (k+1) → ℝ) (i : Fin (k+1)) := c*w i
  let v' := normalize v
  let law (x : clockGroup turn) := clockProjection μ L v' (θ x)
  have order := hv c hc (1/8) (by norm_num) (scaled_carried μ L v hc tail small) (by norm_num)
  let B := 4*((∑ i, |v' i| * D)+1)+2
  obtain ⟨n,hn,ref⟩ := wide_reference_block law order B s hs.2
  let Q := dyadicBlock I μ p d L hL stat n
  let next (x : clockGroup turn) := (groupTurn turn+·)^[n] x
  have advance (x) : Q.T (θ x)=θ (next x) := by
    have step := ((torus_clock_step (Real.log 2) L).iterate_right n) x
    rw [phase_step_iterate] at step
    refine Eq.trans ?_ step.symm
    funext i; apply Subtype.ext
    change Int.fract (_+((n:ℝ)*Real.log 2)/L i)=Int.fract (_+(n:ℝ)*(Real.log 2/L i))
    rw [mul_div_assoc]
  let P := Q.reindex θ next advance
  have scale : P.b=1/(2:ℝ)^n := by
    change Real.exp (-((n:ℝ)*Real.log 2))=_
    rw [Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by norm_num),one_div]
  have b0 : 0 < P.b := by rw [scale]; positivity
  have b1 : P.b < 1 := by rw [scale,div_lt_one (by positivity)]; exact one_lt_pow₀ (by norm_num) (by omega)
  obtain ⟨U,opened,atv,stable⟩ := P.neighborhood_windows v' hD b0 b1 hs.1
    (fun x i j => wordBound (θ x) i _ j) (fun x i => tail (θ x) i) (fun x t => by
      change differenceLaw (law x) (window t (B*P.b)) ≤ ENNReal.ofReal (P.b^s)
      simpa only [scale,mul_one_div] using ref x t)
  have cont : Continuous normalize := continuous_pi (fun i => continuous_const.mul (continuous_apply i))
  refine ⟨normalize ⁻¹' U,opened.preimage cont,atv,(c/P.b)^s,Real.rpow_pos_of_pos (div_pos hc b0) _,?_⟩
  intro w hw x t u hu u1
  rw [scaled_projection_window μ L w (θ x) hc]
  have bound := stable (normalize w) hw x (c*t) (c*u) (mul_pos hc hu)
    ((mul_le_mul_of_nonneg_left u1 hc.le).trans (by simpa only [mul_one] using c1))
  refine bound.trans (le_of_eq (congrArg ENNReal.ofReal ?_))
  rw [show c*u/P.b=(c/P.b)*u by ring,Real.mul_rpow (div_nonneg hc.le b0.le) hu.le]

#print axioms physical_nearby_gradient_windows

end
end BanajiYu.Continue45
