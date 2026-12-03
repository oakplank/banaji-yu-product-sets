import FractalGeometry.Ergodic.Kingman
import Mathlib

/-! Uniform control on compact phases from one continuous block majorant.
The dynamical requirement is ergodicity of a nonexpanding map with a
probability of full support, as for the rotation on the actual orbit closure. -/

open MeasureTheory Filter Topology Set FractalGeometry.Ergodic

namespace BanajiYu.Continue45

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] {T : X → X}

/-- Ergodic averages of continuous functions converge uniformly over
every initial phase of a nonexpanding compact system. -/
theorem uniform_phase_averages (erg : Ergodic T μ) (motion : LipschitzWith 1 T)
    {h : X → ℝ} (hc : Continuous h) :
    TendstoUniformly (birkhoffAverage ℝ T h) (fun _ => ∫ x, h x ∂μ) atTop := by
  let I := ∫ x, h x ∂μ
  have hi : Integrable h μ := hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace h)
  have dense := μ.dense_of_ae (birkhoff_ergodic erg hi)
  have huc := CompactSpace.uniformContinuous_of_continuous hc
  have closed := isClosed_setOfPred_tendsto_birkhoffAverage (𝕜 := ℝ) motion
    huc (l := fun _ => I) continuous_const
  have all : {x | Tendsto (fun n : ℕ => birkhoffAverage ℝ T h n x) atTop (𝓝 I)} = univ := by
    rw [← closed.closure_eq]
    exact dense.closure_eq
  have point : Tendsto (birkhoffAverage ℝ T h) atTop (𝓝 (fun _ => I)) :=
    tendsto_pi_nhds.mpr (fun x => Set.eq_univ_iff_forall.mp all x)
  have eqc := (uniformEquicontinuous_birkhoffAverage ℝ motion huc).equicontinuous
  exact UniformFun.tendsto_iff_tendstoUniformly.mp
    ((eqc.tendsto_uniformFun_iff_pi atTop (fun _ => I)).mpr point)

/-- A strict integral gap for a continuous majorant of one block gives a
single scale cutoff valid at every initial phase. Only this block needs a
majorant. No exchange of an almost-everywhere and a uniform quantifier. -/
theorem uniform_phase_block_gap (erg : Ergodic T μ) (motion : LipschitzWith 1 T)
    {g : ℕ → X → ℝ} (subadd : IsSubadditiveCocycle T g)
    (nonpos : ∀ n, 1 ≤ n → ∀ x, g n x ≤ 0)
    {N : ℕ} (hN : 1 ≤ N) {h : X → ℝ} (hc : Continuous h) (major : ∀ x, g N x ≤ h x)
    {b : ℝ} (gap : (∫ x, h x ∂μ)/(N:ℝ) < b) :
    ∀ᶠ n : ℕ in atTop, ∀ x, g n x/(n:ℝ) < b := by
  let I := ∫ x, h x ∂μ
  have N0 : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have gapi : I < (N:ℝ)*b := by
    unfold I
    simpa only [mul_comm] using (div_lt_iff₀ N0).mp gap
  obtain ⟨v,hv,hvb⟩ := exists_between gapi
  have unif := Metric.tendstoUniformly_iff.mp (uniform_phase_averages erg motion hc) (v-I) (by linarith)
  have up : ∀ᶠ n : ℕ in atTop, ∀ x, birkhoffAverage ℝ T h n x < v := by
    filter_upwards [unif] with n hn x
    have e := hn x
    rw [dist_comm] at e
    change dist _ I < v-I at e
    rw [Real.dist_eq,abs_lt] at e
    linarith [e.2]
  have hm : Tendsto (fun n : ℕ => n+1-N) atTop atTop :=
    (tendsto_sub_atTop_nat N).comp (tendsto_add_atTop_nat 1)
  have rate : Tendsto (fun n : ℕ => ((n+1-N:ℕ):ℝ)*v/((N:ℝ)*n)) atTop (𝓝 (v/N)) := by
    have base : Tendsto (fun n : ℕ => birkhoffAverage ℝ (id : Unit → Unit) (fun _ => v) n ())
        atTop (𝓝 v) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop 1] with n hn
      simp [birkhoffAverage,birkhoffSum,smul_eq_mul,show (n:ℝ) ≠ 0 by exact_mod_cast (by omega : n ≠ 0)]
    simpa [birkhoffSum] using tendsto_birkhoffSum_phase hN base
  have small := rate.eventually (gt_mem_nhds (show v/(N:ℝ) < b by
    rw [div_lt_iff₀ N0]; linarith))
  filter_upwards [hm.eventually up,small,eventually_ge_atTop N] with n hn hr hnN x
  let m := n+1-N
  have n1 : 1 ≤ n := hN.trans hnN
  have n0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have m0 : (0:ℝ) < m := by exact_mod_cast (show 0 < n+1-N by omega)
  have hsum : birkhoffSum T h m x < (m:ℝ)*v := by
    have ap := hn x
    change (m:ℝ)⁻¹ * birkhoffSum T h m x < v at ap
    rw [← div_eq_inv_mul,div_lt_iff₀ m0] at ap
    linarith
  have monot : birkhoffSum T (g N) m x ≤ birkhoffSum T h m x :=
    Finset.sum_le_sum (fun j _ => major (T^[j] x))
  have prod := (subadd.mul_le_birkhoffSum nonpos hN n1 x).trans_lt (monot.trans_lt hsum)
  change (m:ℝ)*v/((N:ℝ)*n) < b at hr
  rw [div_lt_iff₀ (mul_pos N0 n0)] at hr
  rw [div_lt_iff₀ n0]
  exact lt_of_mul_lt_mul_left (a := (N:ℝ)) (by nlinarith only [prod,hr]) N0.le

#print axioms uniform_phase_averages
#print axioms uniform_phase_block_gap

end BanajiYu.Continue45
