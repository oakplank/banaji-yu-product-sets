import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology

namespace BanajiYu

private theorem compact_separated_net {A : Set ℝ} (hA : IsCompact A) {r : ℝ≥0} (hr : 0 < r) :
    ∃ F : Finset ℝ, (F : Set ℝ) ⊆ A ∧ IsSeparated r (F : Set ℝ) ∧ IsCover r A (F : Set ℝ) := by
  classical
  obtain ⟨D, _, hfin, hcov⟩ := exists_finite_isCover_of_isCompact
    (ε := r/2) (by positivity) hA
  have hpack : packingNumber r A ≠ ⊤ := by
    have h := (packingNumber_two_mul_le_externalCoveringNumber (r/2) A).trans
      hcov.externalCoveringNumber_le_encard
    rw [show 2*(r/2) = r by ring] at h
    exact ne_top_of_le_ne_top (Set.encard_ne_top_iff.mpr hfin) h
  let C := maximalSeparatedSet r A
  have hc : C.Finite := by
    rw [← encard_ne_top_iff]
    simpa [C, encard_maximalSeparatedSet hpack] using hpack
  refine ⟨hc.toFinset, ?_⟩
  simpa [Set.Finite.coe_toFinset, C] using And.intro
    (maximalSeparatedSet_subset (ε := r) (A := A))
    ⟨isSeparated_maximalSeparatedSet, isCover_maximalSeparatedSet hpack⟩

/-- Below the Hausdorff dimension, arbitrarily fine separated nets have more than
any prescribed constant times r^(-s) points at some scale. The centers are in A. -/
theorem exists_large_separated_net {A : Set ℝ} (hA : IsCompact A)
    {s : ℝ≥0} (hs : (s : ℝ≥0∞) < dimH A) (K : ℝ) {δ : ℝ≥0} (hδ : 0 < δ) :
    ∃ (r : ℝ≥0) (F : Finset ℝ), 0 < r ∧ r < δ ∧ (F : Set ℝ) ⊆ A ∧
      IsSeparated r (F : Set ℝ) ∧ K < (F.card : ℝ)*(r : ℝ)^(s : ℝ) := by
  classical
  let rad (n : ℕ) : ℝ≥0 := δ*(1/2 : ℝ≥0)^(n+1)
  have hr (n : ℕ) : 0 < rad n := mul_pos hδ (by positivity)
  have hrδ (n : ℕ) : rad n < δ := by
    change δ * _ < δ
    exact mul_lt_of_lt_one_right hδ (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))
  choose F hsub hsep hcov using fun n => compact_separated_net hA (hr n)
  by_contra! hnone
  have hcard (n : ℕ) : (F n).card * (rad n : ℝ)^(s : ℝ) ≤ K :=
    hnone (rad n) (F n) (hr n) (hrδ n) (hsub n) (hsep n)
  have ht : Tendsto (fun n : ℕ => ((2*(rad n) : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 0) := by
    have h := (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1/2) (by norm_num)).comp
      (Filter.tendsto_add_atTop_nat 1)
    simpa [rad, Function.comp_def] using (ENNReal.continuous_coe.tendsto _).comp
      ((h.const_mul δ).const_mul 2)
  let balls (n : ℕ) (i : F n) := Metric.closedEBall (i : ℝ) (rad n)
  have hm := Measure.hausdorffMeasure_le_liminf_sum (s : ℝ) A _ ht balls
    (Eventually.of_forall fun n i => by simpa [balls] using
      (Metric.ediam_closedEBall_le (x := (i : ℝ)) (r := (rad n : ℝ≥0∞))))
    (Eventually.of_forall fun n => by
      simpa [balls, iUnion_subtype] using isCover_iff_subset_iUnion_closedEBall.mp (hcov n))
  have hcost (n : ℕ) : (∑ i : F n, Metric.ediam (balls n i) ^ (s : ℝ)) ≤
      ENNReal.ofReal ((2:ℝ)^(s : ℝ)*K) := by
    calc
      _ ≤ ∑ _i : F n, ((2 : ℝ≥0∞)*(rad n : ℝ≥0∞))^(s : ℝ) := by
        exact Finset.sum_le_sum fun i _ => ENNReal.rpow_le_rpow
          (Metric.ediam_closedEBall_le (x := (i : ℝ)) (r := (rad n : ℝ≥0∞))) s.coe_nonneg
      _ = ENNReal.ofReal ((2:ℝ)^(s : ℝ) * ((F n).card * (rad n : ℝ)^(s : ℝ))) := by
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _),
          ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_rpow_of_nonneg (by norm_num : (0:ℝ) ≤ 2) s.coe_nonneg,
          ← ENNReal.ofReal_rpow_of_nonneg (rad n).coe_nonneg s.coe_nonneg]
        simp [ENNReal.mul_rpow_of_nonneg, s.coe_nonneg, nsmul_eq_mul, mul_left_comm]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hcard n) (by positivity))
  have hh := hm.trans (liminf_le_liminf (Eventually.of_forall hcost))
  rw [hausdorffMeasure_of_lt_dimH hs, liminf_const] at hh
  exact ENNReal.ofReal_ne_top (top_unique hh)

#print axioms exists_large_separated_net

end BanajiYu
