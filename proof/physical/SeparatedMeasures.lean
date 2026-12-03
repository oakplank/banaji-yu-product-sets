import PairDimension
import FractalGeometry.Hutchinson
import FractalGeometry.AhlforsRegular
import Mathlib.Topology.Instances.CantorSet

open Set MeasureTheory Filter FractalGeometry
open scoped NNReal ENNReal Topology

namespace BanajiYu

/-- Disjoint pieces of a nontrivial attractor cannot have a common fixed point,
even outside the unit interval. -/
private theorem no_fixed_point_of_separation {n : ℕ} [Nontrivial (Fin n)]
    (S : System (Fin n)) {K : Set ℝ} {ρ : ℝ} (hK : S.IsAttractor K)
    (hsep : S.StronglySeparated K ρ) : ¬ ∃ x, ∀ i, S.map i x = x := by
  rintro ⟨x, hx⟩
  obtain ⟨i, j, hij⟩ := exists_pair_ne (Fin n)
  obtain ⟨y, hy⟩ := hK.2.1
  have hseq (k : ℕ) : x + (S.ratio i)^k*(y-x) ∈ K := by
    induction k with
    | zero => simpa using hy
    | succ k ih =>
      have hm : S.map i (x+(S.ratio i)^k*(y-x)) ∈ K := by
        rw [hK.2.2.2]
        exact mem_iUnion.mpr ⟨i, _, ih, rfl⟩
      have hfix : S.ratio i*x + S.shift i = x := hx i
      convert! hm using 1
      dsimp only [System.map]
      rw [pow_succ]
      linarith only [hfix]
  have hlim : Tendsto (fun k : ℕ => x+(S.ratio i)^k*(y-x)) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (S.ratio_pos i).le (S.ratio_lt_one i)).mul_const (y-x))
  have hxK := hK.1.isClosed.mem_of_tendsto hlim (Eventually.of_forall hseq)
  have hg := hsep.2 i j hij x hxK x hxK
  simp [hx, hsep.1.not_ge] at hg

/-- A separated system gives an actual stationary probability measure of the
required Fourier exponent. The weights and exponent belong to the same system. -/
theorem naturalMeasure_is_selfSimilarLaw {n : ℕ} [Nontrivial (Fin n)]
    (S : System (Fin n)) {s ρ : ℝ}
    (hdim : S.IsDimension s)
    (hsep : S.StronglySeparated (Hutchinson.attractorSet S) ρ) :
    SelfSimilarLaw (Hutchinson.naturalMeasure S s) := by
  let μ := Hutchinson.naturalMeasure S s
  let K := Hutchinson.attractorSet S
  have hnat : S.IsNatural K s μ := Hutchinson.isNatural_naturalMeasure S hdim
  have : IsProbabilityMeasure μ := hnat.isProbability
  let T : Similarities := {
    count := n
    slope := S.ratio
    offset := S.shift
    contracting := fun i => by rw [abs_of_pos (S.ratio_pos i)]; exact ⟨S.ratio_pos i, S.ratio_lt_one i⟩
    noCommonFixedPoint := no_fixed_point_of_separation S hnat.attractor hsep }
  let w (i : Fin n) : ℝ≥0 := (S.ratio i ^ s).toNNReal
  refine ⟨inferInstance, T, w, fun i => Real.toNNReal_pos.mpr (Real.rpow_pos_of_pos
    (S.ratio_pos i) s), ?_, ?_⟩
  · change (∑ i, w i) = 1
    apply NNReal.eq
    push_cast
    simpa [w, Real.toNNReal_of_nonneg, Real.rpow_nonneg (S.ratio_pos _).le,
      System.IsDimension] using hdim
  · change μ = ∑ i, (w i : ℝ≥0∞) • μ.map (S.map i)
    exact hnat.selfSimilar

theorem stationary_law_of_separated_system {n : ℕ} [Nontrivial (Fin n)]
    (S : System (Fin n)) {s ρ : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hdim : S.IsDimension s)
    (hsep : S.StronglySeparated (Hutchinson.attractorSet S) ρ) :
    ∃ μ : Measure ℝ, SelfSimilarLaw μ ∧ μ (Hutchinson.attractorSet S) = 1 ∧
      s ≤ lowerCorrelationDimension μ := by
  let K := Hutchinson.attractorSet S
  let μ := Hutchinson.naturalMeasure S s
  have hnat : S.IsNatural K s μ := Hutchinson.isNatural_naturalMeasure S hdim
  have : IsProbabilityMeasure μ := hnat.isProbability
  have hρ := hsep.1
  have hself := naturalMeasure_is_selfSimilarLaw S hdim hsep
  have hmass : μ K = 1 := by
    rw [← prob_compl_eq_zero_iff hnat.attractor.1.isClosed.measurableSet]
    exact hnat.support
  refine ⟨μ, hself, hmass, lowerCorrelationDimension_ge_of_ball_growth μ hs hs1
    (C := (2/ρ)^s) (Real.rpow_nonneg (by positivity) _) ?_⟩
  intro x r hr
  exact (measure_mono Metric.ball_subset_closedBall).trans
    (AhlforsRegular.measure_closedBall_le_of_isNatural hs hsep hnat x hr)

/-- The middle-thirds control has two singular inputs whose exponents exceed
one in sum, even after demanding that both figures come from one actual law. -/
theorem cantor_pair_exceeds_one :
    ∃ μ : Measure ℝ, SelfSimilarLaw μ ∧ μ (Hutchinson.attractorSet cantorSystem) = 1 ∧
      1 < lowerCorrelationDimension μ + lowerCorrelationDimension μ := by
  obtain ⟨μ, hlaw, hmass, hκ⟩ := stationary_law_of_separated_system cantorSystem
    sCantor_pos sCantor_lt_one.le cantorSystem_isDimension
    (cantorSystem_stronglySeparated (Hutchinson.attractorSet_subset_Icc _))
  refine ⟨μ, hlaw, hmass, ?_⟩
  have hh : 1 < sCantor + sCantor := by
    unfold sCantor
    rw [← add_div, one_lt_div log_three_pos, ← Real.log_mul (by norm_num) (by norm_num)]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  linarith

#print axioms stationary_law_of_separated_system
#print axioms naturalMeasure_is_selfSimilarLaw
#print axioms cantor_pair_exceeds_one

end BanajiYu
