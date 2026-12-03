import StableWindows
import TangentOccupancy

/-! From a dyadic sum of squared masses to two-copy windows at every center.
The estimate needs no assumption on the support. -/

open Set Filter MeasureTheory
open scoped BigOperators ENNReal Topology

namespace BanajiYu.Continue45

private lemma floor_cell (x : ℝ) {r : ℝ} (hr : 0 < r) : x ∈ gridCell r ⌊x/r⌋ := by
  exact ⟨(le_div_iff₀ hr).mp (Int.floor_le _),(div_lt_iff₀ hr).mp (Int.lt_floor_add_one _)⟩

private lemma pairs_covered (t : ℝ) {r : ℝ} (hr : 0 < r) :
    (fun z : ℝ × ℝ => z.1-z.2) ⁻¹' window t r ⊆
      ⋃ s ∈ Finset.Icc (-2:ℤ) 2, ⋃ j : ℤ,
        gridCell r j ×ˢ gridCell r (j-⌊t/r⌋-s) := by
  rintro ⟨x,y⟩ hz
  change |x-y-t| ≤ r at hz
  obtain ⟨hlo,hhi⟩ := abs_le.mp hz
  let j := ⌊x/r⌋
  let l := ⌊y/r⌋
  let m := ⌊t/r⌋
  have hx : (j:ℝ) ≤ x/r ∧ x/r < j+1 := ⟨Int.floor_le _,Int.lt_floor_add_one _⟩
  have hy : (l:ℝ) ≤ y/r ∧ y/r < l+1 := ⟨Int.floor_le _,Int.lt_floor_add_one _⟩
  have ht : (m:ℝ) ≤ t/r ∧ t/r < m+1 := ⟨Int.floor_le _,Int.lt_floor_add_one _⟩
  have hl : -1 ≤ x/r-y/r-t/r := by
    rw [← sub_div,← sub_div,le_div_iff₀ hr]
    linarith
  have hu : x/r-y/r-t/r ≤ 1 := by
    rw [← sub_div,← sub_div,div_le_iff₀ hr]
    linarith
  have low : (-3 : ℤ) < j-l-m := by
    exact_mod_cast (show (-3:ℝ) < (j:ℝ)-l-m by linarith)
  have high : j-l-m < (3:ℤ) := by
    exact_mod_cast (show (j:ℝ)-l-m < (3:ℝ) by linarith)
  apply mem_iUnion₂.mpr
  refine ⟨j-l-m,Finset.mem_Icc.mpr (by omega),mem_iUnion.mpr ⟨j,floor_cell x hr,?_⟩⟩
  change y ∈ gridCell r (j-m-(j-l-m))
  simpa only [show j-m-(j-l-m) = l by omega] using floor_cell y hr

private lemma shifted_mass {r C : ℝ} (μ : Measure ℝ) [IsFiniteMeasure μ]
    (sq : ∀ I : Finset ℤ, ∑ k ∈ I, (μ.real (gridCell r k))^2 ≤ C) (d : ℤ) :
    ∑' j : ℤ, μ (gridCell r j) * μ (gridCell r (j-d)) ≤ ENNReal.ofReal C := by
  classical
  let p := fun j => μ.real (gridCell r j)
  have p0 (j : ℤ) : 0 ≤ p j := ENNReal.toReal_nonneg
  have ep (j : ℤ) : μ (gridCell r j) = ENNReal.ofReal (p j) :=
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  apply ENNReal.summable.tsum_le_of_sum_le
  intro I
  have a : ∑ j ∈ I, p j^2 ≤ C := sq _
  have b : ∑ j ∈ I, p (j-d)^2 ≤ C := by
    have h := sq (I.image (fun j => j-d))
    rw [Finset.sum_image (by intro j _ l _ he; change j-d = l-d at he; omega)] at h
    exact h
  have both : ∑ j ∈ I, 2*(p j*p (j-d)) ≤ ∑ j ∈ I, (p j^2+p (j-d)^2) :=
    Finset.sum_le_sum fun j _ => by nlinarith only [sq_nonneg (p j-p (j-d))]
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at both
  calc
    _ = ENNReal.ofReal (∑ j ∈ I, p j*p (j-d)) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (p0 j) (p0 _))]
      apply Finset.sum_congr rfl
      intro i _
      rw [ep i,ep (i-d),ENNReal.ofReal_mul (p0 i)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)

/-- All translates of a window of radius one grid width cost at most five
times the sum of squared cell masses. -/
theorem difference_window_of_grid {r C : ℝ} (hr : 0 < r)
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (sq : ∀ I : Finset ℤ, ∑ k ∈ I, (μ.real (gridCell r k))^2 ≤ C) (t : ℝ) :
    differenceLaw μ (window t r) ≤ ENNReal.ofReal (5*C) := by
  rw [differenceLaw,Measure.map_apply (by fun_prop) (window_meas t r)]
  let S := Finset.Icc (-2:ℤ) 2
  let E := fun (s j : ℤ) => gridCell r j ×ˢ gridCell r (j-⌊t/r⌋-s)
  calc
    _ ≤ (μ.prod μ) (⋃ s ∈ S, ⋃ j, E s j) := measure_mono (pairs_covered t hr)
    _ ≤ ∑ s ∈ S, (μ.prod μ) (⋃ j, E s j) := measure_biUnion_finset_le _ _
    _ ≤ ∑ s ∈ S, ∑' j, (μ.prod μ) (E s j) :=
      Finset.sum_le_sum fun s _ => measure_iUnion_le _
    _ ≤ ∑ _s ∈ S, ENNReal.ofReal C := by
      apply Finset.sum_le_sum
      intro s _
      simp only [E,Measure.prod_prod,show ∀ j : ℤ, j-⌊t/r⌋-s = j-(⌊t/r⌋+s) by omega]
      exact shifted_mass μ sq _
    _ = _ := by
      simp [S, show (Finset.Icc (-2:ℤ) 2).card = 5 by decide,
        ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 5)]

/-- Specialization to the old fixed-theorem API, including shifts of the
difference window. The premise is still the external fixed-system theorem. -/
theorem fixed_Lq_gives_fifths_windows (fixed : FractalGeometry.ShmerkinLqDimension.{0}) :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin 3 => fifthsAxis.μ), ∀ α : ℝ, α < 1 →
      ∀ᶠ m : ℕ in atTop, ∀ t : ℝ,
        differenceLaw (projectedLaw x) (window t ((2:ℝ)^m)⁻¹) ≤
          ENNReal.ofReal (5*(2:ℝ)^(-((m:ℝ)*α))) := by
  filter_upwards [fixed_Lq_gives_fifths_dyadic fixed] with x hx
  intro α hα
  filter_upwards [hx α hα] with m hm
  intro t
  apply difference_window_of_grid (by positivity)
  intro I
  simpa only [gridCell, ← div_eq_mul_inv,Real.rpow_two] using hm I

#print axioms difference_window_of_grid
#check fixed_Lq_gives_fifths_windows
#print axioms fixed_Lq_gives_fifths_windows

end BanajiYu.Continue45
