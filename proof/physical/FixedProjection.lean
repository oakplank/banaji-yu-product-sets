import NativeMapCompat
import FifthsClock
import FractalGeometry.Entropy.Lq.Statement

/-! The hard example supplies the exact inputs of the existing fixed-system API.
The final inequality here takes its published Lq theorem as an explicit premise. -/

open Set Filter MeasureTheory FractalGeometry
open scoped ENNReal NNReal Topology

namespace BanajiYu.Continue45

private lemma word_product (u : List Label) :
    (u.map (fun _ => (1/125:ℝ))).prod = (1/125:ℝ)^u.length := by
  induction u with
  | nil => simp
  | cons j u _ => simp [pow_succ',List.map_cons]

private lemma stopped_of_api {m : ℕ} {u : List Label}
    (h : ShmerkinStopping (fun _ => (1/125:ℝ)) m u) : stopped m u.length := by
  have eq : (2:ℝ)^(-(m:ℝ)) = (1/2:ℝ)^m := by
    rw [Real.rpow_neg (by norm_num),Real.rpow_natCast,one_div,inv_pow]
  obtain ⟨hn,ha,hb⟩ := h
  rw [word_product,abs_of_nonneg (by positivity),eq] at ha hb
  exact ⟨fun e => hn (List.length_eq_zero_iff.mp e),ha,by simpa using hb⟩

private lemma api_word (x : Fin 3 → ℝ) (u : List Label) :
    simWord (fun _ => (1/125:ℝ)) (digit x) u 0 = scalar x u := by
  induction u with
  | nil => rfl
  | cons j u ih =>
    change (1/125:ℝ)*simWord (fun _ => (1/125:ℝ)) (digit x) u 0 + digit x j =
      (1/125:ℝ)*scalar x u + digit x j
    rw [ih]

theorem fifths_fixed_esc :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin 3 => fifthsAxis.μ),
      ShmerkinExpSeparation (fun _ : Label => (1/125:ℝ)) (digit x) := by
  obtain ⟨R,hR,h⟩ := fifths_thick_dyadic_separation
  filter_upwards [h] with x hx
  refine ⟨R,by exact_mod_cast hR,Filter.Eventually.frequently ?_⟩
  filter_upwards [hx] with m hm
  intro u w hne hu hw he
  rw [word_product,word_product] at he
  simpa only [api_word] using hm u w hne (stopped_of_api hu) (stopped_of_api hw) he

/-- This system only constructs uniform Bernoulli labels; its shift is immaterial. -/
private noncomputable def labels : System Label where
  ratio := fun _ => 1/128
  shift := fun _ => 0
  ratio_pos := by intro; norm_num
  ratio_lt_one := by intro; norm_num
  mapsTo := by intro i x hx; constructor <;> linarith [hx.1,hx.2]

private theorem weights : labels.IsDimension 1 := by
  change (∑ _ : Label, (1/128:ℝ)^(1:ℝ)) = 1
  simp [thick_alphabet_above_threshold.1]

/-- Output of an infinite sequence of independent seven-bit labels. -/
noncomputable def projectedSeries (x : Fin 3 → ℝ) (ω : ℕ → Label) : ℝ :=
  ∑' n : ℕ, (1/125:ℝ)^n * digit x (ω n)

private lemma conv (x : Fin 3 → ℝ) (ω : ℕ → Label) :
    Summable (fun n : ℕ => (1/125:ℝ)^n * digit x (ω n)) := by
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun k => |digit x k|) Finset.univ_nonempty
  apply Summable.of_norm_bounded ((summable_geometric_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/125) (by norm_num : (1/125:ℝ) < 1)).mul_right |digit x j|)
  intro n
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ (1/125:ℝ)^n)]
  exact mul_le_mul_of_nonneg_left (hj (ω n) (Finset.mem_univ _)) (by positivity)

private lemma series_measurable (x : Fin 3 → ℝ) : Measurable (projectedSeries x) := by
  apply Measurable.tsum
  intro n
  exact measurable_const.mul ((measurable_of_countable (digit x)).comp (measurable_pi_apply n))

private lemma peel (x : Fin 3 → ℝ) (j : Label) (ω : ℕ → Label) :
    projectedSeries x (Hutchinson.cons j ω) = (1/125)*projectedSeries x ω+digit x j := by
  unfold projectedSeries
  rw [(conv x (Hutchinson.cons j ω)).tsum_eq_zero_add,← tsum_mul_left]
  simp only [pow_zero,one_mul,pow_succ',Hutchinson.cons,mul_assoc,add_comm]

noncomputable def projectedLaw (x : Fin 3 → ℝ) :=
  (Hutchinson.codeLaw labels 1).map (projectedSeries x)

instance (x : Fin 3 → ℝ) : IsProbabilityMeasure (projectedLaw x) := by
  have := Hutchinson.isProbabilityMeasure_codeLaw labels weights
  exact Measure.isProbabilityMeasure_map (series_measurable x).aemeasurable

theorem projected_stationary (x : Fin 3 → ℝ) :
    projectedLaw x = ∑ j : Label, ENNReal.ofReal (1/128:ℝ) •
      (projectedLaw x).map (fun y : ℝ => (1/125)*y+digit x j) := by
  have hm := series_measurable x
  unfold projectedLaw
  conv_lhs => rw [Hutchinson.codeLaw_eq_sum labels weights,Measure.map_finset_sum' hm.aemeasurable]
  apply Finset.sum_congr rfl
  intro j _
  rw [Measure.map_smul _ hm.aemeasurable,Measure.map_map hm (Hutchinson.measurable_cons _),
    Measure.map_map (by fun_prop) hm]
  have hw : labels.ratio j ^ (1:ℝ) = (1/128:ℝ) := by simp [labels]
  rw [hw]
  congr 2
  funext ω
  exact peel x j ω

/-- Conditional on the upstream fixed theorem, the actual infinite thick law has
the required dyadic bound for every alpha < 1 at almost every physical point. -/
theorem fixed_Lq_gives_fifths_dyadic (fixed : ShmerkinLqDimension.{0}) :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin 3 => fifthsAxis.μ), ∀ α : ℝ, α < 1 →
      ∀ᶠ m : ℕ in atTop, ∀ S : Finset ℤ,
      ∑ k ∈ S, ((projectedLaw x).real (Ico ((k:ℝ)/2^m) ((k+1:ℝ)/2^m)))^(2:ℝ) ≤
        (2:ℝ)^(-((m:ℝ)*α)) := by
  filter_upwards [fifths_fixed_esc] with x hx
  intro α hα
  have sumw : ∑ _ : Label, (1/128:ℝ) = 1 := by
    simp [thick_alphabet_above_threshold.1]
  have r := fixed (fun _ : Label => (1/125:ℝ)) (digit x) (fun _ => (1/128:ℝ))
    (by intro; norm_num) (by intro; norm_num) (by intro; norm_num) sumw hx (projectedLaw x)
    (projected_stationary x) 2 (by norm_num) α hα (fifths_thick_pressure hα.le)
  simpa only [show (2:ℝ)-1 = 1 by norm_num,one_mul] using r

#print axioms fifths_fixed_esc
#print axioms projected_stationary
#check fixed_Lq_gives_fifths_dyadic
#print axioms fixed_Lq_gives_fifths_dyadic

end BanajiYu.Continue45
