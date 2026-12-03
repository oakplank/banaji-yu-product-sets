import NativeMapCompat
import FixedProjection
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Stability of collision estimates for block decompositions. The phase space
may be arbitrary. Only its common transition after the chosen block is used. -/

open Set Filter MeasureTheory
open scoped BigOperators ENNReal Topology

namespace BanajiYu.Continue45

noncomputable def differenceLaw (μ : Measure ℝ) : Measure ℝ :=
  (μ.prod μ).map (fun z : ℝ × ℝ => z.1-z.2)

instance (μ : Measure ℝ) [IsProbabilityMeasure μ] : IsProbabilityMeasure (differenceLaw μ) :=
  Measure.isProbabilityMeasure_map (by fun_prop : AEMeasurable (fun z : ℝ × ℝ => z.1-z.2) _)

/-- Independent draws have independent prefix labels. Subtracting the two
draws keeps the tail scaling and subtracts their translations. -/
theorem differenceLaw_block {J : Type*} [Fintype J] (μ ν : Measure ℝ)
    [IsProbabilityMeasure ν] (p : J → ℝ≥0∞) (d : J → ℝ) (b : ℝ)
    (h : μ = ∑ j, p j • ν.map (fun z => b*z+d j)) :
    differenceLaw μ = ∑ z : J × J, (p z.1*p z.2) •
      (differenceLaw ν).map (fun y => b*y+(d z.1-d z.2)) := by
  let A (j : J) := fun z : ℝ => b*z+d j
  have hA (j : J) : Measurable (A j) := by dsimp [A]; fun_prop
  let f := fun z : ℝ × ℝ => z.1-z.2
  have hf : Measurable f := by dsimp [f]; fun_prop
  have h' : μ = Measure.sum (fun j => p j • ν.map (A j)) := h.trans (Measure.sum_fintype _).symm
  change (μ.prod μ).map f = _
  rw [h',Measure.prod_sum,Measure.sum_fintype,Measure.map_finset_sum' hf.aemeasurable]
  apply Finset.sum_congr rfl
  intro j _
  rw [Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,Measure.map_smul _ hf.aemeasurable,
    Measure.map_prod_map _ _ (hA _) (hA _),Measure.map_map hf ((hA _).prodMap (hA _))]
  unfold differenceLaw
  rw [Measure.map_map (by fun_prop) hf]
  congr 2
  funext z
  dsimp [f,A]
  ring

/-- Real closed windows centered at any prescribed output difference. -/
def window (t r : ℝ) : Set ℝ := {z | |z-t| ≤ r}

lemma window_meas (t r : ℝ) : MeasurableSet (window t r) :=
  (isClosed_le (by fun_prop : Continuous (fun z : ℝ => |z-t|)) continuous_const).measurableSet

/-- One finite block of a scalar probability model. The finite alphabet can
change with the clock phase. Difference laws use ordered pairs of labels. -/
structure BlockFamily (Θ : Type*) (J : Θ → Type*) [∀ θ, Fintype (J θ)] (b : ℝ) (T : Θ → Θ)
    (p : (θ : Θ) → J θ → ℝ≥0∞) where
  law : Θ → Measure ℝ
  prob : ∀ θ, IsProbabilityMeasure (law θ)
  shift : (θ : Θ) → J θ → ℝ
  split : ∀ θ, law θ = ∑ j, p θ j • (law (T θ)).map (fun y => b*y+shift θ j)

attribute [instance] BlockFamily.prob

private lemma BlockFamily.window_eq {Θ : Type*} {J : Θ → Type*} [∀ θ, Fintype (J θ)] {b : ℝ}
    {T : Θ → Θ} {p : (θ : Θ) → J θ → ℝ≥0∞} (A : BlockFamily Θ J b T p) (θ : Θ) (t r : ℝ) :
    A.law θ (window t r) = ∑ j, p θ j *
      A.law (T θ) ((fun y => b*y+A.shift θ j) ⁻¹' window t r) := by
  conv_lhs => rw [A.split θ]
  simp only [Measure.finsetSum_apply,Measure.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Measure.map_apply (by fun_prop) (window_meas t r)]

/-- A reference estimate at one fixed scale gives estimates on every smaller
block scale in a perturbed model. Both models have the same phase transition
and prefix weights. There is no separation assumption on the perturbed model. -/
theorem stable_block_windows {Θ : Type*} {J : Θ → Type*} [∀ θ, Fintype (J θ)] {b H : ℝ} {q : ℝ≥0∞}
    {T : Θ → Θ} {p : (θ : Θ) → J θ → ℝ≥0∞} (A B : BlockFamily Θ J b T p)
    (hb : 0 < b) (hb1 : b ≤ 1)
    (boundedA : ∀ θ, ∀ᵐ y ∂A.law θ, |y| ≤ H)
    (boundedB : ∀ θ, ∀ᵐ y ∂B.law θ, |y| ≤ H)
    (near : ∀ θ j, |B.shift θ j-A.shift θ j| ≤ b)
    (refBound : ∀ θ t, A.law θ (window t ((2*H+2)*b)) ≤ q) :
    ∀ k θ t, B.law θ (window t (b^k)) ≤ q^k := by
  classical
  intro k
  induction k with
  | zero =>
    intro θ t
    simpa using (prob_le_one (μ := B.law θ) (s := window t 1))
  | succ k ih =>
    intro θ t
    let keep (j : J θ) := |B.shift θ j-t| ≤ (H+1)*b
    let S := Finset.univ.filter keep
    have kept (j : J θ) (hj : j ∈ S) : keep j := (Finset.mem_filter.mp hj).2
    have refOne (j : J θ) (hj : j ∈ S) : A.law (T θ)
        ((fun y => b*y+A.shift θ j) ⁻¹' window t ((2*H+2)*b)) = 1 := by
      have hm : Measurable (fun y : ℝ => b*y+A.shift θ j) := by fun_prop
      apply (mem_ae_iff_prob_eq_one (hm (window_meas _ _))).mp
      filter_upwards [boundedA (T θ)] with y hy
      change |b*y+A.shift θ j-t| ≤ _
      have h1 : |b*y| ≤ b*H := by rw [abs_mul,abs_of_pos hb]; gcongr
      have h2 : |A.shift θ j-B.shift θ j| ≤ b := by simpa only [abs_sub_comm] using near θ j
      have h3 : |B.shift θ j-t| ≤ (H+1)*b := kept j hj
      calc
        _ = |(b*y+(A.shift θ j-B.shift θ j))+(B.shift θ j-t)| := by congr 1; ring
        _ ≤ |b*y|+|A.shift θ j-B.shift θ j|+|B.shift θ j-t| :=
          (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
        _ ≤ _ := by linarith
    have weights : ∑ j ∈ S, p θ j ≤ q := by
      calc
        _ = ∑ j ∈ S, p θ j * A.law (T θ)
            ((fun y => b*y+A.shift θ j) ⁻¹' window t ((2*H+2)*b)) := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [refOne j hj,mul_one]
        _ ≤ ∑ j, _ := Finset.sum_le_univ_sum_of_nonneg (fun _ => bot_le)
        _ = _ := (A.window_eq θ t _).symm
        _ ≤ q := refBound θ t
    have rad : b^(k+1) ≤ b := by
      rw [pow_succ]
      exact mul_le_of_le_one_left hb.le (pow_le_one₀ hb.le hb1)
    have outside (j : J θ) (hj : j ∉ S) : B.law (T θ)
        ((fun y => b*y+B.shift θ j) ⁻¹' window t (b^(k+1))) = 0 := by
      apply measure_mono_null_ae (t := (∅ : Set ℝ)) _ measure_empty
      filter_upwards [boundedB (T θ)] with y hy hmem
      change |b*y+B.shift θ j-t| ≤ _ at hmem
      apply (hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩)).elim
      change |B.shift θ j-t| ≤ _
      have h1 : |b*y| ≤ b*H := by rw [abs_mul,abs_of_pos hb]; gcongr
      have ht : |B.shift θ j-t| ≤ |b*y+B.shift θ j-t|+|b*y| := by
        calc |B.shift θ j-t| = |(b*y+B.shift θ j-t)-b*y| := by congr 1; ring
             _ ≤ _ := by simpa only [sub_zero,zero_sub,abs_neg] using
                         abs_sub_le (b*y+B.shift θ j-t) 0 (b*y)
      linarith
    have inside (j : J θ) : B.law (T θ)
        ((fun y => b*y+B.shift θ j) ⁻¹' window t (b^(k+1))) ≤ q^k := by
      refine (measure_mono (t := window ((t-B.shift θ j)/b) (b^k)) ?_).trans (ih _ _)
      intro y hy
      change |b*y+B.shift θ j-t| ≤ _ at hy
      change |y-(t-B.shift θ j)/b| ≤ _
      have ident : y-(t-B.shift θ j)/b = (b*y+B.shift θ j-t)/b := by field_simp; ring
      rw [ident,abs_div,abs_of_pos hb,div_le_iff₀ hb]
      simpa only [pow_succ] using hy
    rw [B.window_eq]
    calc
      _ = ∑ j ∈ S, p θ j * B.law (T θ)
          ((fun y => b*y+B.shift θ j) ⁻¹' window t (b^(k+1))) := by
          symm
          exact Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => by rw [outside j hj,mul_zero])
      _ ≤ ∑ j ∈ S, p θ j * q^k :=
        Finset.sum_le_sum fun j _ => mul_le_mul_right (inside j) _
      _ = (∑ j ∈ S, p θ j) * q^k := (Finset.sum_mul ..).symm
      _ ≤ q^(k+1) := by rw [pow_succ']; exact mul_le_mul_left weights _

/-- The estimate at all radii, with the constant explicit. Applying this to
the two-copy difference law gives the translated small-ball bound. -/
theorem stable_all_windows {Θ : Type*} {J : Θ → Type*} [∀ θ, Fintype (J θ)] {b H s : ℝ}
    {T : Θ → Θ} {p : (θ : Θ) → J θ → ℝ≥0∞} (A B : BlockFamily Θ J b T p)
    (hb : 0 < b) (hb1 : b < 1) (hs : 0 ≤ s)
    (boundedA : ∀ θ, ∀ᵐ y ∂A.law θ, |y| ≤ H)
    (boundedB : ∀ θ, ∀ᵐ y ∂B.law θ, |y| ≤ H)
    (near : ∀ θ j, |B.shift θ j-A.shift θ j| ≤ b)
    (refBound : ∀ θ t, A.law θ (window t ((2*H+2)*b)) ≤ ENNReal.ofReal (b^s)) :
    ∀ θ t u, 0 < u → u ≤ 1 → B.law θ (window t u) ≤ ENNReal.ofReal ((u/b)^s) := by
  intro θ t u hu hu1
  obtain ⟨k,hlo,hhi⟩ := exists_nat_pow_near_of_lt_one hu hu1 hb hb1
  have h := stable_block_windows A B hb hb1.le boundedA boundedB near refBound k θ t
  calc
    _ ≤ B.law θ (window t (b^k)) := measure_mono fun _ hz => hz.trans hhi
    _ ≤ _ := h
    _ = ENNReal.ofReal ((b^k)^s) := by
      rw [← ENNReal.ofReal_pow (Real.rpow_nonneg hb.le _), Real.rpow_pow_comm hb.le]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      exact Real.rpow_le_rpow (pow_nonneg hb.le k)
        ((le_div_iff₀ hb).mpr (by simpa [pow_succ] using hlo.le)) hs

/-- This identity uses the actual infinite projected law of the fifths model. -/
theorem fifths_difference_split (x : Fin 3 → ℝ) :
    differenceLaw (projectedLaw x) = ∑ j : Label × Label,
      (ENNReal.ofReal (1/128:ℝ)*ENNReal.ofReal (1/128:ℝ)) •
      (differenceLaw (projectedLaw x)).map (fun y => (1/125)*y + (digit x j.1-digit x j.2)) :=
  differenceLaw_block (J := Label) (projectedLaw x) (projectedLaw x)
    (fun _ => ENNReal.ofReal (1/128 : ℝ)) (digit x) (1/125) (projected_stationary x)

#print axioms differenceLaw_block
#print axioms stable_block_windows
#print axioms stable_all_windows
#print axioms fifths_difference_split

end BanajiYu.Continue45
