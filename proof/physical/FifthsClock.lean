import NativeMapCompat
import FifthsIntervals
import PhysicalSeparation

/-! The common clock and the seven free digits of the thin base-five triple. -/

open Set Filter MeasureTheory FractalGeometry
open scoped ENNReal NNReal Topology

namespace BanajiYu.Continue45
open BanajiYu.Review45

private noncomputable def dimension := Real.log 2 / Real.log 5
private noncomputable def ν := Hutchinson.naturalMeasure fifthsSystem dimension
private noncomputable def φ (y : ℝ) := (1/4)*y + 1

private lemma continuous_φ : Continuous φ := by unfold φ; fun_prop

private lemma ratio_weight (i : Fin 2) : (fifthsSystem.ratio i)^dimension = (2:ℝ)⁻¹ := by
  change (1/5:ℝ)^dimension = _
  rw [one_div,Real.inv_rpow (by norm_num)]
  congr 1
  rw [dimension,Real.rpow_def_of_pos (by norm_num)]
  have h : Real.log 5 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ) < 5)).ne'
  rw [show Real.log 5 * (Real.log 2 / Real.log 5) = Real.log 2 by field_simp,
    Real.exp_log (by norm_num)]

private lemma natural : fifthsSystem.IsNatural unitFifths dimension ν := by
  apply Hutchinson.isNatural_naturalMeasure
  change ∑ i : Fin 2, fifthsSystem.ratio i^dimension = 1
  simp [ratio_weight]

private noncomputable def offset (j : Fin 2) : ℝ := if j = 0 then 4/5 else 1

private lemma fifths_disjoint (i j : Fin 2) (h : i ≠ j) :
    Disjoint ((fun x : ℝ => 1/5*x+offset i) '' Icc 1 (5/4))
      ((fun x : ℝ => 1/5*x+offset j) '' Icc 1 (5/4)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
  rcases (by omega : (i=0 ∧ j=1) ∨ (i=1 ∧ j=0)) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    norm_num [offset] at e <;> linarith [hx.1,hx.2,hy.1,hy.2]

noncomputable abbrev fifthsAxis : Axis where
  N := 2
  many := le_rfl
  ρ := 1/5
  pos := by norm_num
  small := by norm_num
  b := offset
  lo := 1
  hi := 5/4
  away := by norm_num
  wide := by norm_num
  maps := by
    intro i x hx
    fin_cases i <;> constructor <;> norm_num [offset] <;> linarith [hx.1,hx.2]
  disj := fifths_disjoint
  μ := ν.map φ
  prob := by
    have := natural.isProbability
    exact Measure.isProbabilityMeasure_map continuous_φ.measurable.aemeasurable
  mass := by
    have := natural.isProbability
    rw [Measure.map_apply continuous_φ.measurable measurableSet_Icc]
    have hU : ν (Icc (0:ℝ) 1) = 1 :=
      (prob_compl_eq_zero_iff measurableSet_Icc).mp natural.support_Icc
    apply le_antisymm prob_le_one
    rw [← hU]
    apply measure_mono
    intro x hx
    constructor <;> dsimp [φ] <;> linarith [hx.1,hx.2]
  stationary := by
    have hm : Measurable φ := continuous_φ.measurable
    conv_lhs => rw [natural.selfSimilar,Measure.map_finset_sum' hm.aemeasurable]
    apply Finset.sum_congr rfl
    intro i _
    rw [Measure.map_smul _ hm.aemeasurable,Measure.map_map hm (fifthsSystem.measurable_map i),
      Measure.map_map (by fun_prop) hm,ratio_weight,ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
    congr 2
    funext x
    change φ (fifthsSystem.map i x) = 1/5*(φ x)+offset i
    rw [fifthsSystem_map]
    fin_cases i <;> norm_num [φ,offset] <;> ring

theorem fifthsAxis_mass : fifthsAxis.μ fifths = 1 := by
  have := natural.isProbability
  have hK : ν unitFifths = 1 :=
    (prob_compl_eq_zero_iff (Hutchinson.measurableSet_attractorSet fifthsSystem)).mp natural.support
  change ν.map φ (φ '' unitFifths) = 1
  rw [Measure.map_apply continuous_φ.measurable
    ((Hutchinson.isCompact_attractorSet fifthsSystem).image continuous_φ).isClosed.measurableSet]
  exact le_antisymm prob_le_one (hK ▸ measure_mono (subset_preimage_image φ _))

private theorem physical_fifths_separation :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ᵐ x ∂Measure.pi (fun _ : Fin 3 => fifthsAxis.μ),
      ∀ᶠ n : ℕ in atTop, ∀ u w : Fin 3 → List (Fin 2), (∀ i, (u i).length = 3*n) →
      (∀ i, (w i).length = 3*n) → u ≠ w →
      r^n ≤ |∑ i, (fifthsAxis.word (u i) 0-fifthsAxis.word (w i) 0)*(x i)⁻¹| := by
  have result := ae_physical_word_separation (Measure.dirac ()) (k := 2) (fun _ => fifthsAxis) 3
    (fun n _ _ => 3*n) (fun _ _ => 1) (fun _ _ => measurable_const) (fun _ => measurable_const)
    (fun _ _ _ _ => le_rfl) (fun _ _ => le_rfl)
  obtain ⟨r,hr,hr1,sep⟩ := result
  have trans : MeasurePreserving (fun x : Fin 3 → ℝ => fun i => (x i)⁻¹)
      (Measure.pi fun _ => fifthsAxis.μ) (Measure.pi fun _ => fifthsAxis.gradient) := by
    apply measurePreserving_pi
    exact fun _ => ⟨by fun_prop,rfl⟩
  refine ⟨r,hr,hr1,?_⟩
  filter_upwards [trans.quasiMeasurePreserving.ae sep] with x hx
  have h := hx.exists.choose_spec
  simpa only [one_mul] using h

/-- One thick block. The first symbol of the first two coordinates is fixed at zero.
There are two free bits in each of those coordinates and three in the last. -/
abbrev Label := Fin 7 → Fin 2

def block (j : Label) : Fin 3 → List (Fin 2) :=
  ![[0,j 0,j 1], [0,j 2,j 3], [j 4,j 5,j 6]]

private lemma block_length (j : Label) (i : Fin 3) : (block j i).length = 3 := by
  fin_cases i <;> rfl

private lemma block_injective {j j' : Label} (h : ∀ i, block j i = block j' i) : j = j' := by
  have h0 : [0,j 0,j 1] = [0,j' 0,j' 1] := h 0
  have h1 : [0,j 2,j 3] = [0,j' 2,j' 3] := h 1
  have h2 : [j 4,j 5,j 6] = [j' 4,j' 5,j' 6] := h 2
  simp only [List.cons.injEq,and_true,true_and] at h0 h1 h2
  funext k
  fin_cases k <;> tauto

def letters (u : List Label) (i : Fin 3) : List (Fin 2) := u.flatMap (fun j => block j i)

private lemma letters_length (u : List Label) (i : Fin 3) : (letters u i).length = 3*u.length := by
  induction u with
  | nil => rfl
  | cons j u ih =>
    change (block j i ++ letters u i).length = _
    rw [List.length_append,block_length,ih,List.length_cons]; omega

private lemma letters_injective (u w : List Label) (h : ∀ i, letters u i = letters w i) : u = w := by
  induction u generalizing w with
  | nil =>
    have hlen := congrArg List.length (h 0)
    rw [letters_length,letters_length] at hlen
    have : w.length = 0 := by simpa using hlen.symm
    exact (List.length_eq_zero_iff.mp this).symm
  | cons j u ih =>
    cases w with
    | nil =>
      have hlen := congrArg List.length (h 0)
      rw [letters_length,letters_length,List.length_cons,List.length_nil] at hlen
      omega
    | cons l w =>
      have eqs (i) : block j i = block l i ∧ letters u i = letters w i := by
        have he : block j i ++ letters u i = block l i ++ letters w i := h i
        have first := congrArg (List.take 3) he
        have last := congrArg (List.drop 3) he
        rw [← block_length j i,List.take_left,block_length j i,← block_length l i,List.take_left] at first
        rw [← block_length j i,List.drop_left,block_length j i,← block_length l i,List.drop_left] at last
        exact ⟨first,last⟩
      rw [block_injective (fun i => (eqs i).1),ih w (fun i => (eqs i).2)]

/-- The scalar model seen by the hard triple, at a physical point x. -/
noncomputable def digit (x : Fin 3 → ℝ) (j : Label) :=
  ∑ i, fifthsAxis.word (block j i) 0*(x i)⁻¹

noncomputable def scalar (x : Fin 3 → ℝ) : List Label → ℝ
  | [] => 0
  | j::u => (1/125)*scalar x u+digit x j

private lemma word_append (A : Axis) (u v : List (Fin A.N)) (z : ℝ) :
    A.word (u++v) z = A.word u (A.word v z) := by
  induction u with
  | nil => rfl
  | cons j u ih => simp [Axis.word,ih]

theorem scalar_eq_projection (x : Fin 3 → ℝ) (u : List Label) :
    scalar x u = ∑ i, fifthsAxis.word (letters u i) 0*(x i)⁻¹ := by
  induction u with
  | nil => simp [scalar,letters,Axis.word]
  | cons j u ih =>
    rw [scalar,ih,digit,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change _ = fifthsAxis.word (block j i ++ letters u i) 0 * (x i)⁻¹
    rw [word_append]
    have he := fifthsAxis.word_sub (block j i) (fifthsAxis.word (letters u i) 0) 0
    rw [block_length] at he
    change _ = (1/5:ℝ)^3 * _ at he
    linear_combination -(x i)⁻¹ * he

theorem fifths_thick_separation :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ᵐ x ∂Measure.pi (fun _ : Fin 3 => fifthsAxis.μ),
      ∀ᶠ n : ℕ in atTop, ∀ u w : List Label, u.length = n → w.length = n → u ≠ w →
        r^n ≤ |scalar x u - scalar x w| := by
  obtain ⟨r,hr,hr1,sep⟩ := physical_fifths_separation
  refine ⟨r,hr,hr1,?_⟩
  filter_upwards [sep] with x hx
  filter_upwards [hx] with n hn
  intro u w hu hw hne
  have h := hn (letters u) (letters w) (by simp [letters_length,hu]) (by simp [letters_length,hw])
    (fun he => hne (letters_injective u w (congrFun he)))
  rw [scalar_eq_projection,scalar_eq_projection,← Finset.sum_sub_distrib]
  simpa only [sub_mul] using h

theorem thick_alphabet_above_threshold :
    Fintype.card Label = 128 ∧ (125 : ℕ) < Fintype.card Label := by
  norm_num [Label,Fintype.card_fun]

/-- A homogeneous stopped word is first small enough at the given dyadic mesh. -/
def stopped (m n : ℕ) : Prop := n ≠ 0 ∧ (1/125:ℝ)^n ≤ (1/2:ℝ)^m ∧
  (1/2:ℝ)^m < (1/125:ℝ)^(n-1)

private lemma stop_bounds {m n : ℕ} (h : stopped m n) : n ≤ m ∧ m ≤ 7*n := by
  have anti := pow_right_strictAnti₀ (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1/2:ℝ) < 1)
  have h1 : (1/2:ℝ)^m < (1/2:ℝ)^(n-1) := h.2.2.trans_le
    (pow_le_pow_left₀ (by norm_num) (by norm_num : (1/125:ℝ) ≤ 1/2) _)
  have h2 : (1/2:ℝ)^(7*n) ≤ (1/2:ℝ)^m := by
    rw [pow_mul]
    exact (pow_le_pow_left₀ (by norm_num) (by norm_num : (1/2:ℝ)^7 ≤ 1/125) _).trans h.2.1
  have h3 : n-1 < m := lt_of_not_ge (fun hn => (not_lt_of_ge (anti.antitone hn)) h1)
  have h4 : m ≤ 7*n := le_of_not_gt (fun hn => (not_lt_of_ge h2) (anti hn))
  omega

/-- This is the separation scale in the fixed-system Shmerkin theorem. It holds
at every sufficiently fine dyadic mesh for the actual 128 translations. -/
theorem fifths_thick_dyadic_separation :
    ∃ R : ℕ, 0 < R ∧ ∀ᵐ x ∂Measure.pi (fun _ : Fin 3 => fifthsAxis.μ),
      ∀ᶠ m : ℕ in atTop, ∀ u w : List Label, u ≠ w → stopped m u.length →
      stopped m w.length → (1/125:ℝ)^u.length = (1/125:ℝ)^w.length →
        (2:ℝ)^(-((R:ℝ)*m)) ≤ |scalar x u - scalar x w| := by
  obtain ⟨r,hr,hr1,h⟩ := fifths_thick_separation
  obtain ⟨R,hR⟩ := exists_pow_lt_of_lt_one hr (by norm_num : (1/2:ℝ) < 1)
  have hpos : 0 < R := by
    by_contra! hz
    have : R=0 := by omega
    rw [this,pow_zero] at hR; linarith
  refine ⟨R,hpos,?_⟩
  filter_upwards [h] with x hx
  obtain ⟨N,hN⟩ := eventually_atTop.1 hx
  filter_upwards [eventually_ge_atTop (7*N)] with m hm
  intro u w hne hu _ he
  have eq := (pow_right_strictAnti₀ (by norm_num : (0:ℝ) < 1/125)
    (by norm_num : (1/125:ℝ) < 1)).injective he
  obtain ⟨hn,hbound⟩ := stop_bounds hu
  have large : N ≤ u.length := by omega
  calc (2:ℝ)^(-((R:ℝ)*m)) = ((1/2:ℝ)^R)^m := by
          rw [← Nat.cast_mul,Real.rpow_neg (by norm_num),Real.rpow_natCast,one_div,inv_pow,inv_pow,pow_mul]
       _ ≤ r^m := pow_le_pow_left₀ (by positivity) hR.le _
       _ ≤ r^u.length := pow_le_pow_of_le_one hr.le hr1.le hn
       _ ≤ _ := hN _ large _ _ rfl eq.symm hne

/-- The pressure inequality for q = 2 is strictly satisfied even at exponent one. -/
theorem fifths_thick_pressure {α : ℝ} (hα : α ≤ 1) :
    (∑ _j : Label, (1/128:ℝ)^(2:ℝ) * |(1/125:ℝ)|^(-((2-1)*α))) < 1 := by
  have bound : (125:ℝ)^α ≤ 125 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 125) hα
  rw [abs_of_pos (by norm_num),one_div (125:ℝ),Real.inv_rpow (by norm_num)]
  simp only [one_mul,show (2:ℝ)-1 = 1 by norm_num,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 125),
    inv_inv,Finset.sum_const,Finset.card_univ,thick_alphabet_above_threshold.1,nsmul_eq_mul]
  norm_num
  linarith

#print axioms fifthsAxis_mass
#print axioms scalar_eq_projection
#print axioms fifths_thick_separation
#print axioms thick_alphabet_above_threshold
#print axioms fifths_thick_dyadic_separation
#print axioms fifths_thick_pressure

end BanajiYu.Continue45
