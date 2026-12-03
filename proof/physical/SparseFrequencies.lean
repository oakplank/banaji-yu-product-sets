import Mathlib

/-! A finite Erdős–Kahane covering bound. Read the nearest integers from
the smallest frequency to the largest. A transition is determined whenever
both errors are small. The cover counts the other transitions explicitly. -/

open Finset
open scoped BigOperators

namespace BanajiYu.Continue45

noncomputable section

private def rounded (a x : ℝ) (n : ℕ) : ℤ := round (a^n*x)

private lemma rounded_next {a x η : ℝ} (ha : 0 ≤ a) (n : ℕ)
    (hη : (1+a)*η < 1/2)
    (h : |a^n*x-(rounded a x n : ℝ)| ≤ η)
    (h' : |a^(n+1)*x-(rounded a x (n+1) : ℝ)| ≤ η) :
    round (a*(rounded a x n : ℝ)) = rounded a x (n+1) := by
  have r : a^(n+1)*x = a*(a^n*x) := by rw [pow_succ]; ring
  rw [r] at h'
  rw [abs_le] at h h'
  apply round_eq_iff.mpr
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left h.1 ha, mul_le_mul_of_nonneg_left h.2 ha]

private lemma rounded_error {a x : ℝ} (ha : 0 ≤ a) (n : ℕ) {B : ℕ} (hB : a+2 ≤ 2*B) :
    rounded a x (n+1) - round (a*(rounded a x n : ℝ)) ∈
      Finset.Icc (-(B : ℤ)) B := by
  have h := abs_le.mp (abs_sub_round (a^n*x))
  have h' := abs_le.mp (abs_sub_round (a^(n+1)*x))
  have h'' := abs_le.mp (abs_sub_round (a*(rounded a x n : ℝ)))
  change -(1/2) ≤ a^n*x-(rounded a x n : ℝ) ∧ a^n*x-(rounded a x n : ℝ) ≤ 1/2 at h
  change -(1/2) ≤ a^(n+1)*x-(rounded a x (n+1) : ℝ) ∧
    a^(n+1)*x-(rounded a x (n+1) : ℝ) ≤ 1/2 at h'
  rw [show a^(n+1)*x = a*(a^n*x) by rw [pow_succ]; ring] at h'
  apply Finset.mem_Icc.mpr
  constructor
  · have : -(B : ℝ) ≤ (rounded a x (n+1) : ℝ) - round (a*(rounded a x n : ℝ)) := by
      nlinarith [mul_le_mul_of_nonneg_left h.1 ha]
    exact_mod_cast this
  · have : (rounded a x (n+1) : ℝ) - round (a*(rounded a x n : ℝ)) ≤ (B : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left h.2 ha]
    exact_mod_cast this

private def paths (a : ℝ) (K E : Finset ℤ) (S : Finset ℕ) : ℕ → Finset ℤ
  | 0 => K
  | n+1 => (paths a K E S n).biUnion fun k =>
      (if n ∈ S then E else {0}).image fun e => round (a*(k : ℝ))+e

private lemma paths_card (a : ℝ) (K E : Finset ℤ) (S : Finset ℕ) (n : ℕ) :
    (paths a K E S n).card ≤ K.card * E.card^((range n ∩ S).card) := by
  induction n with
  | zero => simp [paths]
  | succ n ih =>
    let D : Finset ℤ := if n ∈ S then E else {0}
    have step : (paths a K E S (n+1)).card ≤ (paths a K E S n).card * D.card := by
      calc
        _ ≤ _ := Finset.card_biUnion_le
        _ ≤ ∑ _k ∈ paths a K E S n, D.card :=
          Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ = _ := by simp
    apply step.trans
    apply (Nat.mul_le_mul_right D.card ih).trans
    by_cases h : n ∈ S
    · simp [D, h, Finset.range_add_one, Finset.insert_inter_of_mem, pow_succ, Nat.mul_assoc]
    · simp [D, h, Finset.range_add_one, Finset.insert_inter_of_notMem]

private lemma path_contains {a x η : ℝ} (ha : 0 ≤ a) (hη : (1+a)*η < 1/2)
    {K : Finset ℤ} (hK : round x ∈ K) {B : ℕ} (hB : a+2 ≤ 2*B)
    {S : Finset ℕ} (n : ℕ)
    (hg : ∀ j < n, j ∉ S →
      |a^j*x-(rounded a x j : ℝ)| ≤ η ∧ |a^(j+1)*x-(rounded a x (j+1) : ℝ)| ≤ η) :
    rounded a x n ∈ paths a K (Finset.Icc (-(B : ℤ)) B) S n := by
  induction n with
  | zero => simpa [rounded,paths] using hK
  | succ n ih =>
    apply Finset.mem_biUnion.mpr
    refine ⟨rounded a x n, ih (fun j hj => hg j (by omega)), ?_⟩
    by_cases hn : n ∈ S
    · simp only [hn,if_true,Finset.mem_image]
      exact ⟨_, rounded_error (x := x) ha n hB, by omega⟩
    · have good := hg n (by omega) hn
      simp [hn, rounded_next ha n hη good.1 good.2]

/-- All final integer centers with at most `r` undetermined transitions. -/
private def covers (a : ℝ) (K E : Finset ℤ) (n r : ℕ) : Finset ℤ :=
  (range (r+1)).biUnion fun j => ((range n).powersetCard j).biUnion fun s => paths a K E s n

private lemma covers_card (a : ℝ) (K E : Finset ℤ) (n r : ℕ) :
    (covers a K E n r).card ≤ K.card * ∑ j ∈ range (r+1), n.choose j * E.card^j := by
  calc
    _ ≤ _ := Finset.card_biUnion_le
    _ ≤ ∑ j ∈ range (r+1), n.choose j * (K.card * E.card^j) := by
      apply Finset.sum_le_sum
      intro j _
      calc
        _ ≤ _ := Finset.card_biUnion_le
        _ ≤ ∑ _s ∈ (range n).powersetCard j, K.card * E.card^j := by
          apply Finset.sum_le_sum
          intro s hs
          obtain ⟨sub,card⟩ := Finset.mem_powersetCard.mp hs
          simpa [Finset.inter_eq_right.mpr sub,card] using paths_card a K E s n
        _ = _ := by simp [Finset.card_powersetCard]
    _ = _ := by rw [Finset.mul_sum]; congr 1; ext j; ring

/-- If at most `r` of the `n+1` distances to the nearest integer exceed
`η`, all such final frequencies are covered by this many unit intervals.
The initial integer can range over any specified finite set `K`. -/
theorem sparse_round_cover (a η : ℝ) (ha : 0 ≤ a) (hη : (1+a)*η < 1/2)
    (B : ℕ) (hB : a+2 ≤ 2*B) (K : Finset ℤ) (n r : ℕ) :
    ∃ F : Finset ℤ, F.card ≤ K.card * ∑ j ∈ range (2*r+1),
        n.choose j * (Finset.Icc (-(B : ℤ)) B).card^j ∧
      ∀ x : ℝ, round x ∈ K →
        ((range (n+1)).filter fun j => η < |a^j*x-round (a^j*x)|).card ≤ r →
        ∃ k ∈ F, |a^n*x-k| ≤ 1/2 := by
  classical
  refine ⟨_, covers_card a K (Finset.Icc (-(B : ℤ)) B) n (2*r), ?_⟩
  intro x hx hb
  let bad := (range (n+1)).filter fun j => η < |a^j*x-round (a^j*x)|
  let S := (range n) ∩ (bad ∪ bad.image (fun i => i-1))
  have hcard : S.card ≤ 2*r := by
    calc
      _ ≤ (bad ∪ bad.image (fun i => i-1)).card := Finset.card_le_card Finset.inter_subset_right
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ bad.card + bad.card := Nat.add_le_add_left Finset.card_image_le _
      _ ≤ _ := by dsimp [bad]; omega
  have hs : S ∈ (range n).powersetCard S.card :=
    Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_left,rfl⟩
  have good (j : ℕ) (hj : j<n) (hjs : j∉S) :
      |a^j*x-(rounded a x j : ℝ)| ≤ η ∧ |a^(j+1)*x-(rounded a x (j+1) : ℝ)| ≤ η := by
    have hbad : j ∉ bad ∪ bad.image (fun i => i-1) := by
      intro h
      exact hjs (Finset.mem_inter.mpr ⟨Finset.mem_range.mpr hj,h⟩)
    constructor
    · apply le_of_not_gt
      intro h
      exact hbad (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),h⟩))
    · apply le_of_not_gt
      intro h
      have hjb : j+1 ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),h⟩
      exact hbad (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j+1,hjb,by omega⟩))
  refine ⟨rounded a x n, Finset.mem_biUnion.mpr ⟨S.card,Finset.mem_range.mpr (by omega),
    Finset.mem_biUnion.mpr ⟨S,hs,path_contains ha hη hx hB n good⟩⟩, abs_sub_round _⟩

private lemma cos_small_of_round_error {η z : ℝ} (hη : 0 ≤ η)
    (h : η < |z - round z|) : |Real.cos (z*Real.pi)| ≤ Real.cos (η*Real.pi) := by
  let u := z - (round z : ℝ)
  have hu : |u| ≤ 1/2 := abs_sub_round _
  have hπ := Real.pi_pos
  have shift : |Real.cos (z*Real.pi)| = |Real.cos (u*Real.pi)| := by
    have hz : z*Real.pi = u*Real.pi+(round z : ℝ)*Real.pi := by dsimp [u]; ring
    rw [hz,Real.cos_add_int_mul_pi,abs_mul,abs_zpow]
    simp
  have hab : |u| * Real.pi ≤ Real.pi/2 := by nlinarith [mul_le_mul_of_nonneg_right hu hπ.le]
  have hz : Real.cos (u*Real.pi) = Real.cos (|u| * Real.pi) := by
    conv_rhs => rw [← abs_of_pos hπ, ← abs_mul, Real.cos_abs]
  rw [shift,hz,abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [mul_nonneg (abs_nonneg u) hπ.le],hab⟩)]
  apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith)
  exact mul_le_mul_of_nonneg_right h.le hπ.le

/-- Penalize each undetermined transition by `s`. The binomial theorem
bounds the resulting count and avoids an asymptotic entropy estimate. -/
theorem sparse_binomial_weight {n q e : ℕ} (hq : q ≤ n) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    s^q * ((∑ j ∈ range (q+1), n.choose j * e^j : ℕ) : ℝ) ≤ (1+(e:ℝ)*s)^n := by
  push_cast
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ j ∈ range (q+1), ((e:ℝ)*s)^j * (n.choose j : ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [Finset.mem_range] at hj
      have hs' := pow_le_pow_of_le_one hs hs1 (show j ≤ q by omega)
      rw [mul_pow]
      nlinarith [mul_le_mul_of_nonneg_right hs' (show 0 ≤ (n.choose j : ℝ)*(e:ℝ)^j by positivity)]
    _ ≤ ∑ j ∈ range (n+1), ((e:ℝ)*s)^j * (n.choose j : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      intros
      positivity
    _ = _ := by rw [add_comm (1 : ℝ) ((e:ℝ)*s), add_pow]; simp

/-- Cover large products of the true two-symbol Fourier moduli. Each center
covers one interval of length one in the normalized digit frequency. -/
theorem binary_sparse_cover (a η : ℝ) (ha : 0 ≤ a) (he : 0 ≤ η) (he' : (1+a)*η < 1/2)
    (B : ℕ) (hB : a+2 ≤ 2*B) (K : Finset ℤ) (n r : ℕ) :
    ∃ F : Finset ℤ, F.card ≤ K.card * ∑ j ∈ range (2*r+1),
        n.choose j * (Finset.Icc (-(B : ℤ)) B).card^j ∧
      ∀ x : ℝ, round x ∈ K →
        Real.cos (η*Real.pi)^(r+1) < ∏ j ∈ range (n+1), |Real.cos ((a^j*x)*Real.pi)| →
        ∃ k ∈ F, |a^n*x-k| ≤ 1/2 := by
  classical
  obtain ⟨F,hF,hh⟩ := sparse_round_cover a η ha he' B hB K n r
  refine ⟨F,hF,?_⟩
  intro x hx hp
  apply hh x hx
  let bad := (range (n+1)).filter fun j => η < |a^j*x-round (a^j*x)|
  change bad.card ≤ r
  by_contra! hr
  have hu : η ≤ 1/2 := by nlinarith [mul_nonneg ha he]
  have hq : 0 ≤ Real.cos (η*Real.pi) := by
    apply Real.cos_nonneg_of_mem_Icc
    constructor
    · nlinarith [mul_nonneg he Real.pi_pos.le,Real.pi_pos]
    · nlinarith [mul_le_mul_of_nonneg_right hu Real.pi_pos.le]
  apply hp.not_ge
  calc
    _ ≤ ∏ j ∈ range (n+1), (if η < |a^j*x-round (a^j*x)| then Real.cos (η*Real.pi) else 1) := by
      apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
      intro j _
      split
      next h => exact cos_small_of_round_error he h
      next => exact abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
    _ = Real.cos (η*Real.pi)^bad.card := by simp [Finset.prod_ite,bad]
    _ ≤ _ := pow_le_pow_of_le_one hq (Real.cos_le_one _) (by omega)

/-- The count has arbitrarily small exponential growth when the allowed
fraction of bad positions is sufficiently small. The same integer `M`
works at every scale, including scales below `M`. -/
theorem sparse_cover_rate (e : ℕ) {A : ℝ} (hA : 1 < A) :
    ∃ M : ℕ, 2 ≤ M ∧ ∀ n : ℕ,
      ((∑ j ∈ range (2*(n/M)+1), n.choose j * e^j : ℕ) : ℝ) ≤ A^n := by
  let u := Real.sqrt A
  have huu : u*u = A := Real.mul_self_sqrt (by linarith)
  have hu0 : 0 ≤ u := Real.sqrt_nonneg A
  have hu : 1 < u := by
    by_contra! h
    nlinarith [mul_self_le_mul_self hu0 h]
  let s := (u-1)/((e : ℝ)+u)
  have den : 0 < (e:ℝ)+u := by positivity
  have hs : 0 < s := div_pos (by linarith) den
  have hs1 : s ≤ 1 := (div_le_one den).mpr (by linarith [Nat.cast_nonneg (α := ℝ) e])
  have he : (1+(e:ℝ)*s) ≤ u := by
    have hh : ((e:ℝ)+u)*s = u-1 := by dsimp [s]; field_simp
    nlinarith [mul_nonneg hu0 hs.le]
  obtain ⟨T,hT⟩ := pow_unbounded_of_one_lt ((s^2)⁻¹) hu
  let M := max 2 T
  have hM : 2 ≤ M := le_max_left _ _
  have hcost : 1 ≤ s^2 * u^M := by
    have hle : (s^2)⁻¹ ≤ u^M := hT.le.trans
      (pow_le_pow_right₀ hu.le (le_max_right _ _))
    calc
      1 = s^2 * (s^2)⁻¹ := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hle (sq_nonneg _)
  refine ⟨M,hM,?_⟩
  intro n
  let r := n/M
  have hmr : M*r ≤ n := Nat.mul_div_le n M
  have h2r : 2*r ≤ n := (Nat.mul_le_mul_right r hM).trans hmr
  have hfac : 1 ≤ s^(2*r)*u^n := by
    calc
      1 ≤ (s^2*u^M)^r := one_le_pow₀ hcost
      _ = s^(2*r)*u^(M*r) := by rw [mul_pow,← pow_mul,← pow_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu.le hmr) (by positivity)
  let C : ℝ := ((∑ j ∈ range (2*r+1), n.choose j * e^j : ℕ) : ℝ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  change C ≤ A^n
  have hw : s^(2*r)*C ≤ (1+(e:ℝ)*s)^n := sparse_binomial_weight h2r hs.le hs1
  calc
    C = C*1 := by ring
    _ ≤ C*(s^(2*r)*u^n) := mul_le_mul_of_nonneg_left hfac hC
    _ = (s^(2*r)*C)*u^n := by ring
    _ ≤ (1+(e:ℝ)*s)^n*u^n := mul_le_mul_of_nonneg_right hw (by positivity)
    _ = ((1+(e:ℝ)*s)*u)^n := (mul_pow _ _ _).symm
    _ ≤ A^n := pow_le_pow_left₀ (by positivity)
      ((mul_le_mul_of_nonneg_right he hu0).trans_eq huu) _

open MeasureTheory
open scoped ENNReal Convolution

/-- One centered reserved binary digit, with mass one half at each translation. -/
def binaryDigit (d : ℝ) : Measure ℝ :=
  (ENNReal.ofReal (1/2)) • (Measure.dirac d + Measure.dirac (-d))

private instance (d : ℝ) : IsFiniteMeasure (binaryDigit d) := by
  constructor
  simp [binaryDigit]

theorem charFun_binaryDigit (d t : ℝ) :
    charFun (binaryDigit d) t = (Real.cos (t*d) : ℂ) := by
  rw [charFun_apply_real,binaryDigit,integral_smul_measure,
      integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
      integral_dirac,integral_dirac,Complex.ofReal_cos,Complex.cos]
  simp [Complex.real_smul]
  ring

/-- Peel the largest frequency from the actual stationary binary measure.
The offset `c` permits any two physically distinct translations `c±d`. -/
theorem binary_stationary_product (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {a c d : ℝ} (ha : 0 < a)
    (stat : μ = ((binaryDigit d) ∗ (μ.map (a⁻¹ * ·))).map (·+c)) (n : ℕ) (t : ℝ) :
    ‖charFun μ (a^n*t)‖ ≤ ∏ j ∈ range (n+1), |Real.cos ((a^j*t)*d)| := by
  have peel (z : ℝ) : ‖charFun μ z‖ = |Real.cos (z*d)| * ‖charFun μ (a⁻¹*z)‖ := by
    calc
      _ = ‖charFun (((binaryDigit d) ∗ (μ.map (a⁻¹ * ·))).map (·+c)) z‖ :=
        congrArg (fun ν : Measure ℝ => ‖charFun ν z‖) stat
      _ = _ := by
        rw [charFun_map_add_const,charFun_conv,charFun_binaryDigit,charFun_map_mul]
        simp only [norm_mul,Complex.norm_exp_ofReal_mul_I,Complex.norm_real,Real.norm_eq_abs,mul_one]
  induction n with
  | zero =>
    simp only [pow_zero,one_mul,zero_add,Finset.prod_range_one]
    rw [peel t]
    simpa using mul_le_mul_of_nonneg_left (norm_charFun_le_one (μ := μ) (a⁻¹*t))
      (abs_nonneg (Real.cos (t*d)))
  | succ n ih =>
    rw [Finset.prod_range_succ,peel]
    have cancel : a⁻¹*(a^(n+1)*t) = a^n*t := by rw [pow_succ]; field_simp
    rw [cancel,mul_comm]
    exact mul_le_mul_of_nonneg_right ih (abs_nonneg _)

/-- For every prescribed growth rate `A>1`, large Fourier coefficients of the
actual binary digit law occur in at most `#K A^n` intervals at the scale
`a^n`. In the original frequency variable each interval has length `π/|d|`.
The threshold `q^n` has `0<q<1` and works for every scale and initial band. -/
theorem binary_stationary_peaks (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {a c d A : ℝ} (ha : 1 < a) (hd : d ≠ 0) (hA : 1 < A)
    (stat : μ = ((binaryDigit d) ∗ (μ.map (a⁻¹ * ·))).map (·+c)) :
    ∃ q ∈ Set.Ioo (0:ℝ) 1, ∀ (K : Finset ℤ) (n : ℕ), ∃ F : Finset ℤ,
      (F.card : ℝ) ≤ K.card*A^n ∧ ∀ ξ : ℝ, round ((ξ/a^n)*d/Real.pi) ∈ K →
      q^n < ‖charFun μ ξ‖ → ∃ k ∈ F, |ξ-(k:ℝ)*Real.pi/d| ≤ Real.pi/(2*|d|) := by
  classical
  have ha0 : 0 < a := by linarith
  let η := 1/(4*(1+a))
  have he0 : 0 < η := by dsimp [η]; positivity
  have hsmall : (1+a)*η < 1/2 := by
    dsimp [η]
    field_simp
    linarith
  have he : η < 1/2 := by nlinarith [mul_nonneg ha0.le he0.le]
  let z := Real.cos (η*Real.pi)
  have hp := Real.pi_pos
  have hv : 0 < η*Real.pi := mul_pos he0 hp
  have hupper : η*Real.pi < Real.pi/2 := by nlinarith [mul_lt_mul_of_pos_right he hp]
  have z0 : 0 < z := Real.cos_pos_of_mem_Ioo ⟨by linarith, hupper⟩
  have z1 : z < 1 := by
    have hh := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr hp.le)
      (show η*Real.pi ∈ Set.Icc 0 Real.pi from ⟨hv.le,by linarith⟩) hv
    simpa [z] using hh
  obtain ⟨B,hB⟩ := exists_nat_ge ((a+2)/2)
  let E := Finset.Icc (-(B : ℤ)) B
  obtain ⟨M,hM,hcount⟩ := sparse_cover_rate E.card hA
  have hM0 : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  let q := z^((M : ℝ)⁻¹)
  have hq0 : 0 < q := Real.rpow_pos_of_pos z0 _
  have hq1 : q < 1 := Real.rpow_lt_one z0.le z1 (inv_pos.mpr hM0)
  have hqM : q^M = z := by
    dsimp [q]
    rw [← Real.rpow_natCast,← Real.rpow_mul z0.le,inv_mul_cancel₀ hM0.ne',Real.rpow_one]
  refine ⟨q,⟨hq0,hq1⟩,?_⟩
  intro K n
  obtain ⟨F,hF,hcov⟩ := binary_sparse_cover a η ha0.le he0.le hsmall B (by linarith) K n (n/M)
  refine ⟨F,?_,?_⟩
  · have hh : (F.card : ℝ) ≤ (K.card : ℝ) *
        ((∑ j ∈ range (2*(n/M)+1), n.choose j * E.card^j : ℕ) : ℝ) := by exact_mod_cast hF
    exact hh.trans (mul_le_mul_of_nonneg_left (hcount n) (Nat.cast_nonneg K.card))
  intro ξ hk hpeak
  let t := ξ/a^n
  let x := t*d/Real.pi
  have ht : a^n*t = ξ := by dsimp [t]; field_simp
  have harg (j : ℕ) : (a^j*x)*Real.pi = (a^j*t)*d := by dsimp [x]; field_simp
  have hn := binary_stationary_product μ ha0 stat n t
  rw [ht] at hn
  have hnm : n ≤ M*(n/M+1) := by
    have hm := Nat.mod_lt n (show 0 < M by omega)
    have hm' := Nat.mod_add_div n M
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have hz : z^(n/M+1) ≤ q^n := by
    rw [← hqM,← pow_mul]
    exact pow_le_pow_of_le_one hq0.le hq1.le hnm
  have hprod : z^(n/M+1) < ∏ j ∈ range (n+1), |Real.cos ((a^j*x)*Real.pi)| := by
    simp_rw [harg]
    exact hz.trans_lt (hpeak.trans_le hn)
  obtain ⟨k,hkF,hab⟩ := hcov x hk hprod
  refine ⟨k,hkF,?_⟩
  have hz' : a^n*x = ξ*d/Real.pi := by dsimp [x]; rw [← ht]; ring
  rw [hz'] at hab
  have ident : ξ-(k : ℝ)*Real.pi/d = (ξ*d/Real.pi-k)*(Real.pi/d) := by field_simp
  rw [ident,abs_mul,abs_div,abs_of_pos hp]
  calc
    _ ≤ (1/2)*(Real.pi/|d|) := mul_le_mul_of_nonneg_right hab (by positivity)
    _ = _ := by ring

/-- The individual-band Erdős–Kahane estimate in physical frequency units.
For every positive exponent δ the exceptionally large coefficients in
`[-D U,D U]` fit in `C U^δ` intervals of fixed length at every `U≥1`. -/
theorem binary_physical_band_peaks (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {a c d δ D : ℝ} (ha : 1 < a) (hd : d ≠ 0) (hδ : 0 < δ) (hD : 0 ≤ D)
    (stat : μ = ((binaryDigit d) ∗ (μ.map (a⁻¹ * ·))).map (·+c)) :
    ∃ γ > (0:ℝ), ∃ C > (0:ℝ), ∀ U : ℝ, 1 ≤ U → ∃ F : Finset ℤ,
      (F.card : ℝ) ≤ C*U^δ ∧ ∀ ξ : ℝ, |ξ| ≤ D*U →
      U^(-γ) < ‖charFun μ ξ‖ → ∃ k ∈ F, |ξ-(k:ℝ)*Real.pi/d| ≤ Real.pi/(2*|d|) := by
  have ha0 : 0 < a := by linarith
  have hpi := Real.pi_pos
  obtain ⟨q,hq,hcov⟩ := binary_stationary_peaks μ ha hd (Real.one_lt_rpow ha hδ) stat
  let γ := -(Real.log q / Real.log a)
  have hg : 0 < γ := neg_pos.mpr (div_neg_of_neg_of_pos (Real.log_neg hq.1 hq.2) (Real.log_pos ha))
  have haq : a^(-γ) = q := by
    dsimp [γ]
    rw [neg_neg,Real.rpow_def_of_pos ha0]
    convert Real.exp_log hq.1 using 2
    field_simp [(Real.log_pos ha).ne']
  have power (z : ℝ) (m : ℕ) : (a^z)^m = (a^m)^z := by
    rw [← Real.rpow_mul_natCast ha0.le, mul_comm z, Real.rpow_natCast_mul ha0.le]
  obtain ⟨B,hB⟩ := exists_nat_ge (D*|d|/Real.pi+1/2)
  let K := Finset.Icc (-(B:ℤ)) B
  have hK : 0 ≤ (K.card : ℝ) := Nat.cast_nonneg _
  have hpow := Real.rpow_pos_of_pos ha0 δ
  have hC : 0 < ((K.card : ℝ)+1)*a^δ := mul_pos (by linarith) hpow
  refine ⟨γ,hg,((K.card : ℝ)+1)*a^δ,hC,?_⟩
  intro U hU
  have hU0 : 0 < U := by linarith
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near hU ha
  obtain ⟨F,hF,hf⟩ := hcov K (n+1)
  refine ⟨F,?_,?_⟩
  · have hscale := Real.rpow_le_rpow (pow_nonneg ha0.le n) hn hδ.le
    calc
      _ ≤ _ := hF
      _ = ((K.card : ℝ)*a^δ)*(a^n)^δ := by rw [pow_succ,power]; ring
      _ ≤ (((K.card : ℝ)+1)*a^δ)*U^δ := mul_le_mul
        (mul_le_mul_of_nonneg_right (by linarith) hpow.le) hscale
        (Real.rpow_nonneg (pow_nonneg ha0.le _) _) hC.le
  intro ξ hξ hpeak
  apply hf ξ
  · let t := (ξ/a^(n+1))*d/Real.pi
    have hξ' : |ξ/a^(n+1)| ≤ D := by
      rw [abs_div,abs_of_pos (pow_pos ha0 _),div_le_iff₀ (pow_pos ha0 _)]
      exact hξ.trans (mul_le_mul_of_nonneg_left hn'.le hD)
    have ht : |t| ≤ D*|d|/Real.pi := by
      dsimp [t]
      rw [abs_div,abs_mul,abs_of_pos hpi]
      gcongr
    have hr := abs_sub_round t
    have hkr : |(round t : ℝ)| ≤ (B : ℝ) := by
      calc
        _ ≤ |t| + |t-(round t : ℝ)| := by
          simpa [abs_sub_comm,add_comm] using abs_sub_le (round t : ℝ) t 0
        _ ≤ _ := by linarith
    apply Finset.mem_Icc.mpr
    constructor
    · exact_mod_cast (abs_le.mp hkr).1
    · exact_mod_cast (abs_le.mp hkr).2
  · apply lt_of_le_of_lt _ hpeak
    rw [← haq, power]
    exact Real.rpow_le_rpow_of_nonpos hU0 hn'.le (neg_nonpos.mpr hg.le)

#print axioms binary_physical_band_peaks
#print axioms binary_stationary_peaks
#print axioms sparse_cover_rate
#print axioms charFun_binaryDigit
#print axioms binary_stationary_product

#print axioms sparse_round_cover
#print axioms sparse_binomial_weight
#print axioms binary_sparse_cover

end
end BanajiYu.Continue45

