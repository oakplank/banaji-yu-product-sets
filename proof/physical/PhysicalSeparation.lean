import NativeMapCompat
import HomogeneousReduction
import GradientSeparation
import Mathlib.MeasureTheory.Function.Floor

/-! Exponential separation of the actual words at physical reciprocal gradients. -/

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace BanajiYu.Continue45
open BanajiYu.Review45

/-- The interval, translations and supported stationary law are from the same system. -/
structure Axis where
  N : ℕ
  many : 2 ≤ N
  ρ : ℝ
  pos : 0 < ρ
  small : ρ < 1
  b : Fin N → ℝ
  lo : ℝ
  hi : ℝ
  away : 0 < lo
  wide : lo < hi
  maps : ∀ i, MapsTo (fun x => ρ*x+b i) (Icc lo hi) (Icc lo hi)
  disj : ∀ i j, i ≠ j → Disjoint ((fun x => ρ*x+b i) '' Icc lo hi)
    ((fun x => ρ*x+b j) '' Icc lo hi)
  μ : Measure ℝ
  prob : IsProbabilityMeasure μ
  mass : μ (Icc lo hi) = 1
  stationary : μ = ∑ i, (N:ℝ≥0∞)⁻¹ • μ.map (fun x => ρ*x+b i)

attribute [instance] Axis.prob

theorem axis_of_uniform {μ N ρ} (h : IsUniformHomogeneousLaw μ N ρ) :
    ∃ A : Axis, A.μ = μ ∧ A.N = N ∧ A.ρ = ρ := by
  obtain ⟨many,pos,small,b,lo,hi,away,wide,maps,disj,prob,mass,stationary⟩ := h
  exact ⟨⟨N,many,ρ,pos,small,b,lo,hi,away,wide,maps,disj,μ,prob,mass,stationary⟩,rfl,rfl,rfl⟩

private theorem common_pos {ι : Type*} [Fintype ι] [Nonempty ι] (v : ι → ℝ)
    (hv : ∀ i, 0 < v i) : ∃ c > 0, ∀ i, c ≤ v i := by
  classical
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ v Finset.univ_nonempty
  exact ⟨v i,hv i,fun j => hi j (Finset.mem_univ _)⟩

def Axis.act (A : Axis) (i : Fin A.N) (x : ℝ) : ℝ := A.ρ*x + A.b i

/-- A uniform positive separation of the first physical hulls follows from disjointness. -/
theorem Axis.exists_gap (A : Axis) :
    ∃ g > 0, ∀ i j, i ≠ j → ∀ x ∈ Icc A.lo A.hi, ∀ y ∈ Icc A.lo A.hi,
      g ≤ |A.act i x - A.act j y| := by
  have : Nonempty (Fin A.N) := ⟨⟨0,by have := A.many; omega⟩⟩
  let K := Icc A.lo A.hi
  have hK : K.Nonempty := nonempty_Icc.mpr A.wide.le
  have one (p : Fin A.N × Fin A.N) : ∃ g > 0, p.1 ≠ p.2 →
      ∀ x ∈ K, ∀ y ∈ K, g ≤ |A.act p.1 x - A.act p.2 y| := by
    by_cases he : p.1 = p.2
    · exact ⟨1,one_pos,fun h => (h he).elim⟩
    let f (z : ℝ × ℝ) := |A.act p.1 z.1 - A.act p.2 z.2|
    obtain ⟨z,hz,hmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
      (hK.prod hK) (show Continuous f by dsimp [f,Axis.act]; fun_prop).continuousOn
    have hne : A.act p.1 z.1 ≠ A.act p.2 z.2 := fun h =>
      Set.disjoint_left.mp (A.disj _ _ he) ⟨z.1,hz.1,rfl⟩ ⟨z.2,hz.2,h.symm⟩
    exact ⟨f z,abs_pos.mpr (sub_ne_zero.mpr hne),fun _ x hx y hy =>
      hmin (show (x,y) ∈ K ×ˢ K from ⟨hx,hy⟩)⟩
  choose g hg gap using one
  obtain ⟨c,hc,hmin⟩ := common_pos g hg
  exact ⟨c,hc,fun i j hij x hx y hy => (hmin (i,j)).trans (gap (i,j) hij x hx y hy)⟩

/-- Evaluate a finite word with its first digit on the outside. -/
def Axis.word (A : Axis) : List (Fin A.N) → ℝ → ℝ
  | [] => id
  | i::u => A.act i ∘ A.word u

theorem Axis.word_maps (A : Axis) (u : List (Fin A.N)) :
    MapsTo (A.word u) (Icc A.lo A.hi) (Icc A.lo A.hi) := by
  induction u with
  | nil => exact Set.mapsTo_id _
  | cons i u ih => exact (A.maps i).comp ih

theorem Axis.word_sub (A : Axis) (u : List (Fin A.N)) (x y : ℝ) :
    A.word u x-A.word u y = A.ρ^u.length*(x-y) := by
  induction u with
  | nil => simp [Axis.word]
  | cons i u ih =>
    simp only [Axis.word, Function.comp_apply,Axis.act,List.length_cons,pow_succ]
    rw [show A.ρ*A.word u x+A.b i-(A.ρ*A.word u y+A.b i) = A.ρ*(A.word u x-A.word u y) by ring, ih]
    ring

/-- Distinct words at the same depth have different translations with an exponential gap. -/
theorem Axis.word_gap (A : Axis) : ∃ c > 0, c ≤ 1 ∧ ∀ u v : List (Fin A.N),
    u.length = v.length → u ≠ v → c^u.length ≤ |A.word u A.lo - A.word v A.lo| := by
  obtain ⟨δ,hδ,gap⟩ := A.exists_gap
  let c := min A.ρ δ
  have hc : 0 < c := lt_min A.pos hδ
  have hρ : c ≤ A.ρ := min_le_left _ _
  have hc1 : c ≤ 1 := hρ.trans A.small.le
  refine ⟨c,hc,hc1,?_⟩
  intro u
  induction u with
  | nil =>
    intro v hv hn
    have := List.length_eq_zero_iff.mp hv.symm
    exact (hn this.symm).elim
  | cons i u ih =>
    intro v hv hn
    cases v with
    | nil => simp at hv
    | cons j v =>
      simp only [List.length_cons,Nat.add_right_cancel_iff] at hv
      simp only [List.length_cons,pow_succ,Axis.word,Function.comp_apply]
      by_cases he : i = j
      · subst j
        have ht := ih v hv (fun h => hn (h ▸ rfl))
        rw [show A.act i (A.word u A.lo)-A.act i (A.word v A.lo) =
          (A.word u A.lo-A.word v A.lo)*A.ρ by dsimp [Axis.act]; ring,abs_mul,abs_of_pos A.pos]
        exact mul_le_mul ht hρ hc.le (abs_nonneg _)
      · have anchor : A.lo ∈ Icc A.lo A.hi := ⟨le_rfl,A.wide.le⟩
        exact (mul_le_of_le_one_left hc.le (pow_le_one₀ hc.le hc1)).trans
          ((min_le_right _ _).trans (gap i j he _ (A.word_maps u anchor) _ (A.word_maps v anchor)))

private theorem Axis.ball_levels (A : Axis) :
    ∃ d > 0, ∀ n : ℕ, ∀ y : ℝ, A.μ (Metric.ball y (d*A.ρ^n)) ≤ ((A.N:ℝ≥0∞)⁻¹)^n := by
  classical
  obtain ⟨g,hg,gap⟩ := A.exists_gap
  have aeK : ∀ᵐ x ∂A.μ, x ∈ Icc A.lo A.hi := (mem_ae_iff_prob_eq_one measurableSet_Icc).2 A.mass
  have : Nonempty (Fin A.N) := ⟨⟨0,by have := A.many; omega⟩⟩
  refine ⟨g/2,by positivity,?_⟩
  intro n
  induction n with
  | zero => intro y; simpa using (prob_le_one (μ := A.μ) (s := Metric.ball y (g/2)))
  | succ n ih =>
    intro y
    let r := g/2 * A.ρ^(n+1)
    let B := Metric.ball y r
    let hits (i : Fin A.N) := ∃ x ∈ Icc A.lo A.hi, A.act i x ∈ B
    have hs : r ≤ g/2 := by
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ A.pos.le A.small.le)
    have unique {i j} (hi : hits i) (hj : hits j) : i = j := by
      by_contra hn
      obtain ⟨x,hx,hxb⟩ := hi
      obtain ⟨z,hz,hzb⟩ := hj
      have h := dist_triangle_right (A.act i x) (A.act j z) y
      have h1 := Metric.mem_ball.mp hxb
      have h2 := Metric.mem_ball.mp hzb
      rw [Real.dist_eq] at h
      linarith [gap i j hn x hx z hz]
    obtain ⟨i,other⟩ : ∃ i, ∀ j, j ≠ i → ¬ hits j := by
      by_cases h : ∃ i, hits i
      · obtain ⟨i,hi⟩ := h
        exact ⟨i,fun j hji hj => hji (unique hj hi)⟩
      · exact ⟨Classical.arbitrary _,fun j _ hj => h ⟨j,hj⟩⟩
    have zero (j) (hj : j ≠ i) : A.μ (A.act j ⁻¹' B) = 0 := by
      apply measure_mono_null_ae (t := (∅ : Set ℝ)) _ (measure_empty)
      filter_upwards [aeK] with z hz hmem
      exact (other j hj ⟨z,hz,hmem⟩).elim
    have stat : A.μ B = ∑ j, (A.N:ℝ≥0∞)⁻¹ * A.μ (A.act j ⁻¹' B) := by
      conv_lhs => rw [A.stationary]
      simp only [Measure.finsetSum_apply,B,Measure.smul_apply,smul_eq_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [Measure.map_apply (by fun_prop : Measurable (fun x : ℝ => A.ρ*x+A.b j))
        Metric.isOpen_ball.measurableSet]
      rfl
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [zero j hj,mul_zero]) (by simp)] at stat
    have sub : A.act i ⁻¹' B ⊆ Metric.ball ((y-A.b i)/A.ρ) (g/2*A.ρ^n) := by
      intro x hx
      have hh := Metric.mem_ball.mp hx
      rw [Metric.mem_ball,Real.dist_eq,← mul_lt_mul_iff_of_pos_right A.pos,← abs_of_pos A.pos,
        ← abs_mul,abs_of_pos A.pos]
      convert! hh using 1
      · rw [Real.dist_eq]; congr 1; dsimp [Axis.act]; field_simp [A.pos.ne']; ring
      · dsimp [r]; rw [pow_succ]; ring
    change A.μ B ≤ _
    rw [stat,pow_succ']
    exact mul_le_mul_right ((measure_mono sub).trans (ih _)) _

/-- A positive Frostman exponent for this very stationary law. Its mass in a ball
of radius r is at most C r^s. Any s with 1/2 ≤ ρ^s suffices for N ≥ 2. -/
theorem Axis.ball_growth (A : Axis) {s : ℝ} (hs : 0 < s) (hroot : 1/2 ≤ A.ρ^s) :
    ∃ C > 0, ∀ y r, 0 < r → A.μ (Metric.ball y r) ≤ ENNReal.ofReal (C*r^s) := by
  obtain ⟨d,hd,level⟩ := A.ball_levels
  have hdρ : 0 < d*A.ρ := mul_pos hd A.pos
  have scale (r : ℝ) (hr : 0 < r) : ((d*A.ρ)⁻¹*r)^s = ((d*A.ρ)⁻¹)^s*r^s :=
    Real.mul_rpow (inv_nonneg.mpr hdρ.le) hr.le
  refine ⟨((d*A.ρ)⁻¹)^s,Real.rpow_pos_of_pos (inv_pos.mpr hdρ) s,?_⟩
  intro y r hr
  rw [← scale r hr]
  have hweight : (A.N:ℝ≥0∞)⁻¹ ≤ ENNReal.ofReal (A.ρ^s) := by
    calc _ ≤ (2:ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.mpr (by exact_mod_cast A.many)
         _ = ENNReal.ofReal (1/2:ℝ) := by
           rw [one_div,ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
         _ ≤ _ := ENNReal.ofReal_le_ofReal hroot
  have rel : (d*A.ρ)⁻¹*r = r/(d*A.ρ) := by ring
  by_cases hrd : r ≤ d
  · obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near_of_lt_one (div_pos hr hd)
      ((div_le_one hd).2 hrd) A.pos A.small
    have hn1 : r ≤ d*A.ρ^n := by linarith only [(div_le_iff₀ hd).mp hn']
    have hn2 : A.ρ^n ≤ (d*A.ρ)⁻¹*r := by
      rw [rel,le_div_iff₀ hdρ]
      rw [pow_succ] at hn
      linarith only [(lt_div_iff₀ hd).mp hn]
    calc A.μ (Metric.ball y r)
        ≤ A.μ (Metric.ball y (d*A.ρ^n)) := measure_mono (Metric.ball_subset_ball hn1)
      _ ≤ _ := level n y
      _ ≤ (ENNReal.ofReal (A.ρ^s))^n := pow_le_pow_left' hweight n
      _ = ENNReal.ofReal ((A.ρ^n)^s) := by
        rw [← ENNReal.ofReal_pow (Real.rpow_nonneg A.pos.le s),Real.rpow_pow_comm A.pos.le]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (pow_nonneg A.pos.le _) hn2 hs.le)
  · have h1 : 1 ≤ (d*A.ρ)⁻¹*r := by
      rw [rel,le_div_iff₀ hdρ,one_mul]
      exact (mul_le_of_le_one_right hd.le A.small.le).trans (le_of_not_ge hrd)
    calc _ ≤ 1 := prob_le_one
         _ = ENNReal.ofReal ((1:ℝ)^s) := by simp
         _ ≤ _ := ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow zero_le_one h1 hs.le)

/-- The reciprocal pushes a probability on any bounded set avoiding zero to a
Frostman law. This also applies when the support contains both signs. -/
theorem reciprocal_ball_growth (μ : Measure ℝ) {H C s : ℝ} (hH : 0 < H)
    (support : ∀ᵐ x ∂μ, x ≠ 0 ∧ |x| ≤ H)
    (growth : ∀ y r, 0 < r → μ (Metric.ball y r) ≤ ENNReal.ofReal (C*r^s)) :
    ∀ y r, 0 < r → μ.map (fun x : ℝ => x⁻¹) (Metric.ball y r) ≤
      ENNReal.ofReal ((C*(2*H^2)^s)*r^s) := by
  intro y r hr
  rw [Measure.map_apply (by fun_prop) Metric.isOpen_ball.measurableSet]
  let P (x : ℝ) := x ≠ 0 ∧ |x| ≤ H ∧ x⁻¹ ∈ Metric.ball y r
  by_cases ex : ∃ x, P x
  · obtain ⟨a,hna,ha,hab⟩ := ex
    have contain : ((fun x : ℝ => x⁻¹) ⁻¹' Metric.ball y r) ≤ᵐ[μ]
        Metric.ball a (2*H^2*r) := by
      filter_upwards [support] with x hx hxb
      have ht : |x⁻¹-a⁻¹| < 2*r := by
        have hh := dist_triangle_right x⁻¹ a⁻¹ y
        rw [Real.dist_eq] at hh
        linarith [Metric.mem_ball.mp hxb,Metric.mem_ball.mp hab]
      have eq : |x-a| = |x⁻¹-a⁻¹| * (|x| * |a|) := by
        rw [← abs_mul,← abs_mul,abs_sub_comm x a]
        congr 1
        field_simp [hx.1,hna]
      change x ∈ Metric.ball a (2*H^2*r)
      rw [Metric.mem_ball,Real.dist_eq,eq]
      calc _ ≤ |x⁻¹-a⁻¹| * (H*H) := mul_le_mul_of_nonneg_left
            (mul_le_mul hx.2 ha (abs_nonneg _) hH.le) (abs_nonneg _)
           _ < 2*r*(H*H) := mul_lt_mul_of_pos_right ht (mul_pos hH hH)
           _ = _ := by ring
    refine (measure_mono_ae contain).trans ((growth a _ (by positivity)).trans_eq ?_)
    rw [Real.mul_rpow (by positivity : (0:ℝ) ≤ 2*H^2) hr.le,mul_assoc]
  · have zero : μ ((fun x : ℝ => x⁻¹) ⁻¹' Metric.ball y r) = 0 := by
      apply measure_mono_null_ae (t := (∅ : Set ℝ)) _ measure_empty
      filter_upwards [support] with x hx hxb
      exact (ex ⟨x,hx.1,hx.2,hxb⟩).elim
    rw [zero]
    exact bot_le

noncomputable def Axis.gradient (A : Axis) := A.μ.map (fun x : ℝ => x⁻¹)

instance (A : Axis) : IsProbabilityMeasure A.gradient :=
  Measure.isProbabilityMeasure_map (by fun_prop : Measurable fun x : ℝ => x⁻¹).aemeasurable

theorem Axis.gradient_growth (A : Axis) {s : ℝ} (hs : 0 < s) (hroot : 1/2 ≤ A.ρ^s) :
    ∃ C > 0, ∀ y r, 0 < r → A.gradient (Metric.ball y r) ≤ ENNReal.ofReal (C*r^s) := by
  obtain ⟨C,hC,hg⟩ := A.ball_growth hs hroot
  have hH := A.away.trans A.wide
  have aeK : ∀ᵐ x ∂A.μ, x ∈ Icc A.lo A.hi := (mem_ae_iff_prob_eq_one measurableSet_Icc).2 A.mass
  refine ⟨C*(2*A.hi^2)^s,mul_pos hC (Real.rpow_pos_of_pos (by positivity) s),
    reciprocal_ball_growth A.μ hH ?_ hg⟩
  filter_upwards [aeK] with x hx
  exact ⟨(A.away.trans_le hx.1).ne',by rw [abs_of_pos (A.away.trans_le hx.1)]; exact hx.2⟩

private theorem common_growth {k : ℕ} (A : Fin (k+1) → Axis) :
    ∃ s : ℝ, 0 < s ∧ ∃ C : ℝ≥0, ∀ i y r, 0 < r →
      (A i).gradient (Metric.ball y r) ≤ ENNReal.ofReal ((C:ℝ)*r^s) := by
  have hnear : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ i, 1/2 < (A i).ρ^s := by
    apply Filter.eventually_all.mpr
    intro i
    have hlim : ContinuousAt (fun t : ℝ => (A i).ρ^t) 0 :=
      continuousAt_const.rpow continuousAt_id (Or.inl (A i).pos.ne')
    exact ((hlim.tendsto.eventually (lt_mem_nhds (by norm_num : (1/2:ℝ) < (A i).ρ^(0:ℝ))))).filter_mono
      nhdsWithin_le_nhds
  have hpositive : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s := self_mem_nhdsWithin
  obtain ⟨s,hs,hroot⟩ := (hpositive.and hnear).exists
  choose c hc hg using fun i => (A i).gradient_growth hs (hroot i).le
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ c Finset.univ_nonempty
  refine ⟨s,hs,⟨c j,(hc j).le⟩,fun i y r hr => (hg i y r hr).trans ?_⟩
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hj i (Finset.mem_univ _))
    (Real.rpow_nonneg hr.le s))

private theorem small_radius (B : ℕ) (g : ℝ) {s : ℝ} (hs : 0 < s) :
    ∃ r > 0, r < 1 ∧ (B:ℝ)*(r/g)^s < 1 := by
  have hc : ContinuousAt (fun r : ℝ => (B:ℝ)*(r/g)^s) 0 := by
    apply continuousAt_const.mul
    exact (Real.continuous_rpow_const hs.le).continuousAt.comp
      (continuousAt_id.div_const g)
  have hv : (B:ℝ)*((0:ℝ)/g)^s < 1 := by simp [Real.zero_rpow hs.ne']
  have hnear := (hc.tendsto.eventually (gt_mem_nhds hv)).filter_mono
    (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
  have h1 := (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono
    (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
  have hpositive : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  exact (hpositive.and (h1.and hnear)).exists

private def cut {ι : Type*} {m : ℕ} (w : Fin m → ι) (d : ℕ) := (List.ofFn w).take d

private theorem exists_cut {ι : Type*} [Nonempty ι] (l : List ι) {m d : ℕ}
    (hl : l.length = d) (hm : d ≤ m) : ∃ w : Fin m → ι, cut w d = l := by
  classical
  let p := l ++ List.replicate (m-d) (Classical.arbitrary ι)
  have hp : p.length = m := by simp [p,hl]; omega
  let w (j : Fin m) := p.get (j.cast hp.symm)
  have hfull : List.ofFn w = p := by
    apply List.ext_getElem
    · simp [hp]
    · intro i h₁ h₂
      simp [w,List.get_eq_getElem]
  refine ⟨w,?_⟩
  simp only [cut,hfull,p,← hl,List.take_left]

/-- The word counts, coordinate gap, interval-mass exponent and exponential rate
are derived from the systems. Phases can be dependent. A clock consumes at most
D*n letters in each coordinate at level n. The aspect multipliers are at least one. -/
theorem ae_physical_word_separation {T : Type*} [MeasurableSpace T] (phase : Measure T)
    [IsProbabilityMeasure phase] {k : ℕ} (A : Fin (k+1) → Axis) (D : ℕ)
    (depth : ℕ → T → Fin (k+1) → ℕ) (aspect : T → Fin (k+1) → ℝ)
    (dm : ∀ n i, Measurable (fun θ => depth n θ i))
    (am : ∀ i, Measurable (fun θ => aspect θ i))
    (db : ∀ n ≥ 1, ∀ θ i, depth n θ i ≤ D*n) (ab : ∀ θ i, 1 ≤ aspect θ i) :
    ∃ r > 0, r < 1 ∧ ∀ᵐ v ∂Measure.pi (fun i => (A i).gradient), ∀ᵐ θ ∂phase,
      ∀ᶠ n in atTop, ∀ u w : (i : Fin (k+1)) → List (Fin (A i).N),
      (∀ i, (u i).length = depth n θ i) → (∀ i, (w i).length = depth n θ i) → u ≠ w →
      r^n ≤ |∑ i, aspect θ i*((A i).word (u i) 0-(A i).word (w i) 0)*v i| := by
  classical
  choose c hc hc1 hgap using fun i => (A i).word_gap
  obtain ⟨g,hg,gmin⟩ := common_pos c hc
  have g1 : g ≤ 1 := (gmin 0).trans (hc1 0)
  let W (n : ℕ) := (i : Fin (k+1)) → Fin (D*n) → Fin (A i).N
  let count (n : ℕ) := Fintype.card (W n × W n)
  let B := ((∏ i, (A i).N)^D)^2
  have count_bound (n : ℕ) : count n ≤ B^n := by
    change Fintype.card (W n × W n) ≤ _
    simp only [Fintype.card_prod,W,Fintype.card_pi,Fintype.card_fin,Finset.prod_const,
      Finset.card_univ]
    rw [Finset.prod_pow,← sq]
    dsimp only [B]; simp only [← pow_mul]
    exact le_of_eq (congrArg (fun e : ℕ => (∏ i, (A i).N)^e) (by ring))
  let pair (n : ℕ) := (Fintype.equivFin (W n × W n)).symm
  let words (n : ℕ) (j : Fin (count n)) (θ : T) (i : Fin (k+1)) :=
    (cut ((pair n j).1 i) (depth n θ i), cut ((pair n j).2 i) (depth n θ i))
  let coef (n : ℕ) (j : Fin (count n)) (θ : T) (i : Fin (k+1)) := aspect θ i *
    ((A i).word (words n j θ i).1 0 - (A i).word (words n j θ i).2 0)
  have hm (n j i) : Measurable (fun θ => coef n j θ i) := by
    apply (am i).mul
    exact (measurable_of_countable (fun d : ℕ =>
      (A i).word (cut ((pair n j).1 i) d) 0 - (A i).word (cut ((pair n j).2 i) d) 0)).comp (dm n i)
  obtain ⟨s,hs,C,marginal⟩ := common_growth A
  obtain ⟨r,hr,hr1,hrate⟩ := small_radius B (g^D) hs
  refine ⟨r,hr,hr1,?_⟩
  have sep := ae_exponential_projected_separation phase (fun i => (A i).gradient) count B
    count_bound coef hm (g^D) r s (pow_pos hg D) hr C hrate marginal
  filter_upwards [sep] with v hv
  filter_upwards [hv] with θ hθ
  filter_upwards [hθ,eventually_ge_atTop 1] with n hn hpos
  intro u w hu hw hne
  have inst (i : Fin (k+1)) : Nonempty (Fin (A i).N) := ⟨⟨0,by have := (A i).many; omega⟩⟩
  choose a ha using fun i => exists_cut (u i) (hu i) (db n hpos θ i)
  choose b hb using fun i => exists_cut (w i) (hw i) (db n hpos θ i)
  let j := (pair n).symm (a,b)
  have eval (i) : coef n j θ i = aspect θ i*((A i).word (u i) 0-(A i).word (w i) 0) := by
    simp [coef,words,j,ha i,hb i]
  simp_rw [← eval]
  apply hn j
  obtain ⟨i,hi⟩ : ∃ i, u i ≠ w i := by simpa [funext_iff] using hne
  have he := (hu i).trans (hw i).symm
  have diff : (A i).word (u i) (A i).lo - (A i).word (w i) (A i).lo =
      (A i).word (u i) 0 - (A i).word (w i) 0 := by
    have hy := (A i).word_sub (u i) (A i).lo 0
    rw [he] at hy
    linarith only [hy,(A i).word_sub (w i) (A i).lo 0]
  refine ⟨i,?_⟩
  rw [eval,abs_mul,abs_of_nonneg (zero_le_one.trans (ab _ _)),← diff,← pow_mul]
  calc g^(D*n) ≤ g^(u i).length := pow_le_pow_of_le_one hg.le g1 (hu i ▸ db n hpos θ i)
       _ ≤ (c i)^(u i).length := pow_le_pow_left₀ hg.le (gmin i) _
       _ ≤ _ := (hgap i _ _ he hi).trans (le_mul_of_one_le_left (abs_nonneg _) (ab _ _))

/-- The manuscript's clock, in original letters: one block consists of M letters.
Fixing the reserved letters restricts the word pairs in this conclusion. -/
theorem ae_clock_word_separation {T : Type*} [MeasurableSpace T] (phase : Measure T)
    [IsProbabilityMeasure phase] {k : ℕ} (A : Fin (k+1) → Axis) (M : ℕ) (hM : 0 < M)
    (a : ℝ) (θ : T → Fin (k+1) → ℝ) (hm : ∀ i, Measurable (fun t => θ t i))
    (hθ : ∀ t i, θ t i ∈ Ico (0:ℝ) 1) :
    let L := fun i => -Real.log ((A i).ρ^M)
    ∃ r > 0, r < 1 ∧ ∀ᵐ v ∂Measure.pi (fun i => (A i).gradient), ∀ᵐ t ∂phase,
      ∀ᶠ n : ℕ in atTop, ∀ u w : (i : Fin (k+1)) → List (Fin (A i).N),
      (∀ i, (u i).length = M*⌊θ t i + n*(a/L i)⌋₊) →
      (∀ i, (w i).length = M*⌊θ t i + n*(a/L i)⌋₊) → u ≠ w →
      r^n ≤ |∑ i, Real.exp (L i*θ t i)*((A i).word (u i) 0-(A i).word (w i) 0)*v i| := by
  intro L
  classical
  let P := Finset.univ.sup (fun i => ⌈a/L i⌉₊)
  have bound (i) : a/L i ≤ (P:ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast Finset.le_sup (f := fun i => ⌈a/L i⌉₊) (Finset.mem_univ i))
  apply ae_physical_word_separation phase A (M*(1+P))
  · intro n i
    exact measurable_const.mul (Nat.measurable_floor.comp ((hm i).add measurable_const))
  · intro i
    exact Real.continuous_exp.measurable.comp (measurable_const.mul (hm i))
  · intro n hn t i
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    apply Nat.floor_le_of_le
    push_cast
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [(hθ t i).2,mul_le_mul_of_nonneg_left (bound i) (Nat.cast_nonneg n)]
  · intro t i
    apply Real.one_le_exp
    have hL : 0 < L i := neg_pos.mpr (Real.log_neg (pow_pos (A i).pos _) (pow_lt_one₀
      (A i).pos.le (A i).small hM.ne'))
    exact mul_nonneg hL.le (hθ t i).1

#print axioms axis_of_uniform
#print axioms Axis.exists_gap
#print axioms Axis.word_gap
#print axioms Axis.ball_growth
#print axioms reciprocal_ball_growth
#print axioms Axis.gradient_growth
#print axioms ae_physical_word_separation
#print axioms ae_clock_word_separation

end BanajiYu.Continue45
