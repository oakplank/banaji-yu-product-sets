import NativeMapCompat
import HomogeneousPieces
import SetSubsystem
import Packing
import FractalGeometry.Hutchinson

/-!
Review of the set conjecture (Banaji–Yu 4.5): reduction to the homogeneous case.

`HomogeneousSetTheorem` is Conjecture 4.5 for systems whose maps share one positive
ratio and have pairwise disjoint images of a compact interval of positive reals.
`HomogeneousMeasureTheorem` is the density statement for the equal-weight laws of the
same systems. Neither is proved here. The theorems below prove

  HomogeneousMeasureTheorem → HomogeneousSetTheorem → Conjecture45.

The second implication is the subsystem lemma (Banaji–Yu, Lemma 4.15) for arbitrary
overlaps and reflections. It involves no measures.
-/

open Set Filter MeasureTheory FractalGeometry
open scoped NNReal ENNReal BigOperators Topology

namespace BanajiYu.Review45

open BanajiYu

/-- An attractor of `N ≥ 2` maps `x ↦ ρ x + b i` with one ratio `0 < ρ < 1`. The maps
carry a compact interval of positive reals into itself with pairwise disjoint images. -/
def IsHomogeneousSeparatedAttractor (K : Set ℝ) (N : ℕ) (ρ : ℝ) : Prop :=
  2 ≤ N ∧ 0 < ρ ∧ ρ < 1 ∧ ∃ (b : Fin N → ℝ) (lo hi : ℝ), 0 < lo ∧ lo < hi ∧
    (∀ i, MapsTo (fun x => ρ*x + b i) (Icc lo hi) (Icc lo hi)) ∧
    (∀ i j, i ≠ j → Disjoint ((fun x => ρ*x + b i) '' Icc lo hi)
      ((fun x => ρ*x + b j) '' Icc lo hi)) ∧
    K.Nonempty ∧ IsCompact K ∧ K ⊆ Icc lo hi ∧ K = ⋃ i, (fun x => ρ*x + b i) '' K

/-- A probability on the same interval that is stationary for the same maps with
equal weights `1/N`. -/
def IsUniformHomogeneousLaw (μ : Measure ℝ) (N : ℕ) (ρ : ℝ) : Prop :=
  2 ≤ N ∧ 0 < ρ ∧ ρ < 1 ∧ ∃ (b : Fin N → ℝ) (lo hi : ℝ), 0 < lo ∧ lo < hi ∧
    (∀ i, MapsTo (fun x => ρ*x + b i) (Icc lo hi) (Icc lo hi)) ∧
    (∀ i j, i ≠ j → Disjoint ((fun x => ρ*x + b i) '' Icc lo hi)
      ((fun x => ρ*x + b j) '' Icc lo hi)) ∧
    IsProbabilityMeasure μ ∧ μ (Icc lo hi) = 1 ∧
    μ = ∑ i, (N : ℝ≥0∞)⁻¹ • μ.map (fun x => ρ*x + b i)

/-- Conjecture 4.5 for homogeneous separated systems. The quotient of logarithms is the
similarity dimension of such a system. This statement is not proved in this package. -/
def HomogeneousSetTheorem : Prop :=
  ∀ (n : ℕ) (K : Fin n → Set ℝ) (N : Fin n → ℕ) (ρ : Fin n → ℝ),
    (∀ i, IsHomogeneousSeparatedAttractor (K i) (N i) (ρ i)) →
    1 < ∑ i, Real.log (N i) / Real.log (1/ρ i) →
    0 < volume (arithmeticProduct K)

/-- The density statement for equal-weight laws of homogeneous separated systems. It is
the case of the measure theorem that the set manuscript uses. This statement is not
proved in this package. -/
def HomogeneousMeasureTheorem : Prop :=
  ∀ (n : ℕ) (μ : Fin n → Measure ℝ) (N : Fin n → ℕ) (ρ : Fin n → ℝ),
    (∀ i, IsUniformHomogeneousLaw (μ i) (N i) (ρ i)) →
    1 < ∑ i, Real.log (N i) / Real.log (1/ρ i) →
    productLaw μ ≪ volume

/-- Two cylinders near the two ends give two maps of one positive slope. The words
`0101` and `1010` have the same slope, which is a square. -/
private theorem two_equal_pieces {A : Set ℝ} {a₀ b₀ a₁ b₁ : ℝ}
    (h0 : a₀ ≠ 0) (h1 : a₁ ≠ 0) (hs0 : |a₀| ≤ 1/4) (hs1 : |a₁| ≤ 1/4)
    (hA0 : MapsTo (fun y => a₀*y+b₀) A A) (hA1 : MapsTo (fun y => a₁*y+b₁) A A)
    (hU0 : MapsTo (fun y => a₀*y+b₀) (Icc 0 1) (Icc 0 1))
    (hU1 : MapsTo (fun y => a₁*y+b₁) (Icc 0 1) (Icc 0 1))
    (hn0 : ∀ y ∈ Icc (0:ℝ) 1, |a₀*y+b₀-0| ≤ 1/4)
    (hn1 : ∀ y ∈ Icc (0:ℝ) 1, |a₁*y+b₁-1| ≤ 1/4) :
    ∃ (ρ : ℝ) (b : Fin 2 → ℝ), 0 < ρ ∧ ρ < 1 ∧
      (∀ i, MapsTo (fun y => ρ*y + b i) A A) ∧
      (∀ i, MapsTo (fun y => ρ*y + b i) (Icc 0 1) (Icc 0 1)) ∧
      ∀ i j, i ≠ j → ∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1,
        1/2 ≤ |ρ*u + b i - (ρ*v + b j)| := by
  let β₀ := a₀*(a₁*(a₀*b₁+b₀)+b₁)+b₀
  let β₁ := a₁*(a₀*(a₁*b₀+b₁)+b₀)+b₁
  let ρ := (a₀*a₁)^2
  let b (i : Fin 2) : ℝ := if (i:ℕ) = 0 then β₀ else β₁
  have e0 (y : ℝ) : ρ*y + β₀ = a₀*(a₁*(a₀*(a₁*y+b₁)+b₀)+b₁)+b₀ := by
    simp only [ρ, β₀]; ring
  have e1 (y : ℝ) : ρ*y + β₁ = a₁*(a₀*(a₁*(a₀*y+b₀)+b₁)+b₀)+b₁ := by
    simp only [ρ, β₁]; ring
  have maps (D : Set ℝ) (m0 : MapsTo (fun y => a₀*y+b₀) D D)
      (m1 : MapsTo (fun y => a₁*y+b₁) D D) (i : Fin 2) : MapsTo (fun y => ρ*y + b i) D D := by
    intro y hy
    by_cases hi : (i:ℕ) = 0
    · change ρ*y + b i ∈ D
      simp only [b, hi, if_true]
      rw [e0]
      exact m0 (m1 (m0 (m1 hy)))
    · change ρ*y + b i ∈ D
      simp only [b, hi, if_false]
      rw [e1]
      exact m1 (m0 (m1 (m0 hy)))
  have hρ : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := by
    have h : |a₀*a₁| ≤ 1/16 := by
      rw [abs_mul]
      calc |a₀| * |a₁| ≤ (1/4)*(1/4) := mul_le_mul hs0 hs1 (abs_nonneg _) (by norm_num)
        _ = 1/16 := by norm_num
    have h2 : ρ = |a₀*a₁|^2 := by simp only [ρ, sq_abs]
    rw [h2]
    nlinarith [abs_nonneg (a₀*a₁)]
  refine ⟨ρ, b, hρ, hρ1, maps A hA0 hA1, maps _ hU0 hU1, ?_⟩
  intro i j hij u hu v hv
  have low (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) : |a₀*y+b₀| ≤ 1/4 := by simpa using hn0 y hy
  have high (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) : 3/4 ≤ a₁*y+b₁ := by
    have := (abs_le.mp (hn1 y hy)).1
    linarith
  by_cases hi : (i:ℕ) = 0 <;> by_cases hj : (j:ℕ) = 0
  · exact absurd (Fin.ext (hi.trans hj.symm)) hij
  · simp only [b, hi, hj, if_true, if_false]
    rw [e0, e1, abs_sub_comm]
    have hl := (abs_le.mp (low _ (hU1 (hU0 (hU1 hu))))).2
    have hh := high _ (hU0 (hU1 (hU0 hv)))
    exact (le_abs_self _).trans' (by linarith)
  · simp only [b, hi, hj, if_true, if_false]
    rw [e0, e1]
    have hl := (abs_le.mp (low _ (hU1 (hU0 (hU1 hv))))).2
    have hh := high _ (hU0 (hU1 (hU0 hu)))
    exact (le_abs_self _).trans' (by linarith)
  · exact absurd (Fin.ext (by omega)) hij

/-- A normalized invariant set, with arbitrary overlaps and reflections, carries a
system of maps with one positive ratio and separated images of the unit interval. Its
similarity dimension exceeds any prescribed number below the Hausdorff dimension. The
alternative `t = 0` produces two maps without any dimension hypothesis. -/
private theorem exists_homogeneous_normalized {A : Set ℝ} (hA : SelfSimilarSet A)
    (h0 : 0 ∈ A) (h1 : 1 ∈ A) (hu : A ⊆ Icc 0 1) {t : ℝ≥0}
    (ht : (t:ℝ≥0∞) < dimH A ∨ t = 0) :
    ∃ (N : ℕ) (ρ g : ℝ) (b : Fin N → ℝ), 2 ≤ N ∧ 0 < ρ ∧ ρ < 1 ∧ 0 < g ∧
      (∀ i, MapsTo (fun y => ρ*y + b i) A A) ∧
      (∀ i, MapsTo (fun y => ρ*y + b i) (Icc 0 1) (Icc 0 1)) ∧
      (∀ i j, i ≠ j → ∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1,
        g ≤ |ρ*u + b i - (ρ*v + b j)|) ∧
      1 < (N:ℝ) * ρ^(t:ℝ) := by
  classical
  obtain ⟨S, he⟩ := hA.2.2
  obtain ⟨j, _⟩ := mem_iUnion.mp (he.le h0)
  have : Nonempty (Fin S.count) := ⟨j⟩
  let m := Finset.univ.inf' Finset.univ_nonempty (fun i => |S.slope i|)
  let q := Finset.univ.sup' Finset.univ_nonempty (fun i => |S.slope i|)
  have hm : 0 < m := (Finset.lt_inf'_iff _).2 fun i _ => (S.contracting i).1
  have hq : q < 1 := (Finset.sup'_lt_iff _).2 fun i _ => (S.contracting i).2
  have hmin (i) : m ≤ |S.slope i| := Finset.inf'_le _ (Finset.mem_univ i)
  have hmax (i) : |S.slope i| ≤ q := Finset.le_sup' (fun j => |S.slope j|) (Finset.mem_univ i)
  have hm1 := (hmin j).trans (S.contracting j).2.le
  have hq0 : 0 < q := (S.contracting j).1.trans_le (hmax j)
  have hcarry (i) (x : ℝ) (hx : x ∈ A) : S.act i x ∈ A :=
    he.ge (mem_iUnion.mpr ⟨i,x,hx,rfl⟩)
  have mapsUnit (i) : MapsTo (S.act i) (Icc 0 1) (Icc 0 1) := by
    intro x hx
    have hz := hu (hcarry i 0 h0)
    have ho := hu (hcarry i 1 h1)
    simp only [Similarities.act, mul_zero, zero_add, mul_one] at hz ho ⊢
    rcases le_total 0 (S.slope i) with hp|hp
    · constructor <;> nlinarith [hx.1, hx.2, hz.1, ho.2, mul_nonneg hp hx.1,
        mul_nonneg hp (sub_nonneg.mpr hx.2)]
    · constructor <;> nlinarith [hx.1, hx.2, ho.1, hz.2, mul_nonpos_of_nonpos_of_nonneg hp hx.1,
        mul_nonpos_of_nonpos_of_nonneg hp (sub_nonneg.mpr hx.2)]
  have hlq : 0 < Real.log (1/q) := Real.log_pos ((one_lt_div hq0).mpr hq)
  rcases ht with hdim | rfl
  · obtain ⟨s', hts', hs'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hdim
    have hts : (t:ℝ) < s' := by exact_mod_cast hts'
    let k := S.count
    have hk : 0 < (k:ℝ) := Nat.cast_pos.mpr j.pos
    let e : ℝ := ((s':ℝ) - t)/2
    let γ : ℝ := e / k
    have he0 : 0 < e := by dsimp only [e]; linarith
    have hγ : 0 < γ := div_pos he0 hk
    let W : ℝ := m^2/4
    have hW : 0 < W := by dsimp only [W]; positivity
    let D : ℝ := (4:ℝ)^γ * (1/(γ * Real.log (1/q)) + 2)
    have hD : 0 < D := by dsimp only [D]; positivity
    let Kc : ℝ := D^k * (W^(t:ℝ))⁻¹
    have hKc : 0 < Kc := by dsimp only [Kc]; positivity
    obtain ⟨r, F, hr, hr1, hsub, hsep, hbig⟩ :=
      exists_large_separated_net hA.2.1 hs' Kc (δ := 1) zero_lt_one
    have hrr : (0:ℝ) < r := hr
    have hri : (r:ℝ) < 1 := hr1
    have hne : F.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      simp at hbig
      linarith
    have hsep' : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → (r:ℝ) < |x - y| := by
      intro x hx y hy hxy
      have hcent := hsep (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) hxy
      simpa only [edist_dist, Real.dist_eq, ← ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_lt_ofReal_iff_of_nonneg r.coe_nonneg] using hcent
    -- the stopping depth and its comparison with a small negative power of r
    let X : ℝ := Real.log (4/r) / Real.log (1/q)
    have hlog4 : 0 ≤ Real.log (4/(r:ℝ)) :=
      Real.log_nonneg (by rw [le_div_iff₀ hrr]; linarith)
    have hX : 0 ≤ X := div_nonneg hlog4 hlq.le
    let L : ℕ := ⌈X⌉₊
    have hL : q^L ≤ (r:ℝ)/4 := by
      have h1 : Real.log (4/(r:ℝ)) ≤ L * Real.log (1/q) := by
        have := Nat.le_ceil X
        rwa [div_le_iff₀ hlq] at this
      have h2 : Real.log (q^L) ≤ Real.log ((r:ℝ)/4) := by
        rw [Real.log_pow, Real.log_div hrr.ne' (by norm_num)]
        rw [Real.log_div (by norm_num) hrr.ne', one_div, Real.log_inv] at h1
        linarith
      exact (Real.log_le_log_iff (pow_pos hq0 L) (by positivity)).mp h2
    have hP : (1:ℝ) ≤ (4:ℝ)^γ * (r:ℝ)^(-γ) := by
      have h4 : (1:ℝ) ≤ (4:ℝ)^γ := Real.one_le_rpow (by norm_num) hγ.le
      have hrγ : (1:ℝ) ≤ (r:ℝ)^(-γ) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hrr hri.le (neg_nonpos.mpr hγ.le)
      nlinarith
    have hLD : (L:ℝ) + 1 ≤ D * (r:ℝ)^(-γ) := by
      have hceil : (L:ℝ) < X + 1 := Nat.ceil_lt_add_one hX
      have hlogle : Real.log (4/(r:ℝ)) ≤ (4:ℝ)^γ * (r:ℝ)^(-γ) / γ := by
        have := Real.log_le_rpow_div (show (0:ℝ) ≤ 4/(r:ℝ) by positivity) hγ
        rwa [Real.div_rpow (by norm_num) hrr.le, div_eq_mul_inv ((4:ℝ)^γ),
          ← Real.rpow_neg hrr.le] at this
      have hXle : X ≤ (4:ℝ)^γ * (r:ℝ)^(-γ) / (γ * Real.log (1/q)) := by
        dsimp only [X]
        rw [div_le_div_iff₀ hlq (mul_pos hγ hlq)]
        have := mul_le_mul_of_nonneg_right hlogle (mul_pos hγ hlq).le
        calc Real.log (4/(r:ℝ)) * (γ * Real.log (1/q))
            ≤ (4:ℝ)^γ * (r:ℝ)^(-γ) / γ * (γ * Real.log (1/q)) := this
          _ = (4:ℝ)^γ * (r:ℝ)^(-γ) * Real.log (1/q) := by field_simp
      calc (L:ℝ) + 1 ≤ X + 2 := by linarith
        _ ≤ (4:ℝ)^γ * (r:ℝ)^(-γ) / (γ * Real.log (1/q)) + 2 * ((4:ℝ)^γ * (r:ℝ)^(-γ)) := by
            linarith
        _ = D * (r:ℝ)^(-γ) := by dsimp only [D]; ring
    have hpow : ((L:ℝ)+1)^k ≤ D^k * (r:ℝ)^(-e) := by
      have h1 : ((L:ℝ)+1)^k ≤ (D * (r:ℝ)^(-γ))^k :=
        pow_le_pow_left₀ (by positivity) hLD k
      have h2 : ((r:ℝ)^(-γ))^k = (r:ℝ)^(-e) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hrr.le]
        congr 1
        dsimp only [γ]
        field_simp
      rwa [mul_pow, h2] at h1
    obtain ⟨N, ρ, b, hcard, hρlow, hρpos, hρup, hmA, hmU, hgap⟩ :=
      exists_homogeneous_pieces S he hu mapsUnit hm hm1 hq0.le hmin hmax hrr hri hL F hne
        hsub hsep'
    have hmain : 1 < (N:ℝ) * ρ^(t:ℝ) := by
      have hrt : 0 < (r:ℝ)^(t:ℝ) := Real.rpow_pos_of_pos hrr _
      have hDk : 0 < D^k := pow_pos hD k
      have hWt : 0 < W^(t:ℝ) := Real.rpow_pos_of_pos hW _
      have hstep : (F.card:ℝ) * (r:ℝ)^(s':ℝ) ≤ (N:ℝ) * D^k * (r:ℝ)^(t:ℝ) := by
        have hexp : (r:ℝ)^(-e) * (r:ℝ)^(s':ℝ) = (r:ℝ)^(t:ℝ) * (r:ℝ)^e := by
          rw [← Real.rpow_add hrr, ← Real.rpow_add hrr]
          congr 1
          dsimp only [e]
          ring
        have hre : (r:ℝ)^e ≤ 1 := Real.rpow_le_one hrr.le hri.le he0.le
        calc (F.card:ℝ) * (r:ℝ)^(s':ℝ)
            ≤ ((N:ℝ) * ((L:ℝ)+1)^k) * (r:ℝ)^(s':ℝ) :=
              mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg hrr.le _)
          _ ≤ ((N:ℝ) * (D^k * (r:ℝ)^(-e))) * (r:ℝ)^(s':ℝ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg N)) (Real.rpow_nonneg hrr.le _)
          _ = (N:ℝ) * D^k * ((r:ℝ)^(-e) * (r:ℝ)^(s':ℝ)) := by ring
          _ = (N:ℝ) * D^k * ((r:ℝ)^(t:ℝ) * (r:ℝ)^e) := by rw [hexp]
          _ ≤ (N:ℝ) * D^k * ((r:ℝ)^(t:ℝ) * 1) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hre hrt.le) (by positivity)
          _ = (N:ℝ) * D^k * (r:ℝ)^(t:ℝ) := by ring
      have hlt : D^k * (W^(t:ℝ))⁻¹ < (N:ℝ) * D^k * (r:ℝ)^(t:ℝ) := hbig.trans_le hstep
      have hlt2 : (W^(t:ℝ))⁻¹ < (N:ℝ) * (r:ℝ)^(t:ℝ) := by
        have : D^k * (W^(t:ℝ))⁻¹ < D^k * ((N:ℝ) * (r:ℝ)^(t:ℝ)) := by
          calc D^k * (W^(t:ℝ))⁻¹ < (N:ℝ) * D^k * (r:ℝ)^(t:ℝ) := hlt
            _ = D^k * ((N:ℝ) * (r:ℝ)^(t:ℝ)) := by ring
        exact lt_of_mul_lt_mul_left this hDk.le
      have hone : 1 < (N:ℝ) * (W * (r:ℝ))^(t:ℝ) := by
        rw [Real.mul_rpow hW.le hrr.le]
        have := mul_lt_mul_of_pos_right hlt2 hWt
        rw [inv_mul_cancel₀ hWt.ne'] at this
        calc (1:ℝ) < (N:ℝ) * (r:ℝ)^(t:ℝ) * W^(t:ℝ) := this
          _ = (N:ℝ) * (W^(t:ℝ) * (r:ℝ)^(t:ℝ)) := by ring
      have hmono : (W * (r:ℝ))^(t:ℝ) ≤ ρ^(t:ℝ) :=
        Real.rpow_le_rpow (by positivity) (by dsimp only [W]; linarith) t.coe_nonneg
      exact hone.trans_le (mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg N))
    have hN : 2 ≤ N := by
      have hρ1' : ρ^(t:ℝ) ≤ 1 := Real.rpow_le_one hρpos.le (by linarith) t.coe_nonneg
      have : (1:ℝ) < N := by
        calc (1:ℝ) < (N:ℝ) * ρ^(t:ℝ) := hmain
          _ ≤ (N:ℝ) * 1 := mul_le_mul_of_nonneg_left hρ1' (Nat.cast_nonneg N)
          _ = N := mul_one _
      exact_mod_cast this
    exact ⟨N, ρ, (r:ℝ)/2, b, hN, hρpos, by linarith, by positivity, hmA, hmU, hgap, hmain⟩
  · obtain ⟨L, hL⟩ : ∃ L : ℕ, q^L ≤ (1/4:ℝ) := by
      obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq).eventually_lt_const
        (show (0:ℝ) < 1/4 by norm_num)).exists
      exact ⟨n, hn.le⟩
    obtain ⟨_, b₀, a₀, -, -, hl0, hs0, hA0, hU0, hn0⟩ :=
      exists_small_positive_word S he hu mapsUnit hm hq0.le hmin hmax h0
        (show (1/4:ℝ) < 1 by norm_num) hL
    obtain ⟨_, b₁, a₁, -, -, hl1, hs1, hA1, hU1, hn1⟩ :=
      exists_small_positive_word S he hu mapsUnit hm hq0.le hmin hmax h1
        (show (1/4:ℝ) < 1 by norm_num) hL
    have ha0 : a₀ ≠ 0 := abs_pos.mp ((mul_pos hm (by norm_num)).trans_le hl0)
    have ha1 : a₁ ≠ 0 := abs_pos.mp ((mul_pos hm (by norm_num)).trans_le hl1)
    obtain ⟨ρ, b, hρ, hρ1, hmA, hmU, hgap⟩ :=
      two_equal_pieces ha0 ha1 hs0 hs1 hA0 hA1 hU0 hU1 hn0 hn1
    exact ⟨2, ρ, 1/2, b, le_rfl, hρ, hρ1, by norm_num, hmA, hmU, hgap, by simp⟩

/-- The attractor of maps preserving a closed set that contains the origin lies in
that set. -/
private theorem attractor_subset_closed {n : ℕ} [Nonempty (Fin n)] (T : System (Fin n))
    {A : Set ℝ} (hA : IsClosed A) (h0 : 0 ∈ A) (hmap : ∀ i, MapsTo (T.map i) A A) :
    Hutchinson.attractorSet T ⊆ A := by
  rintro _ ⟨ω, rfl⟩
  have hiter (k : ℕ) : MapsTo (Hutchinson.wordMap T ω k) A A := by
    induction k with
    | zero => exact mapsTo_id _
    | succ k ih => exact ih.comp (hmap _)
  exact hA.mem_of_tendsto (Hutchinson.tendsto_codeSeq T ω)
    (Eventually.of_forall fun k => hiter k h0)

/-- A system on the unit interval with one ratio and separated first-level images,
moved by `x ↦ a x + lo` to the interval from `lo` to `lo + a`. Its attractor there is a
homogeneous separated attractor in the sense above. -/
theorem isHomogeneousSeparatedAttractor_image {N : ℕ} [Nonempty (Fin N)]
    (T : System (Fin N)) {ρ g : ℝ} (hN : 2 ≤ N) (hratio : ∀ i, T.ratio i = ρ) (hg : 0 < g)
    (hgap : ∀ i j, i ≠ j → ∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1,
      g ≤ |T.map i u - T.map j v|)
    {lo a : ℝ} (hlo : 0 < lo) (ha : 0 < a) :
    IsHomogeneousSeparatedAttractor ((fun x => a*x+lo) '' Hutchinson.attractorSet T) N ρ := by
  have hρ : 0 < ρ := hratio ⟨0, by omega⟩ ▸ T.ratio_pos _
  have hρ1 : ρ < 1 := hratio ⟨0, by omega⟩ ▸ T.ratio_lt_one _
  have hmap (i : Fin N) (y : ℝ) : T.map i y = ρ*y + T.shift i := by
    rw [System.map, hratio]
  let K' := Hutchinson.attractorSet T
  have hK'U : K' ⊆ Icc 0 1 := Hutchinson.attractorSet_subset_Icc T
  let φ : ℝ → ℝ := fun x => a*x+lo
  let b' (i : Fin N) : ℝ := a*T.shift i + lo*(1-ρ)
  have hconj (i : Fin N) (y : ℝ) : ρ*(φ y) + b' i = φ (T.map i y) := by
    rw [hmap]; simp only [φ, b']; ring
  have hφU {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) : φ y ∈ Icc lo (lo+a) := by
    constructor
    · change lo ≤ a*y+lo
      nlinarith [hy.1, mul_nonneg ha.le hy.1]
    · change a*y+lo ≤ lo+a
      nlinarith [hy.2]
  have hpull {x : ℝ} (hx : x ∈ Icc lo (lo+a)) : ∃ y ∈ Icc (0:ℝ) 1, φ y = x := by
    refine ⟨(x-lo)/a, ⟨div_nonneg (sub_nonneg.mpr hx.1) ha.le,
      (div_le_one ha).2 (by linarith [hx.2])⟩, ?_⟩
    change a*((x-lo)/a)+lo = x
    field_simp
    ring
  have hinv : φ '' K' = ⋃ i, (fun x => ρ*x + b' i) '' (φ '' K') := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy' : y ∈ ⋃ i, T.map i '' K' := (Hutchinson.attractorSet_eq_iUnion T).le hy
      obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.mp hy'
      exact mem_iUnion.mpr ⟨i, φ w, ⟨w, hw, rfl⟩, hconj i w⟩
    · intro hz
      obtain ⟨i, _, ⟨w, hw, rfl⟩, rfl⟩ := mem_iUnion.mp hz
      refine ⟨T.map i w, ?_, (hconj i w).symm⟩
      exact (Hutchinson.attractorSet_eq_iUnion T).ge (mem_iUnion.mpr ⟨i, w, hw, rfl⟩)
  refine ⟨hN, hρ, hρ1, b', lo, lo+a, hlo, by linarith, ?_, ?_,
    (Hutchinson.attractorSet_nonempty T).image _,
    (Hutchinson.isCompact_attractorSet T).image (by fun_prop), ?_, hinv⟩
  · intro i x hx
    obtain ⟨y, hy, rfl⟩ := hpull hx
    change ρ*(φ y) + b' i ∈ Icc lo (lo+a)
    rw [hconj]
    exact hφU (T.mapsTo i hy)
  · intro i j hij
    rw [Set.disjoint_left]
    rintro z ⟨x, hx, rfl⟩ ⟨x', hx', heq⟩
    obtain ⟨y, hy, rfl⟩ := hpull hx
    obtain ⟨y', hy', rfl⟩ := hpull hx'
    change ρ*(φ y') + b' j = ρ*(φ y) + b' i at heq
    rw [hconj, hconj] at heq
    have hcancel : T.map j y' = T.map i y := by
      have h : a*(T.map j y') + lo = a*(T.map i y) + lo := heq
      exact mul_left_cancel₀ ha.ne' (add_right_cancel h)
    have := hgap i j hij y hy y' hy'
    rw [hcancel, sub_self, abs_zero] at this
    linarith
  · rintro _ ⟨y, hy, rfl⟩
    exact hφU (hK'U hy)

#print axioms isHomogeneousSeparatedAttractor_image

/-- Banaji–Yu, Lemma 4.15, with the dimension loss made explicit. Every admissible
set contains, up to one sign, the attractor of a homogeneous separated system on a
positive interval whose similarity dimension is within `ε` of its Hausdorff dimension.
Overlaps, reflections and unequal ratios in the original system are allowed. -/
theorem exists_homogeneous_subset {A₀ : Set ℝ} (hA₀ : SelfSimilarSet A₀) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (K : Set ℝ) (c : ℝ) (N : ℕ) (ρ : ℝ), IsHomogeneousSeparatedAttractor K N ρ ∧ c ≠ 0 ∧
      (c * ·) '' K ⊆ A₀ ∧ (dimH A₀).toReal - ε < Real.log N / Real.log (1/ρ) := by
  obtain ⟨B, c, hB, hBpos, hdimB, hc, hcsub⟩ := exists_positive_selfSimilar_copy hA₀
  obtain ⟨lo, hlo⟩ := hB.2.1.exists_isLeast hB.1
  obtain ⟨hi, hhi⟩ := hB.2.1.exists_isGreatest hB.1
  have hlen : lo < hi := by
    apply lt_of_le_of_ne (hlo.2 hhi.1)
    intro eq
    obtain ⟨S, he⟩ := hB.2.2
    apply S.noCommonFixedPoint
    refine ⟨lo, fun i => ?_⟩
    have hm : S.act i lo ∈ B := he.ge (mem_iUnion.mpr ⟨i,lo,hlo.1,rfl⟩)
    exact le_antisymm ((hhi.2 hm).trans eq.ge) (hlo.2 hm)
  let a := hi-lo
  have ha : 0 < a := sub_pos.mpr hlen
  let A := (fun z : ℝ => a⁻¹*z + (-a⁻¹*lo)) '' B
  have hA : SelfSimilarSet A := hB.affine_image (inv_ne_zero ha.ne') _
  have hd : dimH A = dimH B := dimH_affine_image B (inv_ne_zero ha.ne') _
  have hnorm (z : ℝ) : a⁻¹*z + (-a⁻¹*lo) = (z-lo)/a := by
    rw [div_eq_mul_inv]; ring
  have h0 : 0 ∈ A := ⟨lo, hlo.1, (hnorm lo).trans (by simp)⟩
  have h1 : 1 ∈ A := ⟨hi, hhi.1, (hnorm hi).trans (div_self ha.ne')⟩
  have hu : A ⊆ Icc 0 1 := by
    rintro _ ⟨z,hz,rfl⟩
    change a⁻¹*z + (-a⁻¹*lo) ∈ Icc 0 1
    rw [hnorm]
    exact ⟨div_nonneg (sub_nonneg.mpr (hlo.2 hz)) ha.le,
      (div_le_one ha).2 (sub_le_sub_right (hhi.2 hz) lo)⟩
  have hback : A ⊆ (fun x : ℝ => a*x+lo) ⁻¹' B := by
    rintro _ ⟨z,hz,rfl⟩
    change a*(a⁻¹*z+(-a⁻¹*lo))+lo ∈ B
    rw [hnorm, ← mul_div_assoc, mul_div_cancel_left₀ (z-lo) ha.ne', sub_add_cancel]
    exact hz
  let d := (dimH B).toReal
  have hex : ∃ t : ℝ≥0, ((t:ℝ≥0∞) < dimH A ∨ t=0) ∧ d-ε < (t:ℝ) := by
    by_cases hz : d = 0
    · exact ⟨0, Or.inr rfl, by simpa [hz] using hε⟩
    · have hdpos : 0 < d := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hz)
      obtain ⟨v,hlo',hhi'⟩ := exists_between (max_lt (sub_lt_self d hε) hdpos)
      let t : ℝ≥0 := ⟨v, ((le_max_right _ _).trans_lt hlo').le⟩
      refine ⟨t, Or.inl ?_, (le_max_left _ _).trans_lt hlo'⟩
      apply (ENNReal.toReal_lt_toReal ENNReal.coe_ne_top (Real.dimH_ne_top A)).mp
      rw [ENNReal.coe_toReal, hd]
      exact hhi'
  obtain ⟨t, ht, hεt⟩ := hex
  obtain ⟨N, ρ, g, b, hN, hρ, hρ1, hg, hmA, hmU, hgap, hbig⟩ :=
    exists_homogeneous_normalized hA h0 h1 hu ht
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  let T : System (Fin N) := {
    ratio := fun _ => ρ, shift := b, ratio_pos := fun _ => hρ, ratio_lt_one := fun _ => hρ1
    mapsTo := hmU }
  let K' := Hutchinson.attractorSet T
  have hK'A : K' ⊆ A := attractor_subset_closed T hA.2.1.isClosed h0 hmA
  let K := (fun x : ℝ => a*x+lo) '' K'
  have hlopos : 0 < lo := hBpos hlo.1
  have hKB : K ⊆ B := by
    rintro _ ⟨y, hy, rfl⟩
    exact hback (hK'A hy)
  have hattr : IsHomogeneousSeparatedAttractor K N ρ :=
    isHomogeneousSeparatedAttractor_image T hN (fun _ => rfl) hg hgap hlopos ha
  have hcne : c ≠ 0 := by rcases hc with h | h <;> rw [h] <;> norm_num
  have hsubA : (c * ·) '' K ⊆ A₀ := (image_mono hKB).trans hcsub
  have hdimlt : (t:ℝ) < Real.log N / Real.log (1/ρ) := by
    have hNpos : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hlogρ : 0 < Real.log (1/ρ) := Real.log_pos ((one_lt_div hρ).mpr hρ1)
    rw [lt_div_iff₀ hlogρ]
    have hpos : 0 < Real.log ((N:ℝ) * ρ^(t:ℝ)) := Real.log_pos hbig
    rw [Real.log_mul hNpos.ne' (Real.rpow_pos_of_pos hρ _).ne', Real.log_rpow hρ] at hpos
    rw [one_div, Real.log_inv]
    linarith
  refine ⟨K, c, N, ρ, hattr, hcne, hsubA, ?_⟩
  rw [← hdimB]
  exact hεt.trans hdimlt

#print axioms exists_homogeneous_subset

/-- The set conjecture follows from its homogeneous separated case. -/
theorem conjecture45_of_homogeneousSetTheorem (h : HomogeneousSetTheorem) : Conjecture45 := by
  classical
  intro n A hA hdim
  let D : ℝ := ∑ i, (dimH (A i)).toReal
  have finiteSum : (∑ i, dimH (A i)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun i _ => Real.dimH_ne_top (A i)
  have hD : 1 < D := by
    have h := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top finiteSum).2 hdim
    simpa [D, ENNReal.toReal_sum (fun i _ => Real.dimH_ne_top (A i))] using h
  let ε := (D-1)/((n:ℝ)+1)
  have hε : 0 < ε := div_pos (sub_pos.mpr hD) (by positivity)
  choose K c N ρ hK hc hsub hκ using fun i => exists_homogeneous_subset (hA i) hε
  have hsum : 1 < ∑ i, Real.log (N i) / Real.log (1/ρ i) := by
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
      (fun i _ => (hκ i).le)
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hsum
    change D - n*ε ≤ _ at hsum
    have heq : ε*((n:ℝ)+1) = D-1 := div_mul_cancel₀ _ (by positivity)
    nlinarith
  have hlen := h n K N ρ hK hsum
  have hsubprod : arithmeticProduct K ⊆ ((∏ i, c i) * ·) ⁻¹' arithmeticProduct A := by
    rintro t ⟨x, hx, rfl⟩
    exact ⟨fun i => c i*x i, fun i _ => hsub i ⟨x i, hx i (Set.mem_univ i), rfl⟩,
      Finset.prod_mul_distrib⟩
  apply pos_iff_ne_zero.mpr
  intro hz
  have hnull : volume (((∏ i, c i) * ·) ⁻¹' arithmeticProduct A) = 0 := by
    rw [Real.volume_preimage_mul_left (Finset.prod_ne_zero_iff.mpr fun i _ => hc i), hz,
      mul_zero]
  exact hlen.ne' (measure_mono_null hsubprod hnull)

#print axioms conjecture45_of_homogeneousSetTheorem

theorem IsHomogeneousSeparatedAttractor.isCompact {K : Set ℝ} {N : ℕ} {ρ : ℝ}
    (hK : IsHomogeneousSeparatedAttractor K N ρ) : IsCompact K := by
  obtain ⟨-, -, -, b, lo, hi, -, -, -, -, -, hcomp, -, -⟩ := hK
  exact hcomp

/-- Every homogeneous separated attractor carries the equal-weight stationary law of
its own maps. The law is the Hutchinson measure of the normalized system, and the
attractor is identified by the uniqueness of the invariant compact set. -/
private theorem exists_uniform_law {K : Set ℝ} {N : ℕ} {ρ : ℝ}
    (hK : IsHomogeneousSeparatedAttractor K N ρ) :
    ∃ μ : Measure ℝ, IsUniformHomogeneousLaw μ N ρ ∧ IsProbabilityMeasure μ ∧ μ K = 1 := by
  obtain ⟨hN, hρ, hρ1, b, lo, hi, hlo, hlen, hmaps, hdisj, hne, hcomp, hsub, hinv⟩ := hK
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  let a := hi - lo
  have ha : 0 < a := sub_pos.mpr hlen
  let φ : ℝ → ℝ := fun x => a*x+lo
  have hφm : Measurable φ := by fun_prop
  let β (i : Fin N) : ℝ := (b i - lo*(1-ρ))/a
  have hconj (i : Fin N) (y : ℝ) : ρ*(φ y) + b i = φ (ρ*y + β i) := by
    simp only [φ, β]; field_simp; ring
  have hφU {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) : φ y ∈ Icc lo hi := by
    constructor
    · change lo ≤ a*y+lo
      nlinarith [hy.1, mul_nonneg ha.le hy.1]
    · change a*y+lo ≤ hi
      have : a*y ≤ a := by nlinarith [hy.2]
      dsimp only [a] at this ⊢
      linarith
  have hUφ {y : ℝ} (hy : φ y ∈ Icc lo hi) : y ∈ Icc (0:ℝ) 1 := by
    have h1 : lo ≤ a*y+lo := hy.1
    have h2 : a*y+lo ≤ hi := hy.2
    constructor
    · by_contra hneg
      have := mul_neg_of_pos_of_neg ha (not_le.mp hneg)
      linarith
    · by_contra hbig
      have : a*1 < a*y := mul_lt_mul_of_pos_left (not_le.mp hbig) ha
      dsimp only [a] at this h2
      linarith
  have hφinj {y y' : ℝ} (h : φ y = φ y') : y = y' :=
    mul_left_cancel₀ ha.ne' (add_right_cancel h)
  have hφsurj (z : ℝ) : φ ((z-lo)/a) = z := by
    change a*((z-lo)/a)+lo = z
    field_simp
    ring
  let T : System (Fin N) := {
    ratio := fun _ => ρ, shift := β, ratio_pos := fun _ => hρ, ratio_lt_one := fun _ => hρ1
    mapsTo := fun i y hy => hUφ (hconj i y ▸ hmaps i (hφU hy)) }
  have hTmap (i : Fin N) (y : ℝ) : T.map i y = ρ*y + β i := rfl
  let s : ℝ := Real.log N / Real.log (1/ρ)
  have hNpos : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlogρ : 0 < Real.log (1/ρ) := Real.log_pos ((one_lt_div hρ).mpr hρ1)
  have hρs : ρ^s = (N:ℝ)⁻¹ := by
    rw [Real.rpow_def_of_pos hρ, ← Real.exp_log (inv_pos.mpr hNpos), Real.log_inv]
    congr 1
    have hinvlog : Real.log (1/ρ) = -Real.log ρ := by rw [one_div, Real.log_inv]
    have hne' : Real.log ρ ≠ 0 := by
      intro h0
      rw [hinvlog, h0] at hlogρ
      simp at hlogρ
    dsimp only [s]
    rw [hinvlog]
    field_simp
  have hdim : T.IsDimension s := by
    change ∑ _i : Fin N, ρ^s = 1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hρs,
      mul_inv_cancel₀ hNpos.ne']
  obtain ⟨μ', hμ'⟩ : ∃ μ', μ' = Hutchinson.naturalMeasure T s := ⟨_, rfl⟩
  have hnat : T.IsNatural (Hutchinson.attractorSet T) s μ' :=
    hμ' ▸ Hutchinson.isNatural_naturalMeasure T hdim
  have hprob' : IsProbabilityMeasure μ' := hnat.isProbability
  -- the pulled back set is the attractor of the normalized system
  let K₁ : Set ℝ := φ ⁻¹' K
  have hK₁img : K₁ = (fun z : ℝ => (z-lo)/a) '' K := by
    ext y
    constructor
    · intro hy
      refine ⟨φ y, hy, ?_⟩
      change (a*y+lo-lo)/a = y
      rw [add_sub_cancel_right, mul_div_cancel_left₀ y ha.ne']
    · rintro ⟨z, hz, rfl⟩
      change φ ((z-lo)/a) ∈ K
      rwa [hφsurj]
  have hK₁ : T.IsAttractor K₁ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hK₁img]
      exact hcomp.image (by fun_prop)
    · rw [hK₁img]
      exact hne.image _
    · intro y hy
      exact hUφ (hsub hy)
    · ext y
      constructor
      · intro hy
        have hy' : φ y ∈ ⋃ i, (fun x => ρ*x + b i) '' K := hinv.le hy
        obtain ⟨i, z, hz, hzy⟩ := mem_iUnion.mp hy'
        refine mem_iUnion.mpr ⟨i, (z-lo)/a, ?_, ?_⟩
        · change φ ((z-lo)/a) ∈ K
          rwa [hφsurj]
        · apply hφinj
          rw [hTmap, ← hconj, hφsurj]
          exact hzy
      · intro hy
        obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.mp hy
        change φ (T.map i w) ∈ K
        rw [hTmap, ← hconj, hinv]
        exact mem_iUnion.mpr ⟨i, φ w, hw, rfl⟩
  have hK₁eq : K₁ = Hutchinson.attractorSet T := Hutchinson.eq_attractorSet T hK₁
  let μ := μ'.map φ
  have hprob : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hφm.aemeasurable
  have hmass : μ K = 1 := by
    change μ'.map φ K = 1
    rw [Measure.map_apply hφm hcomp.isClosed.measurableSet]
    change μ' K₁ = 1
    rw [hK₁eq, ← prob_compl_eq_zero_iff (Hutchinson.measurableSet_attractorSet T)]
    exact hnat.support
  have hIcc : μ (Icc lo hi) = 1 :=
    le_antisymm prob_le_one (hmass ▸ measure_mono hsub)
  have hw (i : Fin N) : ENNReal.ofReal (T.ratio i ^ s) = (N:ℝ≥0∞)⁻¹ := by
    change ENNReal.ofReal (ρ ^ s) = _
    rw [hρs, ENNReal.ofReal_inv_of_pos hNpos, ENNReal.ofReal_natCast]
  have hstat : μ = ∑ i, (N:ℝ≥0∞)⁻¹ • μ.map (fun x => ρ*x + b i) := by
    have hself := hnat.selfSimilar
    have hTm (i : Fin N) : Measurable (T.map i) := T.measurable_map i
    have hbm (i : Fin N) : Measurable (fun x : ℝ => ρ*x + b i) := by fun_prop
    change μ'.map φ = ∑ i, (N:ℝ≥0∞)⁻¹ • (μ'.map φ).map (fun x => ρ*x + b i)
    conv_lhs => rw [hself, Measure.map_finset_sum' hφm.aemeasurable]
    apply Finset.sum_congr rfl
    intro i _
    rw [Measure.map_smul _ hφm.aemeasurable, Measure.map_map hφm (hTm i),
      Measure.map_map (hbm i) hφm, hw]
    congr 2
    funext y
    exact (hconj i y).symm
  exact ⟨μ, ⟨hN, hρ, hρ1, b, lo, hi, hlo, hlen, hmaps, hdisj, hprob, hIcc, hstat⟩, hprob, hmass⟩

/-- The density statement for equal-weight laws gives the homogeneous set statement:
a probability with a density cannot be carried by a null compact set. -/
theorem homogeneousSetTheorem_of_measureTheorem (h : HomogeneousMeasureTheorem) :
    HomogeneousSetTheorem := by
  intro n K N ρ hK hsum
  choose μ hμ hprob hmass using fun i => exists_uniform_law (hK i)
  have : ∀ i, IsProbabilityMeasure (μ i) := hprob
  exact arithmeticProduct_positive_of_ac K μ (fun i => (hK i).isCompact) hmass
    (h n μ N ρ hμ hsum)

/-- The whole chain. The hypothesis is the one analytic statement that the package
does not prove. This theorem is a reduction and proves no instance of the conjecture. -/
theorem conjecture45_of_homogeneousMeasureTheorem (h : HomogeneousMeasureTheorem) :
    Conjecture45 :=
  conjecture45_of_homogeneousSetTheorem (homogeneousSetTheorem_of_measureTheorem h)

#print axioms homogeneousSetTheorem_of_measureTheorem
#print axioms conjecture45_of_homogeneousMeasureTheorem

end BanajiYu.Review45
