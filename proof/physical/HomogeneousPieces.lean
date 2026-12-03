import ProductMeasures
import Mathlib.Analysis.SpecificLimits.Basic

/-!
Review of the set conjecture (Banaji–Yu 4.5): equal-ratio pieces.

The set manuscript applies its measure theorem to subsystems whose maps all have one
common positive ratio. The pieces chosen in `SmallPieces.lean` have ratios anywhere in
an interval. This file records how often each generator occurs in the word of a piece.
Pieces with equal counts have exactly equal slopes, and the counts take few values.
-/

open Set Filter
open scoped BigOperators Topology

namespace BanajiYu.Review45

open BanajiYu

/-- Near each point of an invariant set there is a cylinder of prescribed size. Its
slope is the product of the generator slopes, with the multiplicity of each generator
recorded and bounded by the stopping depth. No orientation is imposed here. -/
theorem exists_small_positive_word {A : Set ℝ} (S : Similarities)
    (hfix : A = ⋃ i, S.act i '' A) (hunit : A ⊆ Icc 0 1)
    (mapsUnit : ∀ i, MapsTo (S.act i) (Icc 0 1) (Icc 0 1))
    {m q : ℝ} (hm : 0 < m) (hq : 0 ≤ q)
    (hmin : ∀ i, m ≤ |S.slope i|) (hmax : ∀ i, |S.slope i| ≤ q)
    {x h : ℝ} (hx : x ∈ A) (hh1 : h < 1) {L : ℕ} (hL : q^L ≤ h) :
    ∃ (c : Fin S.count → ℕ) (b a : ℝ), a = ∏ j, S.slope j ^ c j ∧ (∀ j, c j ≤ L) ∧
      m*h ≤ |a| ∧ |a| ≤ h ∧ MapsTo (fun y => a*y+b) A A ∧
      MapsTo (fun y => a*y+b) (Icc 0 1) (Icc 0 1) ∧
      ∀ y ∈ Icc 0 1, |a*y+b-x| ≤ h := by
  classical
  have preserves (i) : MapsTo (S.act i) A A := by
    intro z hz
    rw [hfix]
    exact mem_iUnion.mpr ⟨i,z,hz,rfl⟩
  have peel (z : A) : ∃ (i : Fin S.count) (w : A), S.act i w = (z : ℝ) := by
    have hz := hfix.le z.property
    obtain ⟨i, y, hy, he⟩ := mem_iUnion.mp hz
    exact ⟨i, ⟨y, hy⟩, he⟩
  choose letter parent pre using peel
  let z (n : ℕ) : A := parent^[n] ⟨x, hx⟩
  let i (n : ℕ) := letter (z n)
  let p (n : ℕ) := ∏ k ∈ Finset.range n, S.slope (i k)
  have hstep (n : ℕ) : S.act (i n) (z (n+1)) = (z n : ℝ) := by
    simpa [z, i, Function.iterate_succ_apply'] using pre (z n)
  have hps (n : ℕ) : p (n+1) = p n * S.slope (i n) := Finset.prod_range_succ _ _
  let F (n : ℕ) (y : ℝ) := x + p n * (y - z n)
  have hrec (n : ℕ) (u : ℝ) : F (n+1) u = F n (S.act (i n) u) := by
    have hs := hstep n
    change S.slope (i n) * (z (n+1) : ℝ) + S.offset (i n) = z n at hs
    simp only [F, hps, Similarities.act]
    rw [← hs]
    ring
  have iterate_maps (D : Set ℝ) (carry : ∀ j, MapsTo (S.act j) D D) (n : ℕ) :
      MapsTo (F n) D D := by
    induction n with
    | zero =>
      intro y hy
      simpa [F, p, z] using hy
    | succ n ih =>
      intro y hy
      rw [hrec]
      exact ih (carry (i n) hy)
  have upper (n : ℕ) : |p n| ≤ q^n := by
    induction n with
    | zero => simp [p]
    | succ n ih =>
      rw [hps, abs_mul, pow_succ]
      exact mul_le_mul ih (hmax _) (abs_nonneg _) (pow_nonneg hq _)
  have found : ∃ n : ℕ, |p n| ≤ h := ⟨L, (upper L).trans hL⟩
  let k := Nat.find found
  have stop : |p k| ≤ h := Nat.find_spec found
  have kL : k ≤ L := Nat.find_min' found ((upper L).trans hL)
  have kne : k ≠ 0 := by
    intro hzero
    simp [hzero, p, hh1.not_ge] at stop
  have lower : m*h ≤ |p k| := by
    obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero kne
    have hprev : h < |p l| := lt_of_not_ge (Nat.find_min found (by omega : l < k))
    rw [hl, hps, abs_mul, mul_comm m h]
    exact mul_le_mul hprev.le (hmin _) hm.le (abs_nonneg _)
  have near (y : ℝ) (hy : y ∈ Icc 0 1) : |F k y - x| ≤ h := by
    have hz := hunit (z k).property
    have hyd : |y - (z k : ℝ)| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hy.1, hz.2], by linarith [hy.2, hz.1]⟩
    simp only [F, add_sub_cancel_left, abs_mul]
    exact (mul_le_mul_of_nonneg_left hyd (abs_nonneg _)).trans (by simpa using stop)
  let c (j : Fin S.count) : ℕ := ((Finset.range k).filter (fun l => i l = j)).card
  have hc : p k = ∏ j, S.slope j ^ c j := by
    change ∏ l ∈ Finset.range k, S.slope (i l) = _
    rw [← Finset.prod_fiberwise (Finset.range k) i (fun l => S.slope (i l))]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Finset.prod_congr rfl (fun l hl => by rw [(Finset.mem_filter.mp hl).2]),
      Finset.prod_const]
  have hcL (j : Fin S.count) : c j ≤ L :=
    ((Finset.card_filter_le _ _).trans_eq (Finset.card_range k)).trans kL
  have he : (fun y : ℝ => p k*y+(x-p k*z k)) = F k := by
    funext y
    dsimp only [F]
    ring
  refine ⟨c, x - p k*z k, p k, hc, hcL, lower, stop, ?_, ?_, ?_⟩
  · rw [he]
    exact iterate_maps A preserves k
  · rw [he]
    exact iterate_maps _ mapsUnit k
  · intro y hy
    have := near y hy
    rwa [← he] at this

#print axioms exists_small_positive_word

/-- Many separated centers give many separated pieces with one common positive
slope. The loss in the number of pieces is polynomial in the stopping depth, since
the slope is determined by the multiplicities of the generators. A reversed common
slope is corrected by one fixed reversing generator. -/
theorem exists_homogeneous_pieces {A : Set ℝ} (S : Similarities)
    (hfix : A = ⋃ i, S.act i '' A) (hunit : A ⊆ Icc 0 1)
    (mapsUnit : ∀ i, MapsTo (S.act i) (Icc 0 1) (Icc 0 1))
    {m q : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (hq : 0 ≤ q)
    (hmin : ∀ i, m ≤ |S.slope i|) (hmax : ∀ i, |S.slope i| ≤ q)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) {L : ℕ} (hL : q^L ≤ r/4)
    (F : Finset ℝ) (hne : F.Nonempty) (hsub : (F : Set ℝ) ⊆ A)
    (hsep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → r < |x - y|) :
    ∃ (N : ℕ) (ρ : ℝ) (b : Fin N → ℝ), (F.card : ℝ) ≤ N * ((L:ℝ)+1)^S.count ∧
      m^2*(r/4) ≤ ρ ∧ 0 < ρ ∧ ρ ≤ r/4 ∧
      (∀ i, MapsTo (fun y => ρ*y + b i) A A) ∧
      (∀ i, MapsTo (fun y => ρ*y + b i) (Icc 0 1) (Icc 0 1)) ∧
      ∀ i j, i ≠ j → ∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1,
        r/2 ≤ |ρ*u + b i - (ρ*v + b j)| := by
  classical
  have hh : 0 < r/4 := by positivity
  have hh1 : r/4 < 1 := by linarith
  have preserves (i) : MapsTo (S.act i) A A := by
    intro z hz
    rw [hfix]
    exact mem_iUnion.mpr ⟨i,z,hz,rfl⟩
  choose c b a ha hcL hlow hup hA hU near using fun x : F =>
    exists_small_positive_word S hfix hunit mapsUnit hm hq hmin hmax
      (hsub x.property) hh1 hL
  let τ (x : F) : Fin S.count → Fin (L+1) := fun j => ⟨c x j, Nat.lt_succ_of_le (hcL x j)⟩
  obtain ⟨τ₀, -, hbig⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Fin S.count → Fin (L+1)))
    (fun y => (Finset.univ.filter (fun x : F => τ x = y)).card) Finset.univ_nonempty
  let Φ : Finset F := Finset.univ.filter (fun x : F => τ x = τ₀)
  have hcard : F.card ≤ Φ.card * (L+1)^S.count := by
    calc F.card = (Finset.univ : Finset F).card := by simp
      _ = ∑ y : Fin S.count → Fin (L+1), (Finset.univ.filter (fun x : F => τ x = y)).card :=
          Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ (τ x))
      _ ≤ ∑ _y : Fin S.count → Fin (L+1), Φ.card :=
          Finset.sum_le_sum fun y _ => hbig y (Finset.mem_univ y)
      _ = Φ.card * (L+1)^S.count := by simp [mul_comm]
  have hΦpos : 0 < Φ.card := by
    rcases Nat.eq_zero_or_pos Φ.card with h0 | h0
    · rw [h0, zero_mul] at hcard
      exact absurd (Finset.card_pos.mpr hne) (by omega)
    · exact h0
  let a₀ : ℝ := ∏ j, S.slope j ^ (τ₀ j : ℕ)
  have hcommon (x : F) (hxΦ : x ∈ Φ) : a x = a₀ := by
    rw [ha x]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hτ : τ x = τ₀ := (Finset.mem_filter.mp hxΦ).2
    have hj : (τ x j : ℕ) = (τ₀ j : ℕ) := by rw [hτ]
    exact congrArg (S.slope j ^ ·) hj
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp hΦpos
  have hlow₀ : m*(r/4) ≤ |a₀| := hcommon x₀ hx₀ ▸ hlow x₀
  have hup₀ : |a₀| ≤ r/4 := hcommon x₀ hx₀ ▸ hup x₀
  have ha₀ : a₀ ≠ 0 := abs_pos.mp ((mul_pos hm hh).trans_le hlow₀)
  -- one fixed map that corrects the orientation of the common slope
  obtain ⟨s, o, hsign, hsm, hs1, hsA, hsU⟩ : ∃ s o : ℝ, 0 < a₀*s ∧ m ≤ |s| ∧ |s| ≤ 1 ∧
      MapsTo (fun y => s*y+o) A A ∧ MapsTo (fun y => s*y+o) (Icc 0 1) (Icc 0 1) := by
    rcases lt_or_gt_of_ne ha₀ with hneg | hpos
    · obtain ⟨j, hj⟩ : ∃ j, S.slope j < 0 := by
        by_contra! hall
        exact hneg.not_ge (Finset.prod_nonneg fun j _ => pow_nonneg (hall j) _)
      exact ⟨S.slope j, S.offset j, mul_pos_of_neg_of_neg hneg hj, hmin j,
        (S.contracting j).2.le, preserves j, mapsUnit j⟩
    · refine ⟨1, 0, by simpa using hpos, by simpa using hm1, by simp, ?_, ?_⟩ <;>
      · intro y hy
        simpa using hy
  let e := Φ.equivFin
  let pt (i : Fin Φ.card) : F := (e.symm i : Φ)
  have hpt (i : Fin Φ.card) : pt i ∈ Φ := (e.symm i).property
  have hρabs : |a₀*s| = a₀*s := abs_of_pos hsign
  have hlin (i : Fin Φ.card) (y : ℝ) :
      a₀*s*y + (a₀*o + b (pt i)) = a (pt i) * (s*y+o) + b (pt i) := by
    rw [hcommon (pt i) (hpt i)]
    ring
  refine ⟨Φ.card, a₀*s, fun i => a₀*o + b (pt i), ?_, ?_, hsign, ?_, ?_, ?_, ?_⟩
  · have hcast : (F.card : ℝ) ≤ ((Φ.card * (L+1)^S.count : ℕ) : ℝ) := by exact_mod_cast hcard
    simpa using hcast
  · rw [← hρabs, abs_mul]
    calc m^2*(r/4) = (m*(r/4))*m := by ring
      _ ≤ |a₀| * |s| := mul_le_mul hlow₀ hsm hm.le (abs_nonneg _)
  · rw [← hρabs, abs_mul]
    calc |a₀| * |s| ≤ (r/4)*1 := mul_le_mul hup₀ hs1 (abs_nonneg _) hh.le
      _ = r/4 := mul_one _
  · intro i y hy
    change a₀*s*y + (a₀*o + b (pt i)) ∈ A
    rw [hlin]
    exact hA (pt i) (hsA hy)
  · intro i y hy
    change a₀*s*y + (a₀*o + b (pt i)) ∈ Icc 0 1
    rw [hlin]
    exact hU (pt i) (hsU hy)
  · intro i j hij u hu v hv
    have hne' : ((pt i : F) : ℝ) ≠ ((pt j : F) : ℝ) := by
      intro heq
      apply hij
      have h1 : pt i = pt j := Subtype.ext heq
      have h2 : e.symm i = e.symm j := Subtype.ext h1
      exact e.symm.injective h2
    have hd := hsep _ (pt i).property _ (pt j).property hne'
    have h1 := near (pt i) (s*u+o) (hsU hu)
    have h2 := near (pt j) (s*v+o) (hsU hv)
    rw [hlin i u, hlin j v]
    have h1' := abs_le.mp h1
    have h2' := abs_le.mp h2
    by_contra hlt
    have h3 := abs_lt.mp (not_le.mp hlt)
    have hclose : |((pt i : F) : ℝ) - ((pt j : F) : ℝ)| < r :=
      abs_lt.mpr ⟨by linarith [h1'.1, h1'.2, h2'.1, h2'.2, h3.1, h3.2],
        by linarith [h1'.1, h1'.2, h2'.1, h2'.2, h3.1, h3.2]⟩
    exact (lt_irrefl r) (hd.trans hclose)

#print axioms exists_homogeneous_pieces

end BanajiYu.Review45
