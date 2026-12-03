import HomogeneousReduction
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-! A finite set criterion on the physical product. At each scale it is enough
to exhibit occupied cells for affine approximations on actual cylinder boxes.
The number of cells times their width must stay positive on a subsequence. -/

open Set Filter MeasureTheory
open scoped BigOperators ENNReal Topology

namespace BanajiYu.Continue45

/-- The physical product and its first order expansion at a nonzero anchor. -/
noncomputable def productTangent {n : ℕ} (a x : Fin n → ℝ) : ℝ :=
  (∏ i, a i) * (1 + ∑ i, (x i - a i) / a i)

private theorem relative_remainder {ι : Type*} (s : Finset ι) (u : ι → ℝ)
    {h : ℝ} (hh : 0 ≤ h) (hh1 : h ≤ 1) (hu : ∀ i, |u i| ≤ h) :
    |(∏ i ∈ s, (1 + u i)) - (1 + ∑ i ∈ s, u i)| ≤
      ((2:ℝ)^s.card - 1 - s.card) * h^2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let E := (∏ j ∈ s, (1 + u j)) - (1 + ∑ j ∈ s, u j)
    have he : |E| ≤ ((2:ℝ)^s.card - 1 - s.card) * h^2 := ih
    have hs : |∑ j ∈ s, u j| ≤ s.card * h := calc
      _ ≤ ∑ j ∈ s, |u j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ s, h := Finset.sum_le_sum fun j _ => hu j
      _ = _ := by simp
    have hone : |1 + u i| ≤ 2 :=
      (abs_add_le _ _).trans (by simpa using (show 1 + |u i| ≤ 2 by linarith [hu i]))
    have prodBound := mul_le_mul hone he (abs_nonneg E) (by norm_num : (0:ℝ) ≤ 2)
    have cross := mul_le_mul (hu i) hs (abs_nonneg _) hh
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.card_insert_of_notMem hi,
      Nat.cast_add, Nat.cast_one, pow_succ]
    calc
      _ = |(1 + u i) * E + u i * (∑ j ∈ s, u j)| := by dsimp [E]; congr 1; ring
      _ ≤ |1 + u i| * |E| + |u i| * |∑ j ∈ s, u j| := by
        simpa only [abs_mul] using abs_add_le ((1 + u i) * E) (u i * ∑ j ∈ s, u j)
      _ ≤ _ := by nlinarith only [prodBound,cross]

/-- The error bound allows unequal widths, any signs, and any finite number
of coordinates. The two-coordinate constant is sharp. -/
theorem product_tangent_error {n : ℕ} (a x : Fin n → ℝ) (ha : ∀ i, a i ≠ 0)
    {h : ℝ} (hh : 0 ≤ h) (hh1 : h ≤ 1) (hx : ∀ i, |(x i-a i)/a i| ≤ h) :
    |(∏ i, x i) - productTangent a x| ≤ |∏ i, a i| * (((2:ℝ)^n-1-n) * h^2) := by
  let u (i : Fin n) := (x i-a i)/a i
  have hprod : (∏ i, x i) = (∏ i, a i) * ∏ i, (1+u i) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    dsimp [u]
    field_simp [ha i]
    ring
  rw [hprod, productTangent, ← mul_sub, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  simpa only [Finset.card_univ, Fintype.card_fin, u] using
    relative_remainder (Finset.univ : Finset (Fin n)) u hh hh1 hx

def gridCell (r : ℝ) (j : ℤ) : Set ℝ := Ico ((j:ℝ)*r) (((j:ℝ)+1)*r)

private theorem grid_disjoint {r : ℝ} (hr : 0 < r) {i j : ℤ} (hij : i ≠ j) :
    Disjoint (gridCell r i) (gridCell r j) := by
  have ordered (a b : ℤ) (hab : a < b) : Disjoint (gridCell r a) (gridCell r b) := by
    have h : (a:ℝ)+1 ≤ b := by exact_mod_cast (show a+1 ≤ b by omega)
    exact Set.disjoint_left.mpr fun x hax hbx =>
      (not_lt_of_ge (hbx.1.trans' (mul_le_mul_of_nonneg_right h hr.le))) hax.2
  exact (lt_or_gt_of_ne hij).elim (ordered i j) (fun h => (ordered j i h).symm)

/-- At a single scale the entire cell lies near the compact target whenever
one value in the cell lies near a target point. -/
theorem occupied_grid_bound {F : Set ℝ} {r e : ℝ} (hr : 0 < r) (I : Finset ℤ)
    (hit : ∀ j ∈ I, ∃ y ∈ gridCell r j, ∃ z ∈ F, |y-z| ≤ e) :
    ENNReal.ofReal (I.card * r) ≤ volume (Metric.cthickening (r+e) F) := by
  have hdis : (I : Set ℤ).PairwiseDisjoint (gridCell r) :=
    fun _ _ _ _ hij => grid_disjoint hr hij
  calc
    _ = ∑ j ∈ I, volume (gridCell r j) := by
      have hvol (j : ℤ) : volume (gridCell r j) = ENNReal.ofReal r := by
        rw [gridCell,Real.volume_Ico]
        congr 1
        ring
      simp [hvol,ENNReal.ofReal_mul (show 0 ≤ (I.card:ℝ) by positivity)]
    _ = volume (⋃ j ∈ I, gridCell r j) :=
      (measure_biUnion_finset hdis (fun _ _ => measurableSet_Ico)).symm
    _ ≤ _ := by
      apply measure_mono
      intro t ht
      obtain ⟨j, hj, ht⟩ := Set.mem_iUnion₂.mp ht
      obtain ⟨y,hy,z,hz,he⟩ := hit j hj
      apply Metric.mem_cthickening_of_dist_le _ z _ _ hz
      rw [Real.dist_eq]
      have ht' : (j:ℝ)*r ≤ t ∧ t < ((j:ℝ)+1)*r := ht
      have hy' : (j:ℝ)*r ≤ y ∧ y < ((j:ℝ)+1)*r := hy
      have hty : |t-y| ≤ r := by rw [abs_le]; constructor <;> linarith
      calc |t-z| ≤ |t-y| + |y-z| := abs_sub_le _ _ _
           _ ≤ _ := add_le_add hty he

/-- The test needs a fixed lower bound along unboundedly many scales. The
approximations can have different errors at every scale. -/
theorem volume_ge_of_occupied_grids {F : Set ℝ} (hF : IsCompact F)
    (r e : ℕ → ℝ) (hr : ∀ m, 0 < r m) (hscale : Tendsto (fun m => r m + e m) atTop (𝓝 0))
    (I : ℕ → Finset ℤ) (hit : ∀ m j, j ∈ I m →
      ∃ y ∈ gridCell (r m) j, ∃ z ∈ F, |y-z| ≤ e m)
    {c : ℝ} (hcard : ∃ᶠ m in atTop, c ≤ (I m).card * r m) :
    ENNReal.ofReal c ≤ volume F := by
  have ht := (tendsto_measure_cthickening_of_isCompact (μ := (volume : Measure ℝ)) hF).comp hscale
  apply ge_of_tendsto_of_frequently ht
  exact hcard.mono fun m hm =>
    (ENNReal.ofReal_le_ofReal hm).trans (occupied_grid_bound (hr m) (I m) (hit m))

/-- A cap can discard mass in cells with large piles of prefixes. No bound on
the largest pile or on the sum of squared masses is needed. -/
theorem width_of_capped_mass (I : Finset ℤ) (p : ℤ → ℝ) {M r c : ℝ} (hM : 0 < M)
    (h : c ≤ ∑ j ∈ I, min (p j) (M*r)) : c/M ≤ I.card * r := by
  apply (div_le_iff₀ hM).mpr
  calc c ≤ _ := h
       _ ≤ ∑ _j ∈ I, M*r := Finset.sum_le_sum fun _ _ => min_le_right _ _
       _ = _ := by simp; ring

/-- A certificate at a scale consists of actual joint points and local
linear approximations to their products. The anchors can vary by cell. -/
def TangentHits {n : ℕ} (K : Fin n → Set ℝ) (r h H : ℝ) (I : Finset ℤ) : Prop :=
  ∀ j ∈ I, ∃ (x a : Fin n → ℝ), x ∈ univ.pi K ∧
    (∀ i, a i ≠ 0) ∧ |∏ i, a i| ≤ H ∧ (∀ i, |(x i-a i)/a i| ≤ h) ∧
    productTangent a x ∈ gridCell r j

theorem product_volume_ge_of_tangent_hits {n : ℕ} (K : Fin n → Set ℝ)
    (hK : ∀ i, IsCompact (K i)) (r h : ℕ → ℝ) {H c : ℝ}
    (hr : ∀ m, 0 < r m) (hh : ∀ m, 0 ≤ h m ∧ h m ≤ 1)
    (r0 : Tendsto r atTop (𝓝 0)) (h0 : Tendsto h atTop (𝓝 0))
    (I : ℕ → Finset ℤ) (hit : ∀ m, TangentHits K (r m) (h m) H (I m))
    (hcard : ∃ᶠ m in atTop, c ≤ (I m).card * r m) :
    ENNReal.ofReal c ≤ volume (arithmeticProduct K) := by
  let E := fun m => H * (((2:ℝ)^n-1-n) * (h m)^2)
  have he0 : Tendsto E atTop (𝓝 0) := by
    simpa [E] using (tendsto_const_nhds (x := H)).mul
      ((tendsto_const_nhds (x := (2:ℝ)^n-1-n)).mul (h0.pow 2))
  have hc : IsCompact (arithmeticProduct K) := (isCompact_univ_pi hK).image (by fun_prop)
  apply volume_ge_of_occupied_grids hc r E hr (by simpa using r0.add he0) I _ hcard
  intro m j hj
  obtain ⟨x,a,hx,ha,hH,hu,hd⟩ := hit m j hj
  refine ⟨productTangent a x, hd, ∏ i, x i, ⟨x,hx,rfl⟩, ?_⟩
  rw [abs_sub_comm]
  have hrem := product_tangent_error a x ha (hh m).1 (hh m).2 hu
  have hpos : 0 ≤ ((2:ℝ)^n-1-n) * (h m)^2 := by
    have := relative_remainder (Finset.univ : Finset (Fin n)) (fun _ => (0:ℝ))
      (hh m).1 (hh m).2 (fun _ => by simpa using (hh m).1)
    simpa using this
  exact hrem.trans (mul_le_mul_of_nonneg_right hH hpos)

open Review45

/-- Sufficient finite-scale premise for all the homogeneous systems in the
existing reduction. Each scale uses only genuine tail points. -/
def HomogeneousTangentOccupancy : Prop :=
  ∀ (n : ℕ) (K : Fin n → Set ℝ) (N : Fin n → ℕ) (ρ : Fin n → ℝ),
    (∀ i, IsHomogeneousSeparatedAttractor (K i) (N i) (ρ i)) →
    1 < ∑ i, Real.log (N i) / Real.log (1/ρ i) →
    ∃ (r h : ℕ → ℝ) (H c : ℝ) (I : ℕ → Finset ℤ), 0 < c ∧ (∀ m, 0 < r m) ∧
      (∀ m, 0 ≤ h m ∧ h m ≤ 1) ∧ Tendsto r atTop (𝓝 0) ∧ Tendsto h atTop (𝓝 0) ∧
      (∀ m, TangentHits K (r m) (h m) H (I m)) ∧
      ∃ᶠ m in atTop, c ≤ (I m).card * r m

theorem conjecture45_of_tangent_occupancy (h : HomogeneousTangentOccupancy) :
    BanajiYu.Conjecture45 := by
  apply conjecture45_of_homogeneousSetTheorem
  intro n K N ρ hK hdim
  obtain ⟨r,w,H,c,I,hc,hr,hw,hr0,hw0,hh,hm⟩ := h n K N ρ hK hdim
  exact (ENNReal.ofReal_pos.mpr hc).trans_le
    (product_volume_ge_of_tangent_hits K (fun i => (hK i).isCompact) r w hr hw hr0 hw0 I hh hm)

#print axioms product_tangent_error
#print axioms occupied_grid_bound
#print axioms volume_ge_of_occupied_grids
#print axioms width_of_capped_mass
#print axioms product_volume_ge_of_tangent_hits
#check conjecture45_of_tangent_occupancy
#print axioms conjecture45_of_tangent_occupancy

end BanajiYu.Continue45
