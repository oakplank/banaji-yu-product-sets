import NativeMapCompat
import SparseFrequencies
import FractalGeometry.Hutchinson

/-! Code sparse and thick blocks independently. If each pair is a permitted
physical block, their sum is carried by the same closed attractor. This uses
only forward invariance, so the selected digit laws may differ from the
original uniform law. -/

open MeasureTheory Set Filter FractalGeometry
open scoped ENNReal Topology BigOperators

namespace BanajiYu.Continue45

noncomputable section

def blockSeries {J : Type*} (b : ℝ) (d : J → ℝ) (ω : ℕ → J) : ℝ :=
  ∑' n : ℕ, b^n*d (ω n)

private lemma series_summable {J : Type*} [Fintype J] [Nonempty J] {b : ℝ}
    (hb : 0 ≤ b) (hb' : b < 1) (d : J → ℝ) (ω : ℕ → J) :
    Summable fun n : ℕ => b^n*d (ω n) := by
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun i => |d i|) Finset.univ_nonempty
  apply Summable.of_norm_bounded ((summable_geometric_of_lt_one hb hb').mul_right |d j|)
  intro n
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hb n)]
  exact mul_le_mul_of_nonneg_left (hj (ω n) (Finset.mem_univ _)) (pow_nonneg hb n)

private lemma measurable_blockSeries {J : Type*} [Fintype J] [MeasurableSpace J]
    [DiscreteMeasurableSpace J] (b : ℝ) (d : J → ℝ) : Measurable (blockSeries b d) := by
  apply Measurable.tsum
  intro n
  exact measurable_const.mul ((measurable_of_countable d).comp (measurable_pi_apply n))

private def symbols (J : Type*) [Fintype J] (hJ : 2 ≤ Fintype.card J) : System J where
  ratio := fun _ => (Fintype.card J : ℝ)⁻¹
  shift := fun _ => 0
  ratio_pos := by intro; exact inv_pos.mpr (by exact_mod_cast (show 0<Fintype.card J by omega))
  ratio_lt_one := by intro; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1<Fintype.card J by omega))
  mapsTo := by
    intro i x hx
    have hc : 1 < (Fintype.card J : ℝ) := by exact_mod_cast (show 1<Fintype.card J by omega)
    simp only [add_zero]
    constructor
    · exact mul_nonneg (inv_nonneg.mpr (by linarith)) hx.1
    · exact mul_le_one₀ (inv_lt_one_of_one_lt₀ hc).le hx.1 hx.2

private lemma symbols_dimension {J : Type*} [Fintype J] (hJ : 2 ≤ Fintype.card J) :
    (symbols J hJ).IsDimension 1 := by
  have hc : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast (show Fintype.card J ≠ 0 by omega)
  simp [System.IsDimension,symbols,Real.rpow_one,hc]

def blockLaw {J : Type*} [Fintype J] [MeasurableSpace J] [DiscreteMeasurableSpace J]
    (hJ : 2 ≤ Fintype.card J) (b : ℝ) (d : J → ℝ) : Measure ℝ :=
  (Hutchinson.codeLaw (symbols J hJ) 1).map (blockSeries b d)

instance {J : Type*} [Fintype J] [MeasurableSpace J] [DiscreteMeasurableSpace J]
    (hJ : 2 ≤ Fintype.card J) (b : ℝ) (d : J → ℝ) : IsProbabilityMeasure (blockLaw hJ b d) := by
  have := Hutchinson.isProbabilityMeasure_codeLaw (symbols J hJ) (symbols_dimension hJ)
  exact Measure.isProbabilityMeasure_map (measurable_blockSeries b d).aemeasurable

theorem blockLaw_stationary {J : Type*} [Fintype J] [Nonempty J] [MeasurableSpace J]
    [DiscreteMeasurableSpace J] (hJ : 2 ≤ Fintype.card J) {b : ℝ}
    (hb : 0 ≤ b) (hb' : b < 1) (d : J → ℝ) :
    blockLaw hJ b d = ∑ j, ENNReal.ofReal (Fintype.card J : ℝ)⁻¹ •
      (blockLaw hJ b d).map (fun x => b*x+d j) := by
  have hm := measurable_blockSeries b d
  unfold blockLaw
  conv_lhs => rw [Hutchinson.codeLaw_eq_sum _ (symbols_dimension hJ),Measure.map_finset_sum' hm.aemeasurable]
  apply Finset.sum_congr rfl
  intro j _
  rw [Measure.map_smul _ hm.aemeasurable,Measure.map_map hm (Hutchinson.measurable_cons _),Measure.map_map (by fun_prop) hm]
  have hr : (symbols J hJ).ratio j ^ (1:ℝ) = (Fintype.card J : ℝ)⁻¹ := by simp [symbols]
  rw [hr]
  congr 2
  funext ω
  change blockSeries b d (Hutchinson.cons j ω) = b*blockSeries b d ω+d j
  unfold blockSeries
  rw [(series_summable hb hb' d (Hutchinson.cons j ω)).tsum_eq_zero_add,← tsum_mul_left]
  simp only [pow_zero,one_mul,Hutchinson.cons,pow_succ',mul_assoc,add_comm]

/-- The support statement is pointwise for every pair of infinite digit
sequences. The two digits may come from different alphabets. -/
theorem paired_block_series_mem {J L : Type*} [Fintype J] [Nonempty J] [Fintype L] [Nonempty L]
    {b : ℝ} (hb : 0 ≤ b) (hb' : b < 1) (d : J → ℝ) (e : L → ℝ) {K : Set ℝ}
    (hc : IsClosed K) (hn : K.Nonempty)
    (maps : ∀ i j, MapsTo (fun x => b*x+d i+e j) K K)
    (ω : ℕ → J) (ψ : ℕ → L) : blockSeries b d ω + blockSeries b e ψ ∈ K := by
  obtain ⟨z,hz⟩ := hn
  let approx (n : ℕ) (v : ℕ → J) (w : ℕ → L) :=
    (∑ j ∈ Finset.range n, b^j*(d (v j)+e (w j))) + b^n*z
  have hmem (n : ℕ) (v : ℕ → J) (w : ℕ → L) : approx n v w ∈ K := by
    induction n generalizing v w with
    | zero => simpa [approx] using hz
    | succ n ih =>
      have h := maps (v 0) (w 0) (ih (fun j => v (j+1)) (fun j => w (j+1)))
      convert h using 1
      dsimp [approx]
      rw [Finset.sum_range_succ']
      simp only [pow_succ',pow_zero,one_mul,mul_add,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]
      ring
  have h1 := (series_summable hb hb' d ω).hasSum.tendsto_sum_nat
  have h2 := (series_summable hb hb' e ψ).hasSum.tendsto_sum_nat
  have hzero : Tendsto (fun n : ℕ => b^n*z) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hb hb').mul_const z
  have hl : Tendsto (fun n => approx n ω ψ) atTop (𝓝 (blockSeries b d ω+blockSeries b e ψ)) := by
    simpa [approx,blockSeries,Finset.sum_add_distrib,mul_add] using (h1.add h2).add hzero
  exact hc.mem_of_tendsto hl (Eventually.of_forall fun n => hmem n ω ψ)

/-- Independent thick and sparse digit measures give full mass to the
original physical set whenever each combined block preserves it. -/
theorem convolved_blockLaw_carried {J L : Type*}
    [Fintype J] [Nonempty J] [MeasurableSpace J] [DiscreteMeasurableSpace J]
    [Fintype L] [Nonempty L] [MeasurableSpace L] [DiscreteMeasurableSpace L]
    (hJ : 2 ≤ Fintype.card J) (hL : 2 ≤ Fintype.card L)
    {b : ℝ} (hb : 0 ≤ b) (hb' : b < 1) (d : J → ℝ) (e : L → ℝ) {K : Set ℝ}
    (hc : IsClosed K) (hn : K.Nonempty) (maps : ∀ i j, MapsTo (fun x => b*x+d i+e j) K K) :
    (blockLaw hJ b d ∗ blockLaw hL b e) K = 1 := by
  let μ := Hutchinson.codeLaw (symbols J hJ) 1
  let ν := Hutchinson.codeLaw (symbols L hL) 1
  have : IsProbabilityMeasure μ := Hutchinson.isProbabilityMeasure_codeLaw _ (symbols_dimension hJ)
  have : IsProbabilityMeasure ν := Hutchinson.isProbabilityMeasure_codeLaw _ (symbols_dimension hL)
  let f := blockSeries b d
  let g := blockSeries b e
  have hf : Measurable f := measurable_blockSeries _ _
  have hg : Measurable g := measurable_blockSeries _ _
  let plus := fun z : ℝ × ℝ => z.1+z.2
  have hp : Measurable plus := by dsimp [plus]; fun_prop
  change ((μ.map f).prod (ν.map g)).map plus K = 1
  rw [Measure.map_prod_map μ ν hf hg,Measure.map_map hp (hf.prodMap hg),
    Measure.map_apply (hp.comp (hf.prodMap hg)) hc.measurableSet]
  have heq : (plus ∘ Prod.map f g) ⁻¹' K = Set.univ := Set.eq_univ_of_forall fun z =>
    paired_block_series_mem hb hb' d e hc hn maps z.1 z.2
  rw [heq,measure_univ]

def binaryBlockLaw (b c d : ℝ) : Measure ℝ :=
  blockLaw (J := Fin 2) (by decide) b (fun j => if j=0 then c+d else c-d)

instance (b c d : ℝ) : IsProbabilityMeasure (binaryBlockLaw b c d) := by
  unfold binaryBlockLaw
  infer_instance

/-- Stationarity of the specific infinite binary law used in the physical split. -/
theorem binary_blockLaw_stationary {b : ℝ} (hb : 0 < b) (hb' : b < 1) (c d : ℝ) :
    binaryBlockLaw b c d = ((binaryDigit d) ∗ ((binaryBlockLaw b c d).map (b * ·))).map (·+c) := by
  let h2 : 2 ≤ Fintype.card (Fin 2) := by decide
  let f : Fin 2 → ℝ := fun j => if j=0 then c+d else c-d
  let μ := blockLaw h2 b f
  change μ = ((binaryDigit d) ∗ (μ.map (b * ·))).map (·+c)
  have hs := blockLaw_stationary h2 hb.le hb' f
  change μ = _ at hs
  simp only [Fin.sum_univ_two,Fintype.card_fin,Nat.cast_ofNat,f,
    Fin.isValue,one_ne_zero,if_false,if_true] at hs
  let T := fun x : ℝ => b*x
  have hT : Measurable T := by dsimp [T]; fun_prop
  have hshift : Measurable (fun x : ℝ => x+c) := by fun_prop
  rw [binaryDigit,Measure.conv_smul_left,Measure.add_conv,Measure.dirac_conv,Measure.dirac_conv,
      Measure.map_smul _ hshift.aemeasurable,Measure.map_add _ _ hshift,smul_add]
  change μ = _ • (((μ.map T).map (d+·)).map (·+c)) +
    _ • (((μ.map T).map (-d+·)).map (·+c))
  rw [Measure.map_map hshift (by fun_prop),Measure.map_map hshift (by fun_prop),
    Measure.map_map (hshift.comp (by fun_prop)) hT,Measure.map_map (hshift.comp (by fun_prop)) hT]
  convert hs using 1
  simp [T,μ,f,Function.comp_def,one_div,sub_eq_add_neg,add_comm,add_left_comm,add_assoc]

def physicalWord {I : Type*} (ρ : ℝ) (v : I → ℝ) (w : List I) (x : ℝ) : ℝ :=
  w.foldr (fun i y => ρ*y+v i) x

private lemma word_slope {I : Type*} (ρ : ℝ) (v : I → ℝ) (w : List I) (x : ℝ) :
    physicalWord ρ v w x = ρ^w.length*x+physicalWord ρ v w 0 := by
  induction w with
  | nil => simp [physicalWord]
  | cons i w ih =>
    change ρ*physicalWord ρ v w x+v i = ρ^(w.length+1)*x+(ρ*physicalWord ρ v w 0+v i)
    rw [ih,pow_succ]
    ring

private lemma word_carries {I : Type*} {ρ : ℝ} {v : I → ℝ} {K : Set ℝ}
    (h : ∀ i, MapsTo (fun x => ρ*x+v i) K K) (w : List I) :
    MapsTo (physicalWord ρ v w) K K := by
  induction w with
  | nil => exact fun _ hx => hx
  | cons i w ih => exact fun _ hx => h i (ih hx)

/-- A block uses either chosen first symbol and then every possible suffix.
The sparse and thick laws are sampled independently, and their sum has full
mass on the original physical attractor. There is no separation hypothesis. -/
theorem reserved_words_carried {N : ℕ} (hN : 2 ≤ N) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1)
    (v : Fin N → ℝ) (first : Fin 2 → Fin N) {K : Set ℝ} (hc : IsClosed K)
    (hn : K.Nonempty) (maps : ∀ i, MapsTo (fun x => ρ*x+v i) K K) (m : ℕ) :
    ∃ hW : 2 ≤ Fintype.card (Fin (m+1) → Fin N),
      ((blockLaw (J := Fin 2) (by decide) (ρ^(m+2)) (fun i => v (first i))) ∗
       (blockLaw hW (ρ^(m+2)) (fun w => ρ * physicalWord ρ v (List.ofFn w) 0))) K = 1 := by
  have hnN : NeZero N := ⟨by omega⟩
  have hW : 2 ≤ Fintype.card (Fin (m+1) → Fin N) := by
    simp only [Fintype.card_fun,Fintype.card_fin,pow_succ]
    have hpow : 1 ≤ N^m := Nat.one_le_pow _ _ (by omega)
    nlinarith [Nat.mul_le_mul_right N hpow]
  refine ⟨hW,convolved_blockLaw_carried (J := Fin 2) (by decide) hW
    (pow_nonneg hρ.le _) (pow_lt_one₀ hρ.le hρ' (by omega)) _ _ hc hn ?_⟩
  intro i w x hx
  have h := maps (first i) (word_carries maps (List.ofFn w) hx)
  change ρ * physicalWord ρ v (List.ofFn w) x + v (first i) ∈ K at h
  rw [word_slope ρ v _ x,List.length_ofFn] at h
  convert h using 1
  rw [show m+2=(m+1)+1 by omega,pow_succ]
  ring

/-- Fourier scarcity at every frequency scale, in the original frequency
units. The interval radius is fixed before choosing a covering exponent. -/
def SparseBands (σ : Measure ℝ) : Prop :=
  ∃ H > (0:ℝ), ∀ δ > (0:ℝ), ∀ D ≥ (0:ℝ), ∃ γ > (0:ℝ), ∃ C > (0:ℝ),
    ∀ U : ℝ, 1 ≤ U → ∃ F : Finset ℝ, (F.card : ℝ) ≤ C*U^δ ∧
      ∀ ξ : ℝ, |ξ| ≤ D*U → U^(-γ) < ‖charFun σ ξ‖ → ∃ l ∈ F, |ξ-l| ≤ H

/-- Keep either of two distinct original translations at the reserved
position and every possible original word at the other positions. The same
sparse law both satisfies the physical-frequency estimates and, convolved
with the stated uniform thick law, is carried by the original set. -/
theorem physical_sparse_split {N : ℕ} (hN : 2 ≤ N) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1)
    (v : Fin N → ℝ) (first : Fin 2 → Fin N) (distinct : v (first 0) ≠ v (first 1))
    {K : Set ℝ} (hc : IsClosed K) (hn : K.Nonempty)
    (maps : ∀ i, MapsTo (fun x => ρ*x+v i) K K) (m : ℕ) :
    ∃ (hW : 2 ≤ Fintype.card (Fin (m+1) → Fin N)) (σ : Measure ℝ), IsProbabilityMeasure σ ∧
      (σ ∗ blockLaw hW (ρ^(m+2)) (fun w => ρ * physicalWord ρ v (List.ofFn w) 0)) K = 1 ∧
      SparseBands σ := by
  classical
  obtain ⟨hW,hcarry⟩ := reserved_words_carried hN hρ hρ' v first hc hn maps m
  let b := ρ^(m+2)
  let c := (v (first 0)+v (first 1))/2
  let d := (v (first 0)-v (first 1))/2
  have hd : d ≠ 0 := div_ne_zero (sub_ne_zero.mpr distinct) (by norm_num)
  have b0 : 0 < b := pow_pos hρ _
  have b1 : b < 1 := pow_lt_one₀ hρ.le hρ' (by omega)
  let σ := binaryBlockLaw b c d
  have code : (fun j : Fin 2 => if j=0 then c+d else c-d) = (fun j => v (first j)) := by
    funext i
    fin_cases i <;> simp [c,d] <;> ring
  refine ⟨hW,σ,inferInstance,?_,Real.pi/(2*|d|),by positivity,?_⟩
  · dsimp only [σ,binaryBlockLaw]
    rw [code]
    exact hcarry
  intro δ hδ D hD
  have stat := binary_blockLaw_stationary b0 b1 c d
  have ha : 1 < b⁻¹ := (one_lt_inv₀ b0).mpr b1
  obtain ⟨γ,hγ,C,hC,hh⟩ := binary_physical_band_peaks σ (c := c) ha hd hδ hD
    (by simpa only [inv_inv] using stat)
  refine ⟨γ,hγ,C,hC,?_⟩
  intro U hU
  obtain ⟨F,hF,h⟩ := hh U hU
  let center (i : ℤ) := (i:ℝ)*Real.pi/d
  refine ⟨F.image center,(Nat.cast_le.mpr Finset.card_image_le).trans hF,?_⟩
  intro ξ hξ hp
  obtain ⟨i,hi,hdist⟩ := h ξ hξ hp
  exact ⟨center i,Finset.mem_image.mpr ⟨i,hi,rfl⟩,hdist⟩

#print axioms physical_sparse_split
#print axioms binary_blockLaw_stationary
#print axioms reserved_words_carried
#print axioms blockLaw_stationary
#print axioms paired_block_series_mem
#print axioms convolved_blockLaw_carried

end
end BanajiYu.Continue45

