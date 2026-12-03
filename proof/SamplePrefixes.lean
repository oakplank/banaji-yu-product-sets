import SparseSampling

/-! Stop the selected physical law after any number of complete blocks.
The two independent measures share one contraction inside each coordinate. -/

open MeasureTheory Set
open scoped ENNReal

namespace BanajiYu.Continue45

noncomputable section

theorem convolution_prefix_split {J W : Type*} [Fintype J] [Fintype W] (μ ν α β : Measure ℝ)
    [IsProbabilityMeasure α] [IsProbabilityMeasure β] (p : J → ℝ≥0∞) (q : W → ℝ≥0∞)
    (d : J → ℝ) (e : W → ℝ) (b : ℝ)
    (one : μ=∑ j,p j • α.map (fun x => b*x+d j)) (two : ν=∑ j,q j • β.map (fun x => b*x+e j)) :
    μ ∗ ν=∑ u : J × W,(p u.1*q u.2) • (α ∗ β).map (fun x => b*x+(d u.1+e u.2)) := by
  let A (j : J) := fun z : ℝ => b*z+d j
  let B (j : W) := fun z : ℝ => b*z+e j
  have hm (j : J) : Measurable (A j) := by dsimp [A]; fun_prop
  have km (j : W) : Measurable (B j) := by dsimp [B]; fun_prop
  let f (z : ℝ × ℝ) := z.1+z.2
  have fm : Measurable f := measurable_add
  have h₁ : μ=Measure.sum (fun j => p j • α.map (A j)) := one.trans (Measure.sum_fintype _).symm
  have h₂ : ν=Measure.sum (fun j => q j • β.map (B j)) := two.trans (Measure.sum_fintype _).symm
  change (μ.prod ν).map f=_
  rw [h₁,h₂,Measure.prod_sum,Measure.sum_fintype,Measure.map_finset_sum' fm.aemeasurable]
  apply Finset.sum_congr rfl
  intro j _
  rw [Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,Measure.map_smul _ fm.aemeasurable,
    Measure.map_prod_map _ _ (hm _) (km _),Measure.map_map fm ((hm _).prodMap (km _))]
  unfold Measure.conv
  rw [Measure.map_map (by fun_prop) fm]
  congr 2
  funext z
  dsimp [f,A,B]
  ring

abbrev sampleAlphabet (A : Axis) (m : ℕ) := Fin 2 × suffixAlphabet A m

def sampleLaw (A : Axis) (first : Fin 2 → Fin A.N) (m : ℕ) :=
  twoLaw (A.ρ^(m+2)) (fun j => A.b (first j)) ∗ suffixLaw A m

instance (A : Axis) (first : Fin 2 → Fin A.N) (m : ℕ) : IsProbabilityMeasure (sampleLaw A first m) :=
  inferInstanceAs (IsProbabilityMeasure (twoLaw _ _ ∗ suffixLaw _ _))

def sampleDigit (A : Axis) (first : Fin 2 → Fin A.N) (m : ℕ) (u : sampleAlphabet A m) :=
  A.b (first u.1)+suffixDigit A m u.2

def sampleWeight (A : Axis) (m : ℕ) (u : sampleAlphabet A m) :=
  ENNReal.ofReal (2:ℝ)⁻¹*suffixWeight A m u.2

theorem sampleLaw_stationary (A : Axis) (first : Fin 2 → Fin A.N) (m : ℕ) :
    sampleLaw A first m=∑ u,sampleWeight A m u • (sampleLaw A first m).map
      (fun x => (A.ρ^(m+2))*x+sampleDigit A first m u) := by
  let b := A.ρ^(m+2)
  let d j := A.b (first j)
  let σ := twoLaw b d
  let η := suffixLaw A m
  let : Nonempty (suffixAlphabet A m) := ⟨fun _ => anchor A⟩
  have b0 : 0 ≤ b := pow_nonneg A.pos.le _
  have b1 : b < 1 := pow_lt_one₀ A.pos.le A.small (by omega)
  have s₁ : σ=∑ j : Fin 2,ENNReal.ofReal (2:ℝ)⁻¹ • σ.map (fun x => b*x+d j) := by
    simpa only [Fintype.card_fin,Nat.cast_ofNat] using blockLaw_stationary (J := Fin 2) (by decide) b0 b1 d
  have s₂ : η=∑ j,suffixWeight A m j • η.map (fun x => b*x+suffixDigit A m j) :=
    blockLaw_stationary (suffix_many A m) b0 b1 (suffixDigit A m)
  exact convolution_prefix_split σ η σ η _ _ _ _ b s₁ s₂

theorem sample_prefix_data (A : Axis) (first : Fin 2 → Fin A.N) (m n : ℕ) :
    let p (u : Fin n → sampleAlphabet A m) := ∏ j,sampleWeight A m (u j)
    let b := A.ρ^(m+2)
    let μ := sampleLaw A first m
    (μ=∑ u,p u • μ.map (fun x => b^n*x+prefixShift b (sampleDigit A first m) u)) ∧
    (∑ u,p u=1) ∧ (∀ u,0 < (p u).toReal) := by
  intro p b μ
  have eq := stationary_prefix_split μ (sampleWeight A m) b (sampleDigit A first m)
    (sampleLaw_stationary A first m) n
  refine ⟨eq,?_,?_⟩
  · have h := congrArg (fun h : Measure ℝ => h univ) eq
    have full (u : Fin n → sampleAlphabet A m) :
        μ.map (fun x => b^n*x+prefixShift b (sampleDigit A first m) u) univ=1 := by
      rw [Measure.map_apply (by fun_prop) MeasurableSet.univ,preimage_univ,measure_univ]
    simpa only [measure_univ,Measure.finsetSum_apply,Measure.smul_apply,smul_eq_mul,
      full,mul_one] using h.symm
  · intro u
    dsimp only [p,sampleWeight,suffixWeight]
    rw [ENNReal.toReal_prod]
    apply Finset.prod_pos
    intro j _
    have card : 0 < (Fintype.card (suffixAlphabet A m):ℝ) := by
      exact_mod_cast (Nat.zero_lt_of_lt (show 1 < Fintype.card (suffixAlphabet A m) from suffix_many A m))
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (by positivity)]
    positivity

#print axioms convolution_prefix_split
#print axioms sampleLaw_stationary
#print axioms sample_prefix_data

end
end BanajiYu.Continue45
