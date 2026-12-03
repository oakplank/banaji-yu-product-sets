import GradientClock

/-! Reserve the first symbol of every long block. For any finite family
whose original dimensions sum to more than one, a sufficiently long block
leaves its actual uniform thick laws supercritical. -/

open MeasureTheory Filter Topology Set FractalGeometry FractalGeometry.Lq
open scoped ENNReal

namespace BanajiYu.Continue45

noncomputable section

abbrev suffixAlphabet (A : Axis) (m : ℕ) := Fin (m+1) → Fin A.N

theorem suffix_many (A : Axis) (m : ℕ) : 2 ≤ Fintype.card (suffixAlphabet A m) := by
  change 2 ≤ Fintype.card (Fin (m+1) → Fin A.N)
  simp only [Fintype.card_fun,Fintype.card_fin,pow_succ]
  have pos : 0 < A.N := by have := A.many; omega
  exact A.many.trans (Nat.le_mul_of_pos_left _ (pow_pos pos _))

def anchor (A : Axis) : Fin A.N := ⟨0,by have := A.many; omega⟩

def suffixDigit (A : Axis) (m : ℕ) (u : suffixAlphabet A m) := A.ρ*physicalWord A.ρ A.b (List.ofFn u) 0

def suffixWeight (A : Axis) (m : ℕ) (_u : suffixAlphabet A m) :=
  ENNReal.ofReal (Fintype.card (suffixAlphabet A m):ℝ)⁻¹

def suffixLaw (A : Axis) (m : ℕ) :=
  blockLaw (suffix_many A m) (A.ρ^(m+2)) (suffixDigit A m)

instance (A : Axis) (m : ℕ) : IsProbabilityMeasure (suffixLaw A m) :=
  inferInstanceAs (IsProbabilityMeasure (blockLaw _ _ _))

theorem blockLaw_bounded {J : Type} [Fintype J] [MeasurableSpace J] [DiscreteMeasurableSpace J]
    (hJ : 2 ≤ Fintype.card J) {b : ℝ} (b0 : 0 ≤ b) (b1 : b < 1) (d : J → ℝ) :
    ∃ K ≥ (0:ℝ), ∀ᵐ z ∂blockLaw hJ b d, |z| ≤ K := by
  let B := ∑ j,|d j|
  have B0 : 0 ≤ B := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  let K := (1-b)⁻¹*B
  have norm (ω : ℕ → J) : |blockSeries b d ω| ≤ K := by
    rw [← Real.norm_eq_abs]
    apply tsum_of_norm_bounded ((hasSum_geometric_of_lt_one b0 b1).mul_right B)
    intro j
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg b0 _)]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun l _ => abs_nonneg (d l))
      (Finset.mem_univ (ω j))) (pow_nonneg b0 j)
  have hm : Measurable (blockSeries b d) := Measurable.tsum (fun n =>
    measurable_const.mul ((measurable_of_countable d).comp (measurable_pi_apply n)))
  refine ⟨K,mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr b1.le)) B0,?_⟩
  exact (ae_map_iff hm.aemeasurable (measurableSet_le continuous_abs.measurable measurable_const)).mpr
    (ae_of_all _ norm)

theorem suffix_pressure {k : ℕ} (A : Fin (k+1) → Axis)
    (supercrit : 1 < ∑ i,Real.log (A i).N/Real.log (1/(A i).ρ)) :
    ∀ᶠ m : ℕ in atTop, 1 < ∑ i,
      -Real.log (digitPair (fun i => suffixWeight (A i) m) i)/blockLengths A (m+2) i := by
  let S := ∑ i,Real.log (A i).N/Real.log (1/(A i).ρ)
  have gap : 0 < S-1 := sub_pos.mpr supercrit
  obtain ⟨N,hN⟩ := exists_nat_gt (1/(S-1))
  apply eventually_atTop.mpr
  refine ⟨N,?_⟩
  intro m hm
  have late : 1 < (m:ℝ)*(S-1) := (div_lt_iff₀ gap).mp (hN.trans_le (by exact_mod_cast hm))
  let f := ((m:ℝ)+1)/(m+2)
  have good : 1 < f*S := by
    dsimp only [f]; rw [div_mul_eq_mul_div,lt_div_iff₀ (by positivity)]; nlinarith
  have eq (i : Fin (k+1)) :
      -Real.log (digitPair (fun i => suffixWeight (A i) m) i)/blockLengths A (m+2) i=
      f*(Real.log (A i).N/Real.log (1/(A i).ρ)) := by
    let n : ℝ := Fintype.card (suffixAlphabet (A i) m)
    have pos : 0 < n := by
      dsimp [n]; exact_mod_cast (Nat.zero_lt_of_lt (show 1 < Fintype.card (suffixAlphabet (A i) m) from suffix_many _ _))
    have pair : digitPair (fun i => suffixWeight (A i) m) i=n⁻¹ := by
      simp only [digitPair,suffixWeight,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      change n*(ENNReal.ofReal (n⁻¹)).toReal^2=n⁻¹
      rw [ENNReal.toReal_ofReal (inv_nonneg.mpr pos.le)]
      field_simp
    have card : n=((A i).N:ℝ)^(m+1) := by dsimp [n,suffixAlphabet]; simp
    rw [pair,Real.log_inv,neg_neg,card,Real.log_pow,blockLengths,Real.log_pow,one_div,Real.log_inv]
    dsimp only [f]; push_cast
    have nz := (Real.log_neg (A i).pos (A i).small).ne
    have mn : (m:ℝ)+2 ≠ 0 := by positivity
    field_simp [nz,mn]
  simp_rw [eq]
  rwa [← Finset.mul_sum]

#print axioms blockLaw_bounded
#print axioms suffix_pressure

end
end BanajiYu.Continue45
