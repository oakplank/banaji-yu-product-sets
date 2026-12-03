import CropLaws
import SampledRatios
import TangentFrame

/-! The finite probability space at an absolute physical stop.
All coordinate words retain their original multiplicities. -/

open MeasureTheory Set Real
open scoped ENNReal

namespace BanajiYu.Continue45
noncomputable section

def extraDepth {k : ℕ} (A : Fin k → Axis) (m n₀ n : ℕ) (i : Fin k) :=
  absoluteDepth (blockLengths A (m+2)) n i-absoluteDepth (blockLengths A (m+2)) n₀ i

abbrev stopWords {k : ℕ} (A : Fin k → Axis) (m n₀ n : ℕ) (i : Fin k) :=
  Fin (extraDepth A m n₀ n i) → sampleAlphabet (A i) m

def stopWeight {k : ℕ} (A : Fin k → Axis) (m n₀ n : ℕ) (i : Fin k) (u : stopWords A m n₀ n i) :=
  ∏ j,sampleWeight (A i) m (u j)

def stopPosition {k : ℕ} (A : Fin k → Axis) (first : (i : Fin k) → Fin 2 → Fin (A i).N)
    (crop : (i : Fin k) → List (Fin (A i).N)) (m n₀ n : ℕ)
    (i : Fin k) (u : stopWords A m n₀ n i) (x : ℝ) := (A i).word (crop i) (stoppedInput (A i) (first i) m u x)

theorem stop_weight_data {k : ℕ} (A : Fin k → Axis) (first : (i : Fin k) → Fin 2 → Fin (A i).N)
    (m n₀ n : ℕ) :
    let J := stopWords A m n₀ n
    let p := stopWeight A m n₀ n
    let P (u : (i : Fin k) → J i) := ∏ i,p i (u i)
    (∀ i,∑ w,p i w=1) ∧ (∑ u,(P u).toReal=1) ∧
    (∀ u,0 < (P u).toReal) ∧ ∀ u,ENNReal.ofReal (P u).toReal=P u := by
  intro J p P
  have e (i) := sample_prefix_data (A i) (first i) m (extraDepth A m n₀ n i)
  have total (i) : ∑ w,p i w=1 := (e i).2.1
  have positive (u) : 0 < (P u).toReal := by
    rw [show P u=∏ i,p i (u i) from rfl,ENNReal.toReal_prod]
    exact Finset.prod_pos (fun i _ => (e i).2.2 (u i))
  have finite (u) := (ENNReal.toReal_pos_iff.mp (positive u)).2.ne
  have eq : ∑ u,P u=1 := by
    change (∑ u : (i : Fin k) → J i,∏ i,p i (u i))=1
    rw [← Fintype.prod_sum]
    calc _ = ∏ _i : Fin k,(1:ℝ≥0∞) := Finset.prod_congr rfl (fun i _ => total i)
         _ = 1 := Finset.prod_const_one
  refine ⟨total,?_,positive,fun u => ENNReal.ofReal_toReal (finite u)⟩
  rw [← ENNReal.toReal_sum (fun u _ => finite u),eq,ENNReal.toReal_one]

theorem stop_ratio_power {k : ℕ} (A : Fin k → Axis) (first : (i : Fin k) → Fin 2 → Fin (A i).N)
    (m n₀ : ℕ) (crop : (i : Fin k) → List (Fin (A i).N))
    (len : ∀ i,(crop i).length=(m+2)*absoluteDepth (blockLengths A (m+2)) n₀ i)
    (i j : Fin k) (ne : i ≠ j) {s C M d H J : ℝ} (s0 : 0 ≤ s) (C0 : 0 ≤ C) (M0 : 0 < M) (d0 : 0 < d)
    (H0 : 0 < H) (J0 : 0 < J) (bound : ∀ l,(A l).hi ≤ M ∧ (A l).lo⁻¹ ≤ M ∧ exp (blockLengths A (m+2) l) ≤ M)
    (carried : ∀ᵐ x ∂sampleLaw (A i) (first i) m,x ∈ Icc (A i).lo (A i).hi)
    (growth : ∀ y r,0 < r → sampleLaw (A i) (first i) m (Metric.ball y r) ≤ ENNReal.ofReal (C*r^s)) :
    ∃ F ≥ (0:ℝ),∀ n ≥ n₀,∀ X ≥ (1:ℝ),1/(2:ℝ)^n ≤ X^(-3:ℝ) →
      let q := absoluteAspect (blockLengths A (m+2)) n
      let p := stopWeight A m n₀ n
      let c l u := stopPosition A first crop m n₀ n l u (A l).lo
      ∀ t : ℝ,prefixRatioLaw (fun u : (l : Fin k) → stopWords A m n₀ n l => ∏ l,p l (u l))
        (fun u => (q j/q i)*c i (u i)/c j (u j)) {v | |v-t| ≤ 2*(M^3*H+J)/(d*X^(3:ℝ))} ≤
          ENNReal.ofReal (F*X^(-3*s)) := by
  let g := (A i).ρ^(crop i).length
  let K := 2*(M^3*H+J)/d
  have gp : 0 < g := pow_pos (A i).pos _
  have Kp : 0 < K := div_pos (mul_pos (by norm_num) (add_pos (mul_pos (pow_pos M0 _) H0) J0)) d0
  let F := C*(2*((M*M)*K+M*M)/g)^s
  have F0 : 0 ≤ F := by dsimp only [F]; positivity
  refine ⟨F,F0,?_⟩
  intro n after X X1 scale q p c t
  let b := ((A i).ρ^(m+2))^(extraDepth A m n₀ n i)
  let dgt (u : stopWords A m n₀ n i) := prefixShift ((A i).ρ^(m+2)) (sampleDigit (A i) (first i) m) u
  let a := q j/q i
  let u := 2*(M^3*H+J)/(d*X^(3:ℝ))
  have X0 := zero_lt_one.trans_le X1
  have b0 : 0 < b := pow_pos (pow_pos (A i).pos _) _
  have up : 0 < u := div_pos (mul_pos (by norm_num) (add_pos (mul_pos (pow_pos M0 _) H0) J0))
    (mul_pos d0 (rpow_pos_of_pos X0 _))
  have qa (l) := absolute_aspect_bounds (blockLengths A (m+2)) (blockLengths_pos A (by omega)) n l
  have qb (l) : 1 ≤ q l ∧ q l ≤ M := ⟨(qa l).1,(qa l).2.trans (bound l).2.2⟩
  have qp (l) := zero_lt_one.trans_le (qb l).1
  have ap : 0 < a := div_pos (qp j) (qp i)
  have center (l) (w) : c l w ∈ Icc (A l).lo (A l).hi := (A l).word_maps _ (stoppedInput_maps (A l)
    (first l) m (A l).maps w ⟨le_rfl,(A l).wide.le⟩)
  have orig := sample_prefix_data (A i) (first i) m (extraDepth A m n₀ n i)
  have err : g*b*M ≤ M*M*X^(-3:ℝ) := by
    have h : g*b=(1/(2:ℝ)^n)*q i := by
      dsimp only [g,b]
      rw [len,pow_mul]
      exact relative_stop_scale A (show 0 < m+2 by omega) after i
    rw [h]
    calc _ ≤ (X^(-3:ℝ)*M)*M := mul_le_mul_of_nonneg_right (mul_le_mul scale (qb i).2 (qp i).le
          (rpow_nonneg X0.le _)) M0.le
         _ = _ := by ring
  apply sampled_ratio_power (stopWords A m n₀ n) p (stop_weight_data A first m n₀ n).1 c i j ne
    (sampleLaw (A i) (first i) m) dgt s0 C0 gp b0.le ((A i).word (crop i) 0)
    (z := (A i).lo) (H := M) (a := a) (A := M*M) (D := M) (K := K) (F := M*M)
  · intro w
    exact (A i).word_affine _ _
  · filter_upwards [carried] with x hx
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
    linarith [(A i).away,hx.2,(bound i).1]
  · exact orig.1
  · exact growth
  · exact ap.ne'
  · positivity
  · rw [abs_of_pos ap,div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ M0.le
    simpa only [a,inv_div] using ((div_le_self (qp i).le (qb j).1).trans (qb i).2)
  · intro w
    have p := (A j).away.trans_le (center j w).1
    exact ⟨p.ne',by rw [abs_of_pos p]; exact (center j w).2.trans (bound j).1⟩
  · exact X0
  · exact up.le
  · apply le_of_eq
    rw [rpow_neg X0.le]
    dsimp only [K]
    ring
  · exact err
  · exact add_pos (mul_pos (div_pos M0 (abs_pos.mpr ap.ne')) up) (mul_pos (mul_pos gp b0) M0)

#print axioms stop_weight_data
#print axioms stop_ratio_power
end
end BanajiYu.Continue45
