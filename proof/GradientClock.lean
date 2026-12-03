import BlockEncoding
import PhysicalDimension

/-! Uniform collision decay for the stopped thick laws at almost every
physical reciprocal gradient. The gradient, original words, block code
and reachable Haar clock are the actual objects. -/

open MeasureTheory Filter Topology Set FractalGeometry FractalGeometry.Lq
open scoped ENNReal

namespace BanajiYu.Continue45

noncomputable section

def blockLengths {k : ℕ} (A : Fin k → Axis) (M : ℕ) (i : Fin k) :=
  -Real.log ((A i).ρ^M)

theorem blockLengths_pos {k : ℕ} (A : Fin k → Axis) {M : ℕ} (hM : 0 < M) (i) :
    0 < blockLengths A M i := neg_pos.mpr (Real.log_neg (pow_pos (A i).pos _)
      (pow_lt_one₀ (A i).pos.le (A i).small hM.ne'))

theorem physical_ae_gradient_prefixes {k : ℕ} (A : Fin (k+1) → Axis) (M : ℕ) (hM : 0 < M)
    (I : Fin (k+1) → Type) (d : (i : Fin (k+1)) → I i → ℝ)
    (code : ∀ i, BlockCode (A i) (I i) M (d i)) :
    let L := blockLengths A M
    let turn := torusTurn (Real.log 2) L
    let θ (x : clockGroup turn) := torusPhases (x:UnitTorus (k+1))
    ∀ᵐ v ∂Measure.pi (fun i => (A i).gradient), ∀ c > (0:ℝ), ∃ R : ℕ, 1 ≤ R ∧
      ∃ sep : ℕ → Set (clockGroup turn), (∀ n, MeasurableSet (sep n)) ∧
      (∀ᵐ x ∂clockHaar turn, ∀ᶠ n : ℕ in atTop, x ∈ sep n) ∧
      ∀ n x, x ∈ sep n → ∀ u w : dyadicWord I L (θ x) n, u ≠ w →
        1/(2:ℝ)^(R*n) ≤ |(2:ℝ)^n*dyadicShift d (fun i => c*v i) L (θ x) n u-
          (2:ℝ)^n*dyadicShift d (fun i => c*v i) L (θ x) n w| := by
  intro L turn θ
  let φ (x : clockGroup turn) (i : Fin (k+1)) : ℝ := θ x i
  have lift (i) : Measurable (fun x => φ x i) := measurable_clock_lift turn i
  obtain ⟨r,hr,_,separated⟩ := ae_clock_word_separation (clockHaar turn) A M hM (Real.log 2) φ
    lift (fun x i => (θ x i).property)
  have van := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1)
  obtain ⟨R,small,hR⟩ := ((van.eventually (gt_mem_nhds hr)).and (eventually_ge_atTop 1)).exists
  have rR : 1/(2:ℝ)^R ≤ r := by simpa only [div_pow,one_pow] using small.le
  let depth (n : ℕ) (x : clockGroup turn) (i : Fin (k+1)) := M*⌊φ x i+n*(Real.log 2/L i)⌋₊
  let aspect (x : clockGroup turn) (i : Fin (k+1)) := Real.exp (L i*φ x i)
  let Words := (i : Fin (k+1)) → List (Fin (A i).N)
  filter_upwards [separated] with v good c hc
  let raw (n : ℕ) := {x : clockGroup turn | ∀ u w : Words,
    (∀ i,(u i).length=depth n x i) → (∀ i,(w i).length=depth n x i) → u ≠ w →
      r^n ≤ |∑ i,aspect x i*((A i).word (u i) 0-(A i).word (w i) 0)*v i|}
  have rm (n : ℕ) : MeasurableSet (raw n) := measurable_raw_word_gap A v (depth n) aspect
    (fun i => measurable_const.mul (Nat.measurable_floor.comp ((lift i).add measurable_const)))
    (fun i => Real.continuous_exp.measurable.comp (measurable_const.mul (lift i))) _
  let sep (n : ℕ) := if 1 ≤ c*(2:ℝ)^n then raw n else ∅
  have big : ∀ᶠ n : ℕ in atTop, 1 ≤ c*(2:ℝ)^n :=
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).const_mul_atTop hc).eventually_ge_atTop 1
  refine ⟨R,hR,sep,fun n => ?_,?_,?_⟩
  · dsimp only [sep]; split <;> simp_all only [MeasurableSet.empty]
  · filter_upwards [good] with x hx
    filter_upwards [hx,big] with n hn hs
    rw [show sep n=raw n from ite_eq_left hs]
    exact hn
  · intro n x hx u w ne
    have valid : 1 ≤ c*(2:ℝ)^n := by
      by_contra no
      simp only [sep,ite_eq_right no,Set.mem_empty_iff_false] at hx
    have gaps : x ∈ raw n := by simpa only [sep,ite_eq_left valid] using hx
    let expand (a : dyadicWord I L (θ x) n) (i : Fin (k+1)) := (code i).expand (List.ofFn (a i))
    have sizes (a : dyadicWord I L (θ x) n) (i) : (expand a i).length=depth n x i := by
      have len : (List.ofFn (a i)).length=clockDepth ((n:ℝ)*Real.log 2) L (θ x) i := List.length_ofFn
      calc
        _ = M*(List.ofFn (a i)).length := (code i).expand_length _
        _ = M*clockDepth ((n:ℝ)*Real.log 2) L (θ x) i := congrArg (M*·) len
        _ = _ := by simp only [depth,φ,clockDepth,mul_div_assoc]
    have distinct : expand u ≠ expand w := by
      intro e; apply ne; funext i
      exact List.ofFn_injective ((code i).expand_inj_length (by simp) (congrFun e i))
    have diff := gaps (expand u) (expand w) (sizes u) (sizes w) distinct
    let P := ∑ i,aspect x i*((A i).word (expand u i) 0-(A i).word (expand w i) 0)*v i
    have tr : dyadicShift d (fun i => c*v i) L (θ x) n u-dyadicShift d (fun i => c*v i) L (θ x) n w=c*P := by
      unfold dyadicShift
      simp only [P,← Finset.sum_sub_distrib,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have expL : Real.exp (-L i)=(A i).ρ^M := by
        change Real.exp (- -Real.log ((A i).ρ^M))=_
        rw [neg_neg,Real.exp_log (pow_pos (A i).pos _)]
      rw [(code i).prefix_difference,expL]
      dsimp [aspect,φ]; ring
    rw [← mul_sub,tr,abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^n),abs_mul,abs_of_pos hc]
    calc
      _ = (1/(2:ℝ)^R)^n := by rw [pow_mul,div_pow,one_pow]
      _ ≤ r^n := pow_le_pow_left₀ (by positivity) rR n
      _ ≤ |P| := diff
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right valid (abs_nonneg P)]

/-- Every exponent below one holds uniformly over all reachable phases
at almost every physical gradient, after any fixed positive normalization
which puts the scalar tail in the required small hull. -/
theorem physical_ae_gradient_second_rate {k : ℕ} (A : Fin (k+1) → Axis) (M : ℕ) (hM : 0 < M)
    (I : Fin (k+1) → Type) [∀ i, Fintype (I i)] (μ : Fin (k+1) → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (p : (i : Fin (k+1)) → I i → ℝ≥0∞)
    (d : (i : Fin (k+1)) → I i → ℝ) (code : ∀ i, BlockCode (A i) (I i) M (d i))
    (digit : (i : Fin (k+1)) → I i) (positive : ∀ i j, 0 < (p i j).toReal)
    {H : ℝ} (hH : 0 ≤ H) (hull : ∀ i, ∀ᵐ x ∂μ i, |x| ≤ H) :
    let L := blockLengths A M
    let turn := torusTurn (Real.log 2) L
    (∀ i, μ i=∑ j,p i j • (μ i).map (fun x => Real.exp (-L i)*x+d i j)) →
    1 < ∑ i, -Real.log (digitPair p i)/L i →
    ∀ᵐ v ∂Measure.pi (fun i => (A i).gradient), ∀ c > (0:ℝ), ∀ K ≥ (0:ℝ),
      (∀ θ, clockProjection μ L (fun i => c*v i) θ (Icc (-K) K)ᶜ=0) → 4*K < 1 →
      ∀ b < (1:ℝ), ∀ᶠ n : ℕ in atTop, ∀ x : clockGroup turn,
        lqSum (clockProjection μ L (fun i => c*v i) (torusPhases (x:UnitTorus (k+1)))) 2 n ≤ dyadicDecay b n := by
  intro L turn stat supercrit
  filter_upwards [physical_ae_gradient_prefixes A M hM I d code] with v hv c hc K hK carried small
  obtain ⟨R,hR,sep,sm,sae,gap⟩ := hv c hc
  exact physical_full_second_rate I μ p d L _ (blockLengths_pos A hM) stat digit positive supercrit
    hH hull hK carried small R hR sep sm sae gap

#print axioms physical_ae_gradient_prefixes
#print axioms physical_ae_gradient_second_rate

end
end BanajiYu.Continue45
