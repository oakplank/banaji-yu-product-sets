import SampleAxis

/-! Keep the original localization depth in each subsequent block stop.
The residual scale is read from a point in the actual orbit of the clock. -/

open Set MeasureTheory Real Filter
open scoped ENNReal Topology

namespace BanajiYu.Continue45

noncomputable section

def absoluteDepth {k : ℕ} (L : Fin k → ℝ) (n : ℕ) (i : Fin k) := ⌊(n:ℝ)*(log 2/L i)⌋₊

def absolutePhase {k : ℕ} (L : Fin k → ℝ) (n : ℕ) : clockGroup (torusTurn (log 2) L) :=
  n • groupTurn _

def absoluteAspect {k : ℕ} (L : Fin k → ℝ) (n : ℕ) (i : Fin k) :=
  exp (L i*(torusPhases ((absolutePhase L n):UnitTorus k) i:ℝ))

theorem absolute_aspect_bounds {k : ℕ} (L : Fin k → ℝ) (hL : ∀ i,0 < L i) (n : ℕ) (i : Fin k) :
    1 ≤ absoluteAspect L n i ∧ absoluteAspect L n i ≤ exp (L i) := by
  let θ := torusPhases ((absolutePhase L n):UnitTorus k) i
  exact ⟨Real.one_le_exp (mul_nonneg (hL i).le θ.property.1),
    Real.exp_le_exp.mpr (mul_le_of_le_one_right (hL i).le θ.property.2.le)⟩

theorem absolute_depth_scale {k : ℕ} (A : Fin k → Axis) {M : ℕ} (M0 : 0 < M) (n : ℕ) (i : Fin k) :
    let L := blockLengths A M
    ((A i).ρ^M)^(absoluteDepth L n i)=(1/(2:ℝ)^n)*absoluteAspect L n i := by
  intro L
  let h := (n:ℝ)*(log 2/L i)
  have hL := blockLengths_pos A M0 i
  have h0 : 0 ≤ h := mul_nonneg (Nat.cast_nonneg _) (div_nonneg (log_nonneg (by norm_num)) hL.le)
  have lift : (torusPhases ((absolutePhase L n):UnitTorus k) i:ℝ)=Int.fract h := by
    apply (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1:ℝ)) (a := 0)
      (by simpa only [zero_add] using (torusPhases ((absolutePhase L n):UnitTorus k) i).property)
      (by rw [zero_add]; exact ⟨Int.fract_nonneg h,Int.fract_lt_one h⟩)).mp
    rw [torusPhases,phaseLift_coe,AddCircle.coe_fract]
    change n • ((log 2/L i:ℝ):AddCircle (1:ℝ))=((h:ℝ):AddCircle (1:ℝ))
    rw [← AddCircle.coe_nsmul,nsmul_eq_mul]
  have r : exp (-L i)=(A i).ρ^M := by
    change exp (- -log ((A i).ρ^M))=_
    rw [neg_neg,exp_log (pow_pos (A i).pos _)]
  have frac : h-(absoluteDepth L n i:ℝ)=Int.fract h := by
    unfold Int.fract
    rw [← natCast_floor_eq_intCast_floor h0]
    rfl
  have eq := clock_aspect hL ((n:ℝ)*log 2) 0 (absoluteDepth L n i)
  rw [mul_zero,exp_zero,one_mul,r,zero_add,mul_div_assoc,frac,exp_neg,exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2)] at eq
  simpa only [absoluteAspect,lift,one_div] using eq

theorem absolute_depth_mono {k : ℕ} (L : Fin k → ℝ) (hL : ∀ i,0 < L i) {n m : ℕ} (h : n ≤ m) (i : Fin k) :
    absoluteDepth L n i ≤ absoluteDepth L m i :=
  Nat.floor_mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (div_nonneg (log_nonneg (by norm_num)) (hL i).le))

theorem relative_stop_scale {k : ℕ} (A : Fin k → Axis) {M : ℕ} (M0 : 0 < M) {n m : ℕ} (h : n ≤ m) (i : Fin k) :
    let L := blockLengths A M
    let b := (A i).ρ^M
    b^absoluteDepth L n i * b^(absoluteDepth L m i-absoluteDepth L n i) =
      (1/(2:ℝ)^m)*absoluteAspect L m i := by
  intro L b
  rw [← pow_add,Nat.add_sub_of_le (absolute_depth_mono L (blockLengths_pos A M0) h i)]
  exact absolute_depth_scale A M0 m i

theorem Axis.word_through (A : Axis) {K : Set ℝ} (inv : K=⋃ i,A.act i '' K)
    (n : ℕ) : ∀ x ∈ K, ∃ w : List (Fin A.N),w.length=n ∧ x ∈ A.word w '' K := by
  induction n with
  | zero => exact fun x hx => ⟨[],rfl,x,hx,rfl⟩
  | succ n ih =>
    intro x hx
    rw [inv] at hx
    obtain ⟨i,y,hy,rfl⟩ := mem_iUnion.mp hx
    obtain ⟨w,len,z,hz,eq⟩ := ih y hy
    exact ⟨i::w,by simp [len],z,hz,congrArg (A.act i) eq⟩

theorem aligned_gradient_crop {k : ℕ} (A : Fin k → Axis) (K : Fin k → Set ℝ)
    (inside : ∀ i,K i ⊆ Icc (A i).lo (A i).hi) (inv : ∀ i,K i=⋃ j,(A i).act j '' K i)
    {M : ℕ} (M0 : 0 < M) (x₀ : Fin k → ℝ) (xK : ∀ i,x₀ i ∈ K i)
    {V : Set (Fin k → ℝ)} (openV : IsOpen V) (regular : (fun i => (x₀ i)⁻¹) ∈ V) :
    let L := blockLengths A M
    ∃ n : ℕ, ∃ w : (i : Fin k) → List (Fin (A i).N),
      (∀ i,(w i).length=M*absoluteDepth L n i) ∧
      (∀ i,x₀ i ∈ (A i).word (w i) '' K i) ∧
      ∀ x : Fin k → ℝ, (∀ i,x i ∈ (A i).word (w i) '' Icc (A i).lo (A i).hi) → (fun i => (x i)⁻¹) ∈ V := by
  intro L
  have xc (i) : 0 < x₀ i := (A i).away.trans_le (inside i (xK i)).1
  have cont : ContinuousAt (fun x : Fin k → ℝ => fun i => (x i)⁻¹) x₀ :=
    continuousAt_pi.mpr (fun i => (continuous_apply i).continuousAt.inv₀ (xc i).ne')
  obtain ⟨δ,δ0,near⟩ := Metric.mem_nhds_iff.mp (cont.preimage_mem_nhds (openV.mem_nhds regular))
  have small : ∀ᶠ n : ℕ in atTop, ∀ i,(1/(2:ℝ)^n)*(exp (L i)*((A i).hi-(A i).lo)) < δ := by
    apply eventually_all.mpr
    intro i
    have t : Tendsto (fun n : ℕ => 1/(2:ℝ)^n) atTop (𝓝 0) := by
      simpa only [one_div,← inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : 0 ≤ (2:ℝ)⁻¹) (by norm_num : (2:ℝ)⁻¹ < 1)
    have tt := t.mul_const (exp (L i)*((A i).hi-(A i).lo))
    exact (tt.eventually (gt_mem_nhds (by simpa using δ0))).mono (fun n h => h)
  obtain ⟨n,sn⟩ := small.exists
  choose w len hit using fun i => (A i).word_through (inv i) (M*absoluteDepth L n i) (x₀ i) (xK i)
  refine ⟨n,w,len,hit,?_⟩
  intro x hx
  apply near
  apply Metric.mem_ball.mpr
  apply (dist_pi_lt_iff δ0).mpr
  intro i
  obtain ⟨z,hz,hx'⟩ := hx i
  obtain ⟨z₀,hz₀,h₀⟩ := hit i
  have h₁ := inside i hz₀
  rw [Real.dist_eq,← hx',← h₀,(A i).word_sub,abs_mul,abs_of_nonneg (pow_nonneg (A i).pos.le _),len, pow_mul,
    absolute_depth_scale A M0]
  have d : |z-z₀| ≤ (A i).hi-(A i).lo := abs_le.mpr ⟨by linarith [hz.1,h₁.2],by linarith [hz.2,h₁.1]⟩
  have aspect := (absolute_aspect_bounds L (blockLengths_pos A M0) n i).2
  calc _ ≤ (1/(2:ℝ)^n)*exp (L i)*((A i).hi-(A i).lo) :=
          mul_le_mul (mul_le_mul_of_nonneg_left aspect (by positivity)) d (abs_nonneg _) (by positivity)
       _ < δ := by rw [mul_assoc]; exact sn i

#print axioms absolute_depth_scale
#print axioms relative_stop_scale
#print axioms aligned_gradient_crop

end
end BanajiYu.Continue45
