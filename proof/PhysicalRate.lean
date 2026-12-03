import PhysicalSeams
import ReachableRotation
import MomentRate

/-! Common Lq rates on the actual reachable clock. The direction, clock
ratios, digit translations, and number of coordinates are unrestricted. -/

open MeasureTheory Filter Topology Set FractalGeometry FractalGeometry.Lq
open scoped ENNReal

namespace BanajiYu.Continue45

noncomputable section

def torusPhases {k : ℕ} (x : UnitTorus k) : ClockPhases k := fun i => phaseLift (x i)

def torusTurn {k : ℕ} (a : ℝ) (L : Fin k → ℝ) : UnitTorus k := fun i => (a/L i:ℝ)

theorem torus_clock_step {k : ℕ} (a : ℝ) (L : Fin k → ℝ) :
    Function.Semiconj (fun x : clockGroup (torusTurn a L) => torusPhases (x:UnitTorus k))
      (groupTurn (torusTurn a L)+·) (nextPhase a L) := by
  intro x
  funext i
  apply Subtype.ext
  have left := (torusPhases (((groupTurn (torusTurn a L))+x : clockGroup _) : UnitTorus k) i).property
  have right := (nextPhase a L (torusPhases (x:UnitTorus k)) i).property
  apply (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1:ℝ)) (a := 0)
    (by simpa only [zero_add] using left) (by simpa only [zero_add] using right)).mp
  change ((phaseLift (_+_):ℝ) : AddCircle (1:ℝ)) =
    ((Int.fract ((phaseLift ((x:UnitTorus k) i):ℝ)+a/L i) : ℝ) : AddCircle (1:ℝ))
  rw [phaseLift_coe,AddCircle.coe_fract,AddCircle.coe_add,phaseLift_coe,add_comm]
  rfl

variable {k : ℕ} (I : Fin k → Type) [∀ i, Fintype (I i)] (μ : Fin k → Measure ℝ)
  [∀ i, IsProbabilityMeasure (μ i)] (p : (i : Fin k) → I i → ℝ≥0∞)
  (d : (i : Fin k) → I i → ℝ) (L v : Fin k → ℝ)
  (stat : ∀ i, μ i = ∑ j,p i j • (μ i).map (fun y => Real.exp (-L i)*y+d i j))
  (digit : (i : Fin k) → I i) (positive : ∀ i, 0 < (p i (digit i)).toReal)
  {H : ℝ} (hH : 0 ≤ H) (hull : ∀ i, ∀ᵐ x ∂μ i, |x| ≤ H)

include stat positive hH hull

/-- Crossing any subset of the integer seams costs a common constant at
every mesh. One positive-mass digit per coordinate suffices. -/
theorem physical_moment_oscillation {q : ℝ} (hq : 1 ≤ q) :
    ∃ B ≥ (1:ℝ), ∀ s : ℕ, ∃ δ > 0, ∀ x y : UnitTorus k, dist x y < δ →
      lqSum (clockProjection μ L v (torusPhases y)) q s ≤
        B*lqSum (clockProjection μ L v (torusPhases x)) q s := by
  let W := ∏ i,min 1 (p i (digit i)).toReal
  have wpos : 0 < W := Finset.prod_pos fun i _ => lt_min zero_lt_one (positive i)
  have wle (n : Fin k → ℕ) (hn : ∀ i, n i ≤ 1) :
      W ≤ (∏ i,∏ _j : Fin (n i),p i (digit i)).toReal := by
    rw [ENNReal.toReal_prod]
    apply Finset.prod_le_prod₀ (fun i _ => (lt_min zero_lt_one (positive i)).le)
    intro i _
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    rcases (show n i = 0 ∨ n i = 1 by have := hn i; omega) with h|h
    · simpa only [h,pow_zero,ENNReal.toReal_one] using min_le_left (1:ℝ) (p i (digit i)).toReal
    · simpa only [h,pow_one] using min_le_right (1:ℝ) (p i (digit i)).toReal
  let K := (4:ℝ)^q*(3^(q-1)*3)*4^q
  refine ⟨max 1 (K/W^q),le_max_left ..,?_⟩
  intro s
  obtain ⟨δ,hδ,close⟩ := nearby_aspect_lifts v L hH (r := 1/(2:ℝ)^s) (by positivity)
  refine ⟨δ,hδ,?_⟩
  intro x y hd
  obtain ⟨n,m,hn,hm,mesh⟩ := close y x (by rwa [dist_comm])
  let t (z : UnitTorus k) (i : Fin k) : ℝ := phaseLift (z i)
  let E (z : Fin k → ℝ) := lqSum (projectedAxes μ (fun i => v i*Real.exp (L i*z i))) q s
  have curr := (physical_integer_moment I μ p d L stat n (fun i _ => digit i) (t y) v hq s).1
  have other := (physical_integer_moment I μ p d L stat m (fun i _ => digit i) (t x) v hq s).2
  have mid := physical_nearby_moment μ hull _ _ hq s mesh
  change E (fun i => t y i+n i) ≤ 3^(q-1)*(3*E (fun i => t x i+m i)) at mid
  have ynon : 0 ≤ E (t y) := lqSum_nonneg _ _ _
  have xnon : 0 ≤ E (t x) := lqSum_nonneg _ _ _
  have result : W^q*E (t y) ≤ K*E (t x) := calc
    _ ≤ (∏ i,∏ _j : Fin (n i),p i (digit i)).toReal^q*E (t y) :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow wpos.le (wle n hn) (by linarith)) ynon
    _ ≤ 4^q*E (fun i => t y i+n i) := curr
    _ ≤ 4^q*(3^(q-1)*(3*E (fun i => t x i+m i))) :=
      mul_le_mul_of_nonneg_left mid (by positivity)
    _ ≤ 4^q*(3^(q-1)*(3*(4^q*E (t x)))) := by gcongr
    _ = _ := by dsimp only [K]; ring
  change E (t y) ≤ max 1 (K/W^q)*E (t x)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right 1 (K/W^q)) xnon)
  calc
    E (t y) ≤ (K*E (t x))/W^q := (le_div_iff₀ (Real.rpow_pos_of_pos wpos q)).mpr (by linarith)
    _ = (K/W^q)*E (t x) := by ring

/-- For every physical direction, the exponent exists at Haar-almost every
reachable phase. Every smaller exponent works simultaneously at all reachable phases. -/
theorem physical_reachable_moment_rate (hL : ∀ i, 0 < L i) {R : ℝ} (hR : 0 ≤ R)
    (carried : ∀ θ, clockProjection μ L v θ (Icc (-R) R)ᶜ=0) (small : 4*R < 1)
    {q : ℝ} (hq : 1 ≤ q) :
    let turn := torusTurn (Real.log 2) L
    let law (x : clockGroup turn) := clockProjection μ L v (torusPhases (x:UnitTorus k))
    ∃ τ : ℝ, (∀ᵐ x ∂clockHaar turn, Tendsto (lqExponent (law x) q) atTop (𝓝 τ)) ∧
      ∀ b < τ, ∀ᶠ n : ℕ in atTop, ∀ x, lqSum (law x) q n ≤ (2:ℝ)^(-(b*n)) := by
  intro turn law
  have rot := reachable_rotation turn
  obtain ⟨B,hB,hn⟩ := physical_moment_oscillation I μ p d L v stat digit positive hH hull hq
  refine moment_rate_exists rot.1 rot.2 law hR (fun x => carried _) hq
    (K := (3:ℝ)^q*(3^(q-1)*3)) (B := B) ?_ hB ?_ ?_
  · exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by norm_num) (by linarith))
      (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by norm_num) (by linarith)) (by norm_num))
  · intro s m x
    have prod := physical_moment_product I μ p d L v hL stat carried small hq s m (torusPhases x)
    have step := ((torus_clock_step (Real.log 2) L).iterate_right s) x
    change torusPhases (((groupTurn turn+·)^[s] x : clockGroup turn) : UnitTorus k) = _ at step
    rw [← step] at prod
    exact prod
  · intro n
    obtain ⟨δ,hd,hy⟩ := hn n
    exact ⟨δ,hd,fun x y h => hy x y h⟩

#print axioms torus_clock_step
#print axioms physical_moment_oscillation
#print axioms physical_reachable_moment_rate

end
end BanajiYu.Continue45
