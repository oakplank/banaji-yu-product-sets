import PhysicalTerminal
import PrefixPressure

/-! Actual stopped words and their weights at dyadic physical time. A
supercritical digit pressure controls their second moment at every phase. -/

open MeasureTheory Filter Set FractalGeometry FractalGeometry.Lq
open scoped ENNReal

namespace BanajiYu.Continue45

noncomputable section

abbrev dyadicWord {k : ℕ} (I : Fin k → Type) (L : Fin k → ℝ) (θ : ClockPhases k) (n : ℕ) :=
  (i : Fin k) → Fin (clockDepth ((n:ℝ)*Real.log 2) L θ i) → I i

def dyadicWeight {k : ℕ} {I : Fin k → Type} (p : (i : Fin k) → I i → ℝ≥0∞) (L : Fin k → ℝ)
    (θ : ClockPhases k) (n : ℕ) (u : dyadicWord I L θ n) :=
  ∏ i,∏ j,(p i (u i j)).toReal

def dyadicShift {k : ℕ} {I : Fin k → Type} (d : (i : Fin k) → I i → ℝ) (v L : Fin k → ℝ)
    (θ : ClockPhases k) (n : ℕ) (u : dyadicWord I L θ n) :=
  ∑ i,v i*(Real.exp (L i*(θ i:ℝ))*prefixShift (Real.exp (-L i)) (d i) (u i))

def digitPair {k : ℕ} {I : Fin k → Type} [∀ i, Fintype (I i)] (p : (i : Fin k) → I i → ℝ≥0∞)
    (i : Fin k) := ∑ j,(p i j).toReal^2

theorem physical_dyadic_word_weights {k : ℕ} (I : Fin k → Type) [∀ i, Fintype (I i)]
    (μ : Fin k → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (p : (i : Fin k) → I i → ℝ≥0∞) (d : (i : Fin k) → I i → ℝ) (L v : Fin k → ℝ)
    (hL : ∀ i, 0 < L i) (stat : ∀ i, μ i=∑ j,p i j • (μ i).map (fun x => Real.exp (-L i)*x+d i j))
    (θ : ClockPhases k) (n : ℕ) :
    (∑ u,dyadicWeight p L θ n u=1) ∧
    clockProjection μ L v θ = ∑ u,ENNReal.ofReal (dyadicWeight p L θ n u) •
      (clockProjection μ L v ((nextPhase (Real.log 2) L)^[n] θ)).map
        (fun x => (1/(2:ℝ)^n)*x+dyadicShift d v L θ n u) := by
  obtain ⟨total,finite,law⟩ := actual_dyadic_prefix I μ p d L hL stat v θ n
  let C := dyadicBlock I μ p d L hL stat n
  have wt (u : dyadicWord I L θ n) :
      (∏ i,C.p θ i (u i)).toReal=dyadicWeight p L θ n u := by
    change (∏ i,∏ j,p i (u i j)).toReal=_
    simp only [dyadicWeight,ENNReal.toReal_prod]
  constructor
  · simp_rw [← wt]
    have summed := congrArg ENNReal.toReal total
    rw [ENNReal.toReal_sum (fun i _ => finite i),ENNReal.toReal_one] at summed
    exact summed
  · simp_rw [← wt]
    exact law

theorem physical_raw_pair_decay {k : ℕ} (I : Fin k → Type) [∀ i, Fintype (I i)]
    (p : (i : Fin k) → I i → ℝ≥0∞) (L : Fin k → ℝ) (hL : ∀ i, 0 < L i)
    (positive : ∀ i, 0 < digitPair p i) (supercrit : 1 < ∑ i, -Real.log (digitPair p i)/L i) :
    ∀ᶠ n : ℕ in atTop, ∀ θ : ClockPhases k,
      (∑ u : dyadicWord I L θ n,(dyadicWeight p L θ n u)^2) ≤ dyadicDecay 1 n := by
  have ha : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨ε,he,bound⟩ := clocks_supercritical (digitPair p) L positive hL ha supercrit
  filter_upwards [bound] with n hn θ
  let depth := clockDepth ((n:ℝ)*Real.log 2) L θ
  have pairs := joint_word_squares I (fun i j => (p i j).toReal) depth
  change (∑ u : dyadicWord I L θ n,(dyadicWeight p L θ n u)^2)=∏ i,(digitPair p i)^(depth i) at pairs
  rw [pairs]
  have rounded (i : Fin k) : depth i=⌊(θ i:ℝ)+n*(Real.log 2/L i)⌋₊ := by
    dsimp [depth,clockDepth]; rw [mul_div_assoc]
  have pressure := hn (fun i => (θ i:ℝ)) (fun i => (θ i).property)
  simp_rw [← rounded] at pressure
  apply (Real.log_le_log_iff (Finset.prod_pos (fun i _ => pow_pos (positive i) _))
    (show 0 < dyadicDecay 1 n by unfold dyadicDecay; positivity)).mp
  unfold dyadicDecay
  rw [Real.log_rpow (by norm_num)]
  nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg n) ha.le) he.le]

#print axioms physical_dyadic_word_weights
#print axioms physical_raw_pair_decay

end
end BanajiYu.Continue45
