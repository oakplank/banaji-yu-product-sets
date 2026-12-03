import BlockRealization
import PhysicalWindows

/-! An actual common-scale clock for independent homogeneous coordinate laws.
The alphabets depend on the integer number of blocks taken in that phase. -/

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace BanajiYu.Continue45

noncomputable section

def prefixShift {J : Type*} {n : ℕ} (r : ℝ) (d : J → ℝ) (w : Fin n → J) : ℝ :=
  ∑ i : Fin n, r^(i:ℕ)*d (w i)

private lemma prefixShift_cons {J : Type*} {n : ℕ} (r : ℝ) (d : J → ℝ) (i : J) (w : Fin n → J) :
    prefixShift r d (Fin.cons i w) = r*prefixShift r d w+d i := by
  unfold prefixShift
  rw [Fin.sum_univ_succ]
  simp [pow_succ',Finset.mul_sum,mul_assoc,add_comm]

/-- Iterate one stationary prefix split to every nonnegative word length,
including zero. Word weights retain all multiplicities under projection. -/
theorem stationary_prefix_split {J : Type*} [Fintype J] (μ : Measure ℝ)
    (p : J → ℝ≥0∞) (r : ℝ) (d : J → ℝ)
    (stat : μ = ∑ j, p j • μ.map (fun x => r*x+d j)) (n : ℕ) :
    μ = ∑ w : Fin n → J, (∏ i, p (w i)) • μ.map (fun x => r^n*x+prefixShift r d w) := by
  classical
  induction n with
  | zero => simp [prefixShift]
  | succ n ih =>
    calc
      μ = ∑ j, p j • μ.map (fun x => r*x+d j) := stat
      _ = ∑ j, ∑ w : Fin n → J, (p j * ∏ i, p (w i)) •
          μ.map (fun x => r^(n+1)*x+(r*prefixShift r d w+d j)) := by
        apply Finset.sum_congr rfl
        intro j _
        conv_lhs => rw [ih]
        rw [Measure.map_finset_sum' (by fun_prop),Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro w _
        rw [Measure.map_smul _ (by fun_prop),smul_smul,Measure.map_map (by fun_prop) (by fun_prop)]
        congr 2
        funext x
        dsimp [Function.comp_def]
        rw [pow_succ]
        ring
      _ = _ := by
        let f (x : J × (Fin n → J)) := (p x.1 * ∏ i, p (x.2 i)) •
          μ.map (fun y => r^(n+1)*y+(r*prefixShift r d x.2+d x.1))
        calc
          _ = ∑ x : J × (Fin n → J), f x := (Fintype.sum_prod_type f).symm
          _ = _ := by
            apply Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n+1) => J))
            intro x
            change (p x.1 * ∏ i, p (x.2 i)) • _ =
              (∏ i, p ((Fin.cons x.1 x.2 : Fin (n+1) → J) i)) •
                μ.map (fun y => r^(n+1)*y+prefixShift r d (Fin.cons x.1 x.2))
            rw [Fin.prod_univ_succ,prefixShift_cons]
            simp

abbrev ClockPhases (k : ℕ) := Fin k → Set.Ico (0:ℝ) 1

def clockDepth {k : ℕ} (a : ℝ) (L : Fin k → ℝ) (θ : ClockPhases k) (i : Fin k) : ℕ :=
  ⌊(θ i:ℝ)+a/L i⌋₊

def nextPhase {k : ℕ} (a : ℝ) (L : Fin k → ℝ) (θ : ClockPhases k) : ClockPhases k :=
  fun i => ⟨Int.fract ((θ i:ℝ)+a/L i),Int.fract_nonneg _,Int.fract_lt_one _⟩

/-- The scalar model for the actual independent coordinate laws. Any subgroup
of phases invariant under `nextPhase` inherits this same step identity. -/
def physicalClock {k : ℕ} (I : Fin k → Type) [∀ i, Fintype (I i)]
    (μ : Fin k → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (p : (i : Fin k) → I i → ℝ≥0∞) (d : (i : Fin k) → I i → ℝ)
    (a : ℝ) (ha : 0 ≤ a) (L : Fin k → ℝ) (hL : ∀ i, 0 < L i)
    (stat : ∀ i, μ i = ∑ j, p i j • (μ i).map (fun z => Real.exp (-L i)*z+d i j)) :
    CoordinateBlock k (ClockPhases k) where
  J θ i := Fin (clockDepth a L θ i) → I i
  finite _ _ := inferInstance
  μ := μ
  prob _ := inferInstance
  T := nextPhase a L
  b := Real.exp (-a)
  p _ i w := ∏ l, p i (w l)
  digit _ i := prefixShift (Real.exp (-L i)) (d i)
  scale θ i := (Real.exp (-L i))^(clockDepth a L θ i)
  aspect θ i := Real.exp (L i*(θ i:ℝ))
  advance θ i := by
    have hpos := add_nonneg (θ i).property.1 (div_nonneg ha (hL i).le)
    have hn : (clockDepth a L θ i : ℝ) = (⌊(θ i:ℝ)+a/L i⌋ : ℤ) :=
      natCast_floor_eq_intCast_floor hpos
    refine (clock_aspect (hL i) a (θ i:ℝ) (clockDepth a L θ i)).trans ?_
    rw [hn]
    rfl
  split θ i := stationary_prefix_split _ _ _ _ (stat i) (clockDepth a L θ i)

/-- Substitute the independent infinite uniform block series for each thick
coordinate, with no assumption on the rational relations among the logarithms. -/
def thickClock {k : ℕ} (I : Fin k → Type) [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
    [∀ i, MeasurableSpace (I i)] [∀ i, DiscreteMeasurableSpace (I i)]
    (hI : ∀ i, 2 ≤ Fintype.card (I i)) (d : (i : Fin k) → I i → ℝ)
    (a : ℝ) (ha : 0 ≤ a) (L : Fin k → ℝ) (hL : ∀ i, 0 < L i) :
    CoordinateBlock k (ClockPhases k) :=
  physicalClock I (fun i => blockLaw (hI i) (Real.exp (-L i)) (d i))
    (fun i _ => ENNReal.ofReal (Fintype.card (I i):ℝ)⁻¹) d a ha L hL
    (fun i => blockLaw_stationary (hI i) (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (hL i))) (d i))

#print axioms stationary_prefix_split
#print axioms physicalClock
#print axioms thickClock

end
end BanajiYu.Continue45

