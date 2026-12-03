import PhysicalPressure
import PhysicalMeasurability
import OrderTwoClock

/-! At a direction with almost-sure exponential word separation, a
supercritical raw digit pressure gives full correlation dimension,
uniformly on all reachable phases of the true dyadic clock. -/

open MeasureTheory Filter Topology Set FractalGeometry FractalGeometry.Lq
open scoped ENNReal

namespace BanajiYu.Continue45

noncomputable section

theorem physical_full_second_rate {k : ℕ} (I : Fin k → Type) [∀ i, Fintype (I i)]
    (μ : Fin k → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (p : (i : Fin k) → I i → ℝ≥0∞) (d : (i : Fin k) → I i → ℝ) (L v : Fin k → ℝ)
    (hL : ∀ i, 0 < L i) (stat : ∀ i, μ i=∑ j,p i j • (μ i).map (fun x => Real.exp (-L i)*x+d i j))
    (digit : (i : Fin k) → I i) (positive : ∀ i j, 0 < (p i j).toReal)
    (supercrit : 1 < ∑ i, -Real.log (digitPair p i)/L i)
    {H K : ℝ} (hH : 0 ≤ H) (hull : ∀ i, ∀ᵐ x ∂μ i, |x| ≤ H) (hK : 0 ≤ K)
    (carried : ∀ θ, clockProjection μ L v θ (Icc (-K) K)ᶜ=0) (small : 4*K < 1) :
    let turn := torusTurn (Real.log 2) L
    let θ (x : clockGroup turn) := torusPhases (x:UnitTorus k)
    ∀ (R : ℕ), 1 ≤ R → ∀ sep : ℕ → Set (clockGroup turn), (∀ n, MeasurableSet (sep n)) →
    (∀ᵐ x ∂clockHaar turn, ∀ᶠ n : ℕ in atTop, x ∈ sep n) →
    (∀ n x, x ∈ sep n → ∀ u w : dyadicWord I L (θ x) n, u ≠ w →
      1/(2:ℝ)^(R*n) ≤ |(2:ℝ)^n*dyadicShift d v L (θ x) n u-(2:ℝ)^n*dyadicShift d v L (θ x) n w|) →
    ∀ b < (1:ℝ), ∀ᶠ n : ℕ in atTop, ∀ x, lqSum (clockProjection μ L v (θ x)) 2 n ≤ dyadicDecay b n := by
  intro turn θ R hR sep sm sae gap
  let law (x : clockGroup turn) := clockProjection μ L v (θ x)
  let J (x : clockGroup turn) (n : ℕ) := dyadicWord I L (θ x) n
  let w (x : clockGroup turn) (n : ℕ) := dyadicWeight p L (θ x) n
  let y (x : clockGroup turn) (n : ℕ) (u : J x n) := (2:ℝ)^n*dyadicShift d v L (θ x) n u
  let T (x : clockGroup turn) := groupTurn turn+x
  let S (x : clockGroup turn) := -groupTurn turn+x
  have undo : Function.LeftInverse T S := by intro x; dsimp [T,S]; abel
  have preserve : MeasurePreserving S (clockHaar turn) (clockHaar turn) :=
    measurePreserving_add_left (clockHaar turn) _
  have compact (x) : law x (Icc (-1:ℝ) 1)ᶜ=0 := measure_mono_null
    (compl_subset_compl.mpr (Icc_subset_Icc (by linarith) (by linarith))) (carried (θ x))
  have rates (q : ℝ) (hq : 1 < q) := physical_reachable_moment_rate I μ p d L v stat digit
    (fun i => positive i (digit i)) hH hull hL hK carried small hq.le
  apply full_second_rate (clockHaar turn) law hK (fun x => carried (θ x)) rates
  intro q hq
  obtain ⟨τ,lim,upper⟩ := rates q hq.1
  have pos (x n) (j : J x n) : 0 < w x n j :=
    Finset.prod_pos (fun i _ => Finset.prod_pos (fun l _ => positive i (j i l)))
  have total (x n) : ∑ j,w x n j=1 := (physical_dyadic_word_weights I μ p d L v hL stat (θ x) n).1
  have pairs := physical_raw_pair_decay I p L hL (fun i =>
    (sq_pos_of_pos (positive i (digit i))).trans_le
      (Finset.single_le_sum (fun j _ => sq_nonneg (p i j).toReal) (Finset.mem_univ (digit i)))) supercrit
  have raw := raw_moment_from_pairs J w (fun x n j => (pos x n j).le) total
    (pairs.mono (fun _ hn x => hn (θ x))) hq.1 hq.2.le
  have split (x n) : law x=((atomicMeasure Finset.univ (w x n) (y x n)).conv (law (T^[n] x))).map
      (fun z => z/2^n+0) := by
    apply rescaled_prefix_law (law x) (law (T^[n] x)) (w x n) (dyadicShift d v L (θ x) n)
    have rep : θ (T^[n] x)=(nextPhase (Real.log 2) L)^[n] (θ x) :=
      ((torus_clock_step (Real.log 2) L).iterate_right n) x
    have trueLaw := (physical_dyadic_word_weights I μ p d L v hL stat (θ x) n).2
    rw [← rep] at trueLaw
    exact trueLaw
  have em (n : ℕ) : Measurable (fun x => lqSum (law x) q n) :=
    measurable_projected_moment μ _ (fun i => measurable_const.mul
      (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_clock_lift turn i)))) n q
  have pressure := ae_clock_pressure_bound (clockHaar turn) undo preserve law compact J w y pos split
    R hR sep sm sae gap hq.1 em lim upper raw
  have flat := physical_ae_terminal_flattening I μ p d L hL stat v digit (fun i => positive i (digit i))
    hH hull hK carried small
  filter_upwards [pressure,flat,lim] with x bound flatten hx hd deficit
  have eq : lqSpectrum (law x) q=τ := hx.liminf_eq
  rw [eq]
  exact bound (flatten q hq.1 hd deficit)

#print axioms physical_full_second_rate

end
end BanajiYu.Continue45
