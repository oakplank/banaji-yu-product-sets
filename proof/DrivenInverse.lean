import DrivenLocal
import FractalGeometry.Entropy.Lq.Theorem51
import FractalGeometry.Entropy.Lq.InverseTheorem

/-! Apply the genuine inverse theorem to a terminal law with changing
tails. Larger moments of the next laws give a gain on small collections
of cells at a differentiability point of the terminal spectrum. -/

open MeasureTheory Set Filter Topology FractalGeometry FractalGeometry.Lq
open scoped ENNReal

namespace BanajiYu.Continue45

/-- A uniform upper rate for nearby higher moments bounds the q-mass of
every small selection of cells. The measures may vary with the index. -/
theorem selected_moments_from_rates {Θ : Type*} (ν : Θ → Measure ℝ) [∀ z, IsFiniteMeasure (ν z)]
    (τ : ℝ → ℝ) {q : ℝ} (hq : 1 < q) (hd : DifferentiableAt ℝ τ q)
    (rates : ∀ p, q < p → ∀ b, b < τ p → ∀ᶠ m : ℕ in atTop, ∀ z,
      lqSum (ν z) p m ≤ (2:ℝ)^(-(b*m)))
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ ε > 0, ∀ᶠ m : ℕ in atTop, ∀ z (Q : Finset ℤ),
      (Q.card:ℝ) ≤ (2:ℝ)^((q*deriv τ q-τ q-κ)*m) →
      ∑ j ∈ Q, ((ν z).real (dyadicIco m j))^q ≤ (2:ℝ)^(-((τ q+ε)*m)) := by
  have q0 : 0 < q := by linarith
  obtain ⟨c,hc,slope⟩ := exists_le_sub_of_hasDerivAt hd.hasDerivAt (show 0 < κ/(4*q) by positivity)
  let η := c/2
  let t := η/q
  have hη : 0 < η := by dsimp [η]; positivity
  have ht : 0 < t := div_pos hη q0
  have tq : t*q=η := div_mul_cancel₀ _ q0.ne'
  have p_id : q*(1+t)=q+η := by linarith
  have hsl := slope η hη (show η < c by dsimp [η]; linarith)
  have ident : η*(deriv τ q-κ/(4*q))=t*(q*deriv τ q)-t*κ/4 := by
    dsimp [t]; field_simp
  rw [ident] at hsl
  let ε := t*κ/(2*(1+t))
  have he : 0 < ε := by dsimp [ε]; positivity
  have es : ε*(1+t)=t*κ/2 := by dsimp [ε]; field_simp
  have expo : (q*deriv τ q-τ q-κ)*t-(τ (q+η)-t*κ/4) ≤ -(τ q+ε)*(1+t) := by
    nlinarith only [hsl,es]
  refine ⟨ε,he,?_⟩
  filter_upwards [rates (q+η) (by linarith) (τ (q+η)-t*κ/4) (by nlinarith [mul_pos ht hκ])]
    with m hm z Q card
  let a (j : ℤ) := (ν z).real (dyadicIco m j)
  have a0 (j : ℤ) : 0 ≤ a j := measureReal_nonneg
  have hpow := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg Q (f := fun j => (a j)^q)
    (show 1 ≤ 1+t by linarith) (fun j _ => Real.rpow_nonneg (a0 j) _)
  simp_rw [← Real.rpow_mul (a0 _),p_id] at hpow
  have qsum : ∑ j ∈ Q, (a j)^(q+η) ≤ (2:ℝ)^(-((τ (q+η)-t*κ/4)*m)) :=
    (sum_le_lqSum _ (by linarith : 1 ≤ q+η) m Q).trans (hm z)
  apply (Real.rpow_le_rpow_iff (Finset.sum_nonneg (fun j _ => Real.rpow_nonneg (a0 j) _))
    (by positivity) (show 0 < 1+t by linarith)).mp
  rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
  rw [show 1+t-1=t by ring] at hpow
  calc
    _ ≤ (Q.card:ℝ)^t*∑ j ∈ Q,(a j)^(q+η) := hpow
    _ ≤ ((2:ℝ)^((q*deriv τ q-τ q-κ)*m))^t*(2:ℝ)^(-((τ (q+η)-t*κ/4)*m)) :=
      mul_le_mul (Real.rpow_le_rpow (Nat.cast_nonneg _) card ht.le) qsum
        (Finset.sum_nonneg (fun j _ => Real.rpow_nonneg (a0 j) _)) (by positivity)
    _ ≤ _ := by
      rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      nlinarith only [mul_le_mul_of_nonneg_right expo (Nat.cast_nonneg m)]

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] (ν : ℕ → Measure ℝ)
    [∀ s, IsProbabilityMeasure (ν s)] (J : ℕ → Type) [∀ s, Fintype (J s)]
    (p d : (s : ℕ) → J s → ℝ) (hp : ∀ s j, 0 ≤ p s j) (c : ℕ)
    (split : ∀ s, μ = ∑ j, ENNReal.ofReal (p s j) •
      (ν s).map (fun y => (1/(2:ℝ)^(s+c))*y+d s j))
    {L : ℝ} (carried : ∀ s, ν s (Icc (-L) L)ᶜ = 0) (prepare : 4*L < (2:ℝ)^c)
    {q : ℝ} (hq : 1 < q) (hd : DifferentiableAt ℝ (lqSpectrum μ) q)
    (rates : ∀ v, q ≤ v → ∀ b, b < lqSpectrum μ v → ∀ᶠ m : ℕ in atTop, ∀ s,
      lqSum (ν s) v m ≤ (2:ℝ)^(-(b*m)))

include hp split carried prepare hq hd rates

/-- Establish the two precise local inputs of the upstream inverse theorem
at a terminal law. The exponent in the input concerns the actual next laws. -/
theorem driven_local_spectrum : Proposition413 μ q := by
  let C := (2:ℝ)^c+2
  let τ := lqSpectrum μ q
  constructor
  · intro κ hκ
    obtain ⟨ε,hε,small⟩ := selected_moments_from_rates ν (lqSpectrum μ) hq hd
      (fun v hv => rates v hv.le) (show 0 < κ/2 by positivity)
    refine ⟨ε/2,by positivity,?_⟩
    filter_upwards [small,eventually_le_two_rpow C (show 0 < κ/2 by positivity),
      eventually_le_two_rpow (C^q) (show 0 < ε/2 by positivity)] with m hsel hC hCQ s a D inside count
    have gain := driven_local_dyadic (p s) (d s) (hp s) s m c (split s) (carried s)
      prepare a D inside hq.le (B := (2:ℝ)^(-((τ+ε)*m))) (fun Q hQ => hsel s Q (by
        refine hQ.trans ((mul_le_mul hC count (Nat.cast_nonneg _) (by positivity)).trans ?_)
        rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
        unfold legendre
        apply le_of_eq
        congr 1
        ring))
    refine gain.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg measureReal_nonneg _))
    calc
      _ ≤ (2:ℝ)^(ε/2*m)*(2:ℝ)^(-((τ+ε)*m)) := mul_le_mul_of_nonneg_right hCQ (by positivity)
      _ = _ := by rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]; congr 1; dsimp [τ]; ring
  · intro δ hδ
    filter_upwards [rates q le_rfl (τ-δ/2) (by dsimp [τ]; linarith),
      eventually_le_two_rpow (C^q) (show 0 < δ/2 by positivity)] with m hm hC s a
    have gain := driven_local_dyadic (p s) (d s) (hp s) s m c (split s) (carried s) prepare a
      (Finset.range (2^m)) (fun j => Finset.mem_range.mp) hq.le (B := lqSum (ν s) q m)
      (fun Q _ => sum_le_lqSum (ν s) hq.le m Q)
    refine gain.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg measureReal_nonneg _))
    calc
      _ ≤ (2:ℝ)^(δ/2*m)*(2:ℝ)^(-((τ-δ/2)*m)) :=
        mul_le_mul hC (hm s) (lqSum_nonneg _ _ _) (by positivity)
      _ = _ := by rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]; congr 1; dsimp [τ]; ring

/-- Discrete convolution flattening for a driven terminal law. This applies
the unmodified native Lq inverse theorem. It assumes no fixed IFS for μ. -/
theorem driven_inverse_flattening (support : μ (Icc (3/8:ℝ) (5/8))ᶜ = 0)
    (gap : lqSpectrum μ q < q-1) : Theorem51 μ q :=
  theorem51_of_inverseTheorem inverseTheorem support hq hd gap
    (driven_local_spectrum ν J p d hp c split carried prepare hq hd rates)

#print axioms selected_moments_from_rates
#print axioms driven_local_spectrum
#print axioms driven_inverse_flattening

end BanajiYu.Continue45
