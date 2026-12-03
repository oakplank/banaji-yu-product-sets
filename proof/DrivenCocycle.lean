import DrivenLocal

/-! Sum the localized estimate over all dyadic parent cells. The tail
after a stop may be different from the present law. -/

open MeasureTheory Set FractalGeometry FractalGeometry.Lq
open scoped ENNReal

namespace BanajiYu.Continue45

private theorem double_cell_masses (μ : Measure ℝ) [IsFiniteMeasure μ] (s : ℕ) (k : ℤ) :
    μ.real (doubleIco ((k:ℝ)/2^s) s) ≤
      μ.real (dyadicIco s (k-1))+μ.real (dyadicIco s k)+μ.real (dyadicIco s (k+1)) := by
  have cover : doubleIco ((k:ℝ)/2^s) s ⊆
      (dyadicIco s (k-1) ∪ dyadicIco s k) ∪ dyadicIco s (k+1) := by
    intro x hx
    have h2 : 0 < (2:ℝ)^s := by positivity
    have hleft : ((k:ℝ)-1)/2^s ≤ x := by
      have h := hx.1
      change (k:ℝ)/2^s-1/2^(s+1) ≤ x at h
      rw [pow_succ] at h
      have h' : ((k:ℝ)-1)/2^s ≤ (k:ℝ)/2^s-1/(2^s*2) := by
        field_simp; linarith
      exact h'.trans h
    have hright : x < ((k:ℝ)+2)/2^s := by
      have h := hx.2
      change x < (k:ℝ)/2^s+3/2^(s+1) at h
      rw [pow_succ] at h
      have h' : (k:ℝ)/2^s+3/(2^s*2) ≤ ((k:ℝ)+2)/2^s := by
        field_simp; linarith
      exact h.trans_le h'
    by_cases hk : x < (k:ℝ)/2^s
    · left; left
      simpa [dyadicIco] using And.intro hleft hk
    by_cases hk1 : x < ((k:ℝ)+1)/2^s
    · exact Or.inl (Or.inr ⟨le_of_not_gt hk,hk1⟩)
    · right
      simpa [dyadicIco,add_assoc,show (1:ℝ)+1=2 by norm_num] using And.intro (le_of_not_gt hk1) hright
  exact (measureReal_mono cover (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))

theorem sum_neighbor_moments (μ : Measure ℝ) [IsFiniteMeasure μ] (s : ℕ)
    (mass : ℤ → ℝ) (mass0 : ∀ k, 0 ≤ mass k)
    (cells : ∀ k, mass k ≤ μ.real (dyadicIco s (k-1))+μ.real (dyadicIco s k)+μ.real (dyadicIco s (k+1)))
    {q : ℝ} (hq : 1 ≤ q) (S : Finset ℤ) :
    ∑ k ∈ S, (mass k)^q ≤
      3^(q-1)*(3*lqSum μ q s) := by
  classical
  let f (k : ℤ) := μ.real (dyadicIco s k)
  have fp (k : ℤ) : 0 ≤ f k := measureReal_nonneg
  have shift (d : ℤ) : ∑ k ∈ S,(f (k+d))^q ≤ lqSum μ q s := by
    have h := sum_le_lqSum μ hq s (S.image (fun k => k+d))
    rwa [Finset.sum_image (fun a _ b _ h => add_right_cancel h)] at h
  have term (k : ℤ) : (mass k)^q ≤
      3^(q-1)*((f (k-1))^q+(f k)^q+(f (k+1))^q) := by
    refine (Real.rpow_le_rpow (mass0 k) (cells k) (by linarith : 0 ≤ q)).trans ?_
    have h := Real.rpow_sum_le_const_mul_sum_rpow (Finset.univ : Finset (Fin 3))
      ![f (k-1),f k,f (k+1)] hq
    simpa [Fin.sum_univ_three, abs_of_nonneg (fp _),add_assoc,f] using h
  have h1 := shift (-1)
  have h2 := shift 0
  have h3 := shift 1
  simp only [add_zero] at h2
  calc
    _ ≤ ∑ k ∈ S,3^(q-1)*((f (k-1))^q+(f k)^q+(f (k+1))^q) := Finset.sum_le_sum (fun k _ => term k)
    _ ≤ _ := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simp only [← sub_eq_add_neg] at h1
      linarith

/-- Global dyadic moment inequality for a stopped projection. The
constant is independent of the coarse and fine times s and m. -/
theorem driven_global_dyadic {J : Type*} [Fintype J] {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (p d : J → ℝ) (hp : ∀ j, 0 ≤ p j)
    (s m c : ℕ) (split : μ = ∑ j, ENNReal.ofReal (p j) •
      ν.map (fun x => (1/(2:ℝ)^(s+c))*x+d j))
    {L : ℝ} (carried : ν (Icc (-L) L)ᶜ = 0) (prepare : 4*L < (2:ℝ)^c)
    {q : ℝ} (hq : 1 ≤ q) :
    lqSum μ q (s+m) ≤ ((2:ℝ)^c+2)^q * (3^(q-1)*3) * lqSum μ q s * lqSum ν q m := by
  classical
  let f (k : ℤ) := μ.real (dyadicIco (s+m) k)^q
  let e := Int.divModEquiv (2^m)
  let A := ((2:ℝ)^c+2)^q*lqSum ν q m
  have A0 : 0 ≤ A := mul_nonneg (Real.rpow_nonneg (by positivity) _) (lqSum_nonneg _ _ _)
  have sel (k : ℤ) : (∑ j : Fin (2^m), f (e.symm (k,j))) ≤ A*μ.real (doubleIco ((k:ℝ)/2^s) s)^q := by
    have h := driven_local_dyadic p d hp s m c split carried prepare ((k:ℝ)/2^s)
      (Finset.range (2^m)) (fun _ => Finset.mem_range.mp) hq
      (fun Q _ => sum_le_lqSum ν hq m Q)
    rw [← Fin.sum_univ_eq_sum_range] at h
    refine (le_of_eq (Finset.sum_congr rfl (fun j _ => ?_))).trans h
    change μ.real (dyadicIco (s+m) (k*(2^m:ℕ)+(j:ℤ)))^q = _
    have hc : dyadicIco (s+m) (k*(2^m:ℕ)+(j:ℤ)) = subIco ((k:ℝ)/2^s) (s+m) j := by
      unfold dyadicIco subIco
      congr 1
      all_goals push_cast
      all_goals rw [pow_add]
      all_goals field_simp
      all_goals ring
    rw [hc]
  have hf : Summable (f ∘ e.symm) := e.symm.summable_iff.mpr (summable_lq μ hq _)
  calc
    _ = ∑' k : ℤ, ∑ j : Fin (2^m), f (e.symm (k,j)) := by
      unfold lqSum
      change (∑' k : ℤ,f k) = _
      rw [← e.symm.tsum_eq f]
      simpa only [Function.comp_apply,tsum_fintype] using hf.tsum_prod
    _ ≤ _ := by
      refine Real.tsum_le_of_sum_le (fun k => Finset.sum_nonneg
        (fun j _ => Real.rpow_nonneg measureReal_nonneg _)) (fun S => ?_)
      calc
        _ ≤ ∑ k ∈ S,A*μ.real (doubleIco ((k:ℝ)/2^s) s)^q := Finset.sum_le_sum (fun k _ => sel k)
        _ = A*∑ k ∈ S,μ.real (doubleIco ((k:ℝ)/2^s) s)^q := (Finset.mul_sum ..).symm
        _ ≤ A*(3^(q-1)*(3*lqSum μ q s)) := mul_le_mul_of_nonneg_left
          (sum_neighbor_moments μ s _ (fun _ => measureReal_nonneg) (double_cell_masses μ s) hq S) A0
        _ = _ := by dsimp [A]; ring

#print axioms sum_neighbor_moments
#print axioms driven_global_dyadic

end BanajiYu.Continue45
