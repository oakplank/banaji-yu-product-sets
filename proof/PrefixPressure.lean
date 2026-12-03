import PrefixEstimate

/-! Real-line flattening rules out a deficit below the raw prefix pressure.
The finite prefixes may start at different phases if they end at the
same terminal law. Only an unbounded set of suitable times is needed. -/

open MeasureTheory Filter Topology Set FractalGeometry FractalGeometry.Lq

namespace BanajiYu.Continue45

noncomputable section

def dyadicDecay (t : ℝ) (n : ℕ) := (2:ℝ)^(-(t*n))

private theorem decay_mul (u v : ℝ) (n : ℕ) :
    dyadicDecay u n*dyadicDecay v n=dyadicDecay (u+v) n := by
  unfold dyadicDecay
  rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
  congr 1; ring

private theorem decay_div (u v : ℝ) (n : ℕ) :
    dyadicDecay u n/dyadicDecay v n=dyadicDecay (u-v) n := by
  unfold dyadicDecay
  rw [← Real.rpow_sub (by norm_num : (0:ℝ)<2)]
  congr 1; ring

private theorem decay_scale (u : ℝ) (R n : ℕ) :
    dyadicDecay u (R*n)=dyadicDecay (u*R) n := by
  unfold dyadicDecay; push_cast; congr 1; ring

private theorem two_decay_terms (a b c C D : ℝ) (ab : a < b) (ac : a < c) :
    ∀ᶠ n : ℕ in atTop, C*dyadicDecay b n+D*dyadicDecay c n < dyadicDecay a n := by
  have van (t : ℝ) (ht : 0 < t) : Tendsto (dyadicDecay t) atTop (𝓝 0) := by
    have small : (2:ℝ)^(-t)<1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    apply (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg (by norm_num) _) small).congr
    intro n
    rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num)]
    unfold dyadicDecay; congr 1; ring
  have limit : Tendsto (fun n => C*dyadicDecay (b-a) n+D*dyadicDecay (c-a) n) atTop (𝓝 0) := by
    simpa using ((van _ (sub_pos.mpr ab)).const_mul C).add ((van _ (sub_pos.mpr ac)).const_mul D)
  filter_upwards [limit.eventually (gt_mem_nhds zero_lt_one)] with n hn
  have h := mul_lt_mul_of_pos_right hn (show 0 < dyadicDecay a n by unfold dyadicDecay; positivity)
  simpa only [add_mul,mul_assoc,decay_mul,sub_add_cancel,one_mul] using h

/-- If a sequence of separated prefixes ends in a flattening terminal law
and its whole moments attain the same exponent at the two matched scales,
the raw prefix pressure is at most the spectrum of the terminal law. -/
theorem terminal_pressure_bound {Z : Type*} (J : Z → ℕ → Type) [∀ z n, Fintype (J z n)]
    (w y : (z : Z) → (n : ℕ) → J z n → ℝ) (weight : ∀ z n i, 0 < w z n i)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hull : ν (Icc (-1:ℝ) 1)ᶜ=0)
    {q : ℝ} (hq : 1 < q) (flat : Flattening ν q) (R : ℕ) (hR : 1 ≤ R) {d : ℝ}
    (good : ∀ δ > 0, ∃ᶠ n : ℕ in atTop, ∃ z : Z,
      let η := (atomicMeasure Finset.univ (w z n) (y z n)).conv ν
      let τ := lqSpectrum ν q
      (∀ i j, i ≠ j → 1/(2:ℝ)^(R*n) ≤ |y z n i-y z n j|) ∧
      dyadicDecay ((τ+δ)*(1+R)) n ≤ lqSum η q (R*n) ∧
      lqSum η q 0 ≤ dyadicDecay (τ-δ) n ∧ (∑ i,(w z n i)^q) ≤ dyadicDecay (d-δ) n) :
    d ≤ lqSpectrum ν q := by
  classical
  by_contra contra
  let τ := lqSpectrum ν q
  have gap : τ < d := lt_of_not_ge contra
  let κ := (d-τ)/4
  have hk : 0 < κ := by dsimp [κ]; linarith
  have rr : (0:ℝ)<R := by exact_mod_cast hR
  have q1 : 0 < q-1 := by linarith
  let σ := κ/((R:ℝ)*(q-1))
  obtain ⟨ε,he,flatten⟩ := flat σ (div_pos hk (mul_pos rr q1))
  let δ := min (ε*R/(2*(R+2))) (κ/(2*(R+1)))
  have hd : 0 < δ := lt_min (by positivity) (by positivity)
  have d1 : δ*(2*(R+2)) ≤ ε*R :=
    (le_div_iff₀ (by positivity : (0:ℝ) < 2*(R+2))).mp (min_le_left ..)
  have d2 : δ*(2*(R+1)) ≤ κ :=
    (le_div_iff₀ (by positivity : (0:ℝ) < 2*(R+1))).mp (min_le_right ..)
  let A := (τ+δ)*(1+R)
  let F := (τ+ε)*R
  let U := (τ-δ)*R
  let V := d-δ
  have deficit1 : A < F+(τ-δ) := by
    dsimp [A,F]; nlinarith only [d1,mul_pos he rr]
  have deficit2 : A < (U-κ)+V := by
    dsimp [A,U,V]; dsimp [κ] at d2 ⊢; nlinarith only [d2,gap]
  let C := (5:ℝ)^(q-1)
  let D := (3:ℝ)^(q-1)*3
  let E := (4:ℝ)^q
  have atR : Tendsto (fun n : ℕ => R*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n (by omega)) tendsto_id
  have tail := atR.eventually (eventually_lqSum_le (ν := ν) (by norm_num : (0:ℝ) ≤ 1)
    hull hq.le (show τ-δ<lqSpectrum ν q by dsimp [τ]; linarith))
  obtain ⟨n,⟨z,sep,lo,coarse,raw⟩,fl,tn,strict⟩ :=
    ((good δ hd).and_eventually ((atR.eventually (flatten 1 zero_lt_one)).and
      (tail.and (two_decay_terms A _ _ (C*D) (C*E) deficit1 deficit2)))).exists
  let η := (atomicMeasure Finset.univ (w z n) (y z n)).conv ν
  have tn' : lqSum ν q (R*n) ≤ dyadicDecay U n := by rw [← decay_scale]; exact tn
  have th : 0 < dyadicDecay κ n := by unfold dyadicDecay; positivity
  have f0 : 0 ≤ dyadicDecay F n := by unfold dyadicDecay; positivity
  have est := flattened_separated_prefix Finset.univ (w z n) (y z n) (fun i _ => weight z n i)
    ν hull hq.le (R*n) (fun i _ j _ => sep i j) th f0 (by
      intro ρ _ finite narrow small
      rw [← decay_scale]
      apply fl ρ finite narrow
      have elevated := Real.rpow_le_rpow (lqSum_nonneg _ _ _) small (one_div_nonneg.mpr q1.le)
      refine elevated.trans_eq ?_
      unfold dyadicDecay; rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
      congr 1; dsimp [σ]; push_cast; field_simp)
  change lqSum η q (R*n) ≤ C*(dyadicDecay F n*(3^(q-1)*(3*lqSum η q 0))+
    (E*lqSum ν q (R*n)/dyadicDecay κ n)*∑ i,(w z n i)^q) at est
  have sum0 : 0 ≤ ∑ i,(w z n i)^q := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (weight z n i).le _
  have e0 : 0 ≤ E := by dsimp [E]; positivity
  have u0 : 0 ≤ dyadicDecay U n := by unfold dyadicDecay; positivity
  have bnd : lqSum η q (R*n) ≤ C*D*dyadicDecay (F+(τ-δ)) n+C*E*dyadicDecay ((U-κ)+V) n := calc
    _ ≤ _ := est
    _ ≤ C*(dyadicDecay F n*(3^(q-1)*(3*dyadicDecay (τ-δ) n))+
          (E*dyadicDecay U n/dyadicDecay κ n)*dyadicDecay V n) := by
      apply mul_le_mul_of_nonneg_left _ (by dsimp [C]; positivity)
      apply add_le_add
      · gcongr
      · exact mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left tn' e0) th.le)
          raw sum0 (div_nonneg (mul_nonneg e0 u0) th.le)
    _ = _ := by
      rw [← decay_mul F,← decay_mul (U-κ),← decay_div U κ]
      dsimp only [D]; ring
  exact (not_lt_of_ge (lo.trans bnd)) strict

#print axioms terminal_pressure_bound

end
end BanajiYu.Continue45
