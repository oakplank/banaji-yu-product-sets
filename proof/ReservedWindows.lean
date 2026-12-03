import ReservedPressure
import GradientWindows
import WindowFourier

/-! Neighborhood and Fourier bounds for actual independently sampled
uniform suffix laws. The only dimension hypothesis is the sum attached
to the original homogeneous coordinate systems. -/

open MeasureTheory Filter Set FractalGeometry FractalGeometry.Lq
open scoped ENNReal

namespace BanajiYu.Continue45

noncomputable section

theorem reserved_gradient_windows {k : ℕ} (A : Fin (k+1) → Axis)
    (supercrit : 1 < ∑ i, Real.log (A i).N/Real.log (1/(A i).ρ)) :
    ∀ᶠ m : ℕ in atTop,
      let L := blockLengths A (m+2)
      let turn := torusTurn (Real.log 2) L
      ∀ᵐ v ∂Measure.pi (fun i => (A i).gradient), ∀ s ∈ Ico (0:ℝ) 1,
        ∃ V : Set (Fin (k+1) → ℝ), IsOpen V ∧ v ∈ V ∧ ∃ C > (0:ℝ), ∀ w ∈ V,
        ∀ x : clockGroup turn, ∀ t u : ℝ, 0 < u → u ≤ 1 →
          differenceLaw (clockProjection (fun i => suffixLaw (A i) m) L w (torusPhases (x:UnitTorus (k+1))))
            (window t u) ≤ ENNReal.ofReal (C*u^s) := by
  filter_upwards [suffix_pressure A supercrit] with m pressure
  let L := blockLengths A (m+2)
  let μ (i : Fin (k+1)) := suffixLaw (A i) m
  let I (i : Fin (k+1)) := suffixAlphabet (A i) m
  let p (i : Fin (k+1)) := suffixWeight (A i) m
  let d (i : Fin (k+1)) := suffixDigit (A i) m
  have rn (i : Fin (k+1)) : (A i).ρ^(m+2) < 1 := pow_lt_one₀ (A i).pos.le (A i).small (by omega)
  have positive (i : Fin (k+1)) (j : I i) : 0 < (p i j).toReal := by
    have card : (0:ℝ)<Fintype.card (suffixAlphabet (A i) m) :=
      by exact_mod_cast (Nat.zero_lt_of_lt (show 1<Fintype.card (suffixAlphabet (A i) m) from suffix_many _ _))
    change 0<(ENNReal.ofReal ((Fintype.card (suffixAlphabet (A i) m):ℝ)⁻¹)).toReal
    rw [ENNReal.toReal_ofReal (inv_nonneg.mpr card.le)]
    exact inv_pos.mpr card
  choose H H0 axisBound using fun i => blockLaw_bounded (suffix_many (A i) m) (pow_nonneg (A i).pos.le (m+2))
    (rn i) (d i)
  have hull (i : Fin (k+1)) : ∀ᵐ z ∂μ i, |z| ≤ ∑ j,H j :=
    (axisBound i).mono (fun _ hz => hz.trans (Finset.single_le_sum (fun j _ => H0 j) (Finset.mem_univ i)))
  let (i : Fin (k+1)) : Nonempty (I i) := ⟨fun _ => anchor (A i)⟩
  have stat (i : Fin (k+1)) : μ i=∑ j,p i j • (μ i).map (fun x => Real.exp (-L i)*x+d i j) := by
    have rate : Real.exp (-L i)=(A i).ρ^(m+2) := by
      change Real.exp (- -Real.log ((A i).ρ^(m+2)))=_
      rw [neg_neg,Real.exp_log (pow_pos (A i).pos _)]
    rw [rate]
    exact blockLaw_stationary (suffix_many (A i) m) (pow_nonneg (A i).pos.le _) (rn i) (d i)
  exact physical_nearby_gradient_windows A (m+2) (by omega) I μ p d
    (fun i => reservedCode (A i) (anchor (A i)) m) (fun i _ => anchor (A i)) positive
    (Finset.sum_nonneg (fun j _ => H0 j)) hull stat pressure

theorem reserved_gradient_fourier {k : ℕ} (A : Fin (k+1) → Axis)
    (supercrit : 1 < ∑ i, Real.log (A i).N/Real.log (1/(A i).ρ)) :
    ∀ᶠ m : ℕ in atTop,
      let L := blockLengths A (m+2)
      let turn := torusTurn (Real.log 2) L
      ∀ᵐ v ∂Measure.pi (fun i => (A i).gradient), ∀ ε ∈ Ioo (0:ℝ) 1,
        ∃ V : Set (Fin (k+1) → ℝ), IsOpen V ∧ v ∈ V ∧ ∃ B > (0:ℝ), ∀ w ∈ V,
        ∀ x : clockGroup turn, ∀ U > (0:ℝ),
          (∫ t in Metric.ball (0:ℝ) U, ‖charFun (clockProjection (fun i => suffixLaw (A i) m)
            L w (torusPhases (x:UnitTorus (k+1)))) t‖^2) ≤ B*U^ε := by
  filter_upwards [reserved_gradient_windows A supercrit] with m hm
  filter_upwards [hm] with v hv ε he
  let s := 1-ε
  let d := 1-ε/2
  have s0 : 0 < s := by dsimp [s]; linarith [he.2]
  have sd : s < d := by dsimp [s,d]; linarith [he.1]
  have d1 : d < 1 := by dsimp [d]; linarith [he.1]
  obtain ⟨V,opened,atv,C,hC,win⟩ := hv d ⟨(s0.trans sd).le,d1⟩
  obtain ⟨B,hB,band⟩ := uniform_window_fourier s0 sd d1.le hC.le
  refine ⟨V,opened,atv,B,hB,?_⟩
  intro w hw x U hU
  have est := band _ (win w hw x 0) U hU
  simpa only [s,sub_sub_cancel] using est

#print axioms reserved_gradient_windows
#print axioms reserved_gradient_fourier

end
end BanajiYu.Continue45
