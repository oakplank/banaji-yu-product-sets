import ReservedWindows

/-! Construct the gradient probability using the very maps of the requested
attractor. The same care is needed for the sampled reserved coordinate. -/

open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace BanajiYu.Continue45

noncomputable section

theorem blockLaw_carried {J : Type} [Fintype J] [Nonempty J] [MeasurableSpace J] [DiscreteMeasurableSpace J]
    (many : 2 ≤ Fintype.card J) {b : ℝ} (b0 : 0 ≤ b) (b1 : b < 1) (d : J → ℝ)
    {K : Set ℝ} (kc : IsClosed K) (kn : K.Nonempty) (maps : ∀ i,MapsTo (fun x => b*x+d i) K K) :
    blockLaw many b d K=1 := by
  have hm : Measurable (blockSeries b d) := Measurable.tsum (fun n =>
    measurable_const.mul ((measurable_of_countable d).comp (measurable_pi_apply n)))
  have all (ω : ℕ → J) : blockSeries b d ω ∈ K := by
    have h := paired_block_series_mem b0 b1 d (fun _ : Unit => (0:ℝ)) kc kn
      (fun i _ => by simpa only [add_zero] using maps i) ω (fun _ => ())
    simpa only [blockSeries,mul_zero,tsum_zero,add_zero] using h
  have aeK : ∀ᵐ x ∂blockLaw many b d,x ∈ K :=
    (ae_map_iff (p := fun x => x ∈ K) hm.aemeasurable kc.measurableSet).mpr (ae_of_all _ all)
  simpa only [inter_univ,measure_univ] using
    (Measure.measure_inter_eq_of_ae (μ := blockLaw many b d) (s := univ) aeK)

theorem axis_for_attractor {K : Set ℝ} {N : ℕ} {ρ : ℝ}
    (hk : BanajiYu.Review45.IsHomogeneousSeparatedAttractor K N ρ) :
    ∃ A : Axis,A.N=N ∧ A.ρ=ρ ∧ A.μ K=1 ∧ K ⊆ Icc A.lo A.hi ∧
      (∀ i,MapsTo (A.act i) K K) ∧ K=⋃ i,A.act i '' K := by
  obtain ⟨hN,r0,r1,d,lo,hi,lo0,wide,maps,disj,kn,kc,ks,inv⟩ := hk
  let : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  have many : 2 ≤ Fintype.card (Fin N) := by simpa only [Fintype.card_fin]
  let μ := blockLaw many ρ d
  have prob : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (blockLaw _ _ _))
  have mapsK (i) : MapsTo (fun x => ρ*x+d i) K K := by
    intro x hx
    rw [inv]
    exact mem_iUnion.mpr ⟨i,x,hx,rfl⟩
  let A : Axis := {
    N := N, many := hN, ρ := ρ, pos := r0, small := r1, b := d, lo := lo, hi := hi,
    away := lo0, wide := wide, maps := maps, disj := disj, μ := μ, prob := prob,
    mass := blockLaw_carried many r0.le r1 d isClosed_Icc (nonempty_Icc.mpr wide.le) maps,
    stationary := by
      have stat := blockLaw_stationary many r0.le r1 d
      have pos : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
      simpa only [Fintype.card_fin,ENNReal.ofReal_inv_of_pos pos,ENNReal.ofReal_natCast] using stat }
  exact ⟨A,rfl,rfl,blockLaw_carried many r0.le r1 d kc.isClosed kn mapsK,ks,mapsK,inv⟩

theorem Axis.ordered_letters (A : Axis) :
    ∃ first : Fin 2 → Fin A.N, 0 < A.b (first 0) ∧ A.b (first 0) < A.b (first 1) := by
  let i : Fin A.N := ⟨0,by have := A.many; omega⟩
  let j : Fin A.N := ⟨1,by have := A.many; omega⟩
  have neq : i ≠ j := by intro e; have := congrArg Fin.val e; simp [i,j] at this
  have memlo : A.lo ∈ Icc A.lo A.hi := ⟨le_rfl,A.wide.le⟩
  have pos (k) : 0 < A.b k := by
    have h := (A.maps k memlo).1
    nlinarith [mul_pos (sub_pos.mpr A.small) A.away]
  have ne : A.b i ≠ A.b j := by
    intro e
    have same : A.ρ*A.lo+A.b i=A.ρ*A.lo+A.b j := by rw [e]
    exact disjoint_left.mp (A.disj i j neq) ⟨A.lo,memlo,rfl⟩ ⟨A.lo,memlo,same.symm⟩
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact ⟨fun k => if k=0 then i else j,by simpa using pos i,by simpa using lt⟩
  · exact ⟨fun k => if k=0 then j else i,by simpa using pos j,by simpa using gt⟩

#print axioms blockLaw_carried
#print axioms axis_for_attractor
#print axioms Axis.ordered_letters

end
end BanajiYu.Continue45
