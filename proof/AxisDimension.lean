import SampleAxis

/-! Disjoint first-level intervals force the similarity dimension of a
single positive homogeneous factor to be at most one. -/

open Set MeasureTheory Real

namespace BanajiYu.Continue45
noncomputable section

theorem Axis.similarity_dimension_le_one (A : Axis) : log A.N/log (1/A.ρ) ≤ 1 := by
  let K := Icc A.lo A.hi
  let S (i : Fin A.N) := A.act i '' K
  have im (i) : S i=Icc (A.ρ*A.lo+A.b i) (A.ρ*A.hi+A.b i) := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨add_le_add (mul_le_mul_of_nonneg_left hz.1 A.pos.le) le_rfl,
        add_le_add (mul_le_mul_of_nonneg_left hz.2 A.pos.le) le_rfl⟩
    · intro hx
      refine ⟨(x-A.b i)/A.ρ,?_,?_⟩
      · refine ⟨(le_div_iff₀ A.pos).mpr ?_,(div_le_iff₀ A.pos).mpr ?_⟩ <;> linarith [hx.1,hx.2]
      · change A.ρ*((x-A.b i)/A.ρ)+A.b i=x
        field_simp [A.pos.ne']
        ring
  have dis : Pairwise (fun i j => Disjoint (S i) (S j)) := fun i j h => A.disj i j h
  have one (i) : volume.real (S i)=A.ρ*(A.hi-A.lo) := by
    rw [im,volume_real_Icc_of_le (add_le_add (mul_le_mul_of_nonneg_left A.wide.le A.pos.le) le_rfl)]
    ring
  have covered : (⋃ i,S i) ⊆ K := iUnion_subset (fun i => (A.maps i).image_subset)
  have measure := measureReal_mono (μ := volume) covered (isCompact_Icc.measure_lt_top.ne)
  rw [measureReal_iUnion_fintype dis (fun i => (im i) ▸ measurableSet_Icc)
    (fun i => by rw [im]; exact isCompact_Icc.measure_lt_top.ne)] at measure
  simp only [one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,K,volume_real_Icc_of_le A.wide.le] at measure
  have pack : (A.N:ℝ)*A.ρ ≤ 1 := by
    apply (mul_le_mul_iff_left₀ (sub_pos.mpr A.wide)).mp
    simpa only [one_mul,mul_assoc] using measure
  have count : 0 < (A.N:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt A.many)
  have recip : 1 < 1/A.ρ := (lt_div_iff₀ A.pos).mpr (by simpa using A.small)
  apply (div_le_one (log_pos recip)).mpr
  exact log_le_log count ((le_div_iff₀ A.pos).mpr pack)

#print axioms Axis.similarity_dimension_le_one
end
end BanajiYu.Continue45
