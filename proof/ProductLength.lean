import CroppedProduct
import ScaleSchedule

/-! One aligned physical cylinder gives positive length for the full
arithmetic product of any finite supercritical homogeneous family. -/

open MeasureTheory Set Filter Real
open scoped ENNReal Topology

namespace BanajiYu.Continue45
noncomputable section

theorem homogeneous_product_length {k : ℕ} (A : Fin (k+2) → Axis) (K : Fin (k+2) → Set ℝ)
    (compact : ∀ i,IsCompact (K i)) (nonempty : ∀ i,(K i).Nonempty)
    (mass : ∀ i,(A i).μ (K i)=1) (inside : ∀ i,K i ⊆ Icc (A i).lo (A i).hi)
    (maps : ∀ i j,MapsTo ((A i).act j) (K i) (K i)) (inv : ∀ i,K i=⋃ j,(A i).act j '' K i)
    (supercrit : 1 < ∑ i,log (A i).N/log (1/(A i).ρ)) :
    0 < volume (arithmeticProduct K) := by
  obtain ⟨m,half,good⟩ := good_sample_block A K (fun i => (compact i).isClosed) mass inside inv supercrit
  choose first fp fo using fun i => (A i).ordered_letters
  let σ (i : Fin (k+2)) := twoLaw ((A i).ρ^(m+2)) (fun t => (A i).b (first i t))
  let η (i : Fin (k+2)) := suffixLaw (A i) m
  let μ (i : Fin (k+2)) := sampleLaw (A i) (first i) m
  let L := blockLengths A (m+2)
  let i : Fin (k+2) := 0
  let j : Fin (k+2) := 1
  have ij : i ≠ j := Fin.zero_ne_one
  have selected (l) := actual_sparse_sample (A l) (first l) (fp l) (fo l) m (half l)
    (compact l).isClosed (nonempty l) (maps l)
  have mass' (l) : μ l (K l)=1 := (selected l).2.1
  have carried (l) : ∀ᵐ x ∂μ l,x ∈ Icc (A l).lo (A l).hi := by
    have h : ∀ᵐ x ∂μ l,x ∈ K l := (mem_ae_iff_prob_eq_one (compact l).isClosed.measurableSet).mpr (mass' l)
    filter_upwards [h] with x hx
    exact inside l hx
  obtain ⟨s,s0,C,C0,growth⟩ := (selected i).2.2
  obtain ⟨M,M1,bounds⟩ := uniform_hulls A L
  have M0 := zero_lt_one.trans_le M1
  have tail (l) : ∀ᵐ x ∂(σ l ∗ η l),|x| ≤ M := (carried l).mono (fun x hx => by
    rw [abs_of_pos ((A l).away.trans_le hx.1)]
    exact hx.2.trans (bounds l).1)
  obtain ⟨ε,he,γ,γ0,H,H0,J,J0,gain⟩ := physical_affine_gain A σ η i j ij (selected i).1 (selected j).1 s0 M0
    (fun l => ⟨(bounds l).1,(bounds l).2.1⟩) tail
  obtain ⟨n₀,crop,len,B,B0,thick⟩ := good ε he
  have floor0 : 0 < frameFloor A M := div_pos (Finset.prod_pos (fun l _ => (A l).away)) M0
  obtain ⟨F,F0,ratio⟩ := stop_ratio_power A first m n₀ crop len i j ij s0.le C0.le M0 floor0 H0 J0
    bounds (carried i) growth
  obtain ⟨W,W0,estimate⟩ := gain B B0.le F F0
  obtain ⟨kc,full⟩ := cropped_product_carried A first m crop K compact maps mass'
  let E := (∏ l,(A l).hi)*(2:ℝ)^(k+2)*(M^3)^2
  have E0 : 0 ≤ E := by
    have hi : 0 < ∏ l,(A l).hi := Finset.prod_pos (fun l _ => (A l).away.trans (A l).wide)
    dsimp only [E]
    positivity
  apply length_of_frame_errors kc (croppedLaw A first m crop) full E0 W0 γ0
  filter_upwards [eventual_schedule n₀ (H := H) M0.le floor0] with t schedule
  intro a _ S hs X h u
  let n := 8*t+a
  let I := (l : Fin (k+2)) → stopWords A m n₀ n l
  let p (w : I) := (∏ l,stopWeight A m n₀ n l (w l)).toReal
  let q := absoluteAspect L n
  let y (w : I) l := stopPosition A first crop m n₀ n l (w l) (A l).lo
  have X1 : 1 ≤ X := one_le_pow₀ (by norm_num)
  have X0 := zero_lt_one.trans_le X1
  have up : 0 < u := one_div_pos.mpr (rpow_pos_of_pos X0 _)
  have Astop := schedule a
  have pdata := stop_weight_data A first m n₀ n
  have asp (l) : 1 ≤ q l ∧ q l ≤ M := by
    have hq := absolute_aspect_bounds L (blockLengths_pos A (by omega)) n l
    exact ⟨hq.1,hq.2.trans (bounds l).2.2⟩
  have cropY (w : I) (l) : y w l ∈ (A l).word (crop l) '' Icc (A l).lo (A l).hi := by
    exact ⟨_,stoppedInput_maps (A l) (first l) m (A l).maps (w l) ⟨le_rfl,(A l).wide.le⟩,rfl⟩
  have hull (w : I) (l) : y w l ∈ Icc (A l).lo (A l).hi := ((A l).word_maps _).image_subset (cropY w l)
  have frost := ratio n Astop.1 X X1 (frame_schedule t a).2.1
  have weight (w : I) : ENNReal.ofReal (p w)=∏ l,stopWeight A m n₀ n l (w l) := pdata.2.2.2 w
  have band := estimate X X1 Astop.2.2 p pdata.2.2.1 pdata.2.1 y q asp hull
    (fun w => thick (y w) (cropY w) n) (fun z => by simpa only [weight] using frost z)
  exact stopped_product_step A first m n₀ n Astop.1 crop len M0.le up bounds carried Astop.2.1 band S hs

#print axioms homogeneous_product_length
end
end BanajiYu.Continue45
