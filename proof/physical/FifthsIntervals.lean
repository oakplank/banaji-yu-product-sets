import ThreeFactorExample

/-! A subdivision certificate for products of three thin Cantor sets. -/

open Set MeasureTheory FractalGeometry Filter
open scoped ENNReal Topology

namespace BanajiYu.Continue45
open BanajiYu.Review45

abbrev V := Fin 3 → ℝ
noncomputable abbrev unitFifths := Hutchinson.attractorSet fifthsSystem

/-- The zero-based digit set translated by s. In particular, shiftFifths 1 = fifths. -/
noncomputable def shiftFifths (s : ℝ) : Set ℝ := (fun x : ℝ => s + x/4) '' unitFifths

theorem shiftFifths_one : shiftFifths 1 = fifths := by
  apply congrArg (fun f : ℝ → ℝ => f '' unitFifths)
  funext x
  ring

private theorem push_digit (d : ℝ) (hd : d = 0 ∨ d = 4) {z : ℝ} (hz : z ∈ unitFifths) :
    (d+z)/5 ∈ unitFifths := by
  rw [unitFifths,Hutchinson.attractorSet_eq_iUnion]
  rcases hd with rfl | rfl
  · refine mem_iUnion.mpr ⟨(0 : Fin 2), z, hz, ?_⟩
    rw [fifthsSystem_map]; norm_num; ring
  · refine mem_iUnion.mpr ⟨(1 : Fin 2), z, hz, ?_⟩
    rw [fifthsSystem_map]; norm_num; ring

private theorem zero_mem : (0 : ℝ) ∈ unitFifths := by
  let ω : ℕ → Fin 2 := fun _ => 0
  have hω : Hutchinson.cons 0 ω = ω := by funext n; cases n <;> rfl
  have he := Hutchinson.code_cons fifthsSystem 0 ω
  rw [hω, fifthsSystem_map] at he
  refine ⟨ω, ?_⟩
  norm_num at he
  linarith

private def corner (j : Fin 8) (i : Fin 3) : ℝ :=
  if (j.val / 2^i.val) % 2 = 0 then 0 else 4

private lemma is_digit (j : Fin 8) (i : Fin 3) : corner j i = 0 ∨ corner j i = 4 := by
  unfold corner
  split <;> simp

private def point (p : V) (u : ℝ) (j : Fin 8) (e : ℝ) : V :=
  fun i => p i + (corner j i + e)*u

private def box (p : V) (h : ℝ) : Prop := ∀ i, 0 ≤ p i ∧ p i + h ≤ 1
private def cube (p : V) : Prop := ∀ i, p i ∈ Icc (0:ℝ) 1

private theorem point_cube {p : V} {u : ℝ} (hu : 0 ≤ u) (hp : box p (5*u))
    (j : Fin 8) {e : ℝ} (he : e ∈ Icc (0:ℝ) 1) : cube (point p u j e) := by
  intro i
  obtain ⟨hp0,hp1⟩ := hp i
  obtain ⟨h0,h1⟩ := he
  rcases is_digit j i with h | h <;> simp only [point,h,zero_add,mem_Icc] <;>
    constructor <;> nlinarith [mul_nonneg h0 hu, mul_nonneg (sub_nonneg.mpr h1) hu]

private lemma chain (L H : Fin 8 → ℝ) (h : ∀ i : Fin 7, L i.succ ≤ H i.castSucc)
    {t : ℝ} (ht : t ∈ Icc (L 0) (H 7)) : ∃ j, t ∈ Icc (L j) (H j) := by
  have aux (n : ℕ) (hn : n < 8) (htn : t ≤ H ⟨n,hn⟩) : ∃ j, t ∈ Icc (L j) (H j) := by
    induction n with
    | zero => exact ⟨0,ht.1,htn⟩
    | succ n ih =>
      by_cases hprev : t ≤ H ⟨n,by omega⟩
      · exact ih (by omega) hprev
      · exact ⟨⟨n+1,hn⟩,(h ⟨n,by omega⟩).trans (le_of_not_ge hprev),htn⟩
  exact aux 7 (by decide) ht.2

/-- A global bound on secants of F in the unit cube. For the product map this is
the exact telescoping identity for three factors, with three bounded coefficients. -/
private def secants (F : V → ℝ) (l h : V) : Prop :=
  ∀ p q, cube p → cube q → ∃ w : V, (∀ i, w i ∈ Icc (l i) (h i)) ∧
    F q - F p = w 0*(q 0-p 0) + w 1*(q 1-p 1) + w 2*(q 2-p 2)

private theorem next_cube {F : V → ℝ} {l h : V} (hs : secants F l h)
    (h0 : 3*h 0 ≤ l 1+l 2) (h1 : 3*h 1 ≤ 5*l 0+l 2) (h2 : 3*h 2 ≤ 5*l 0+5*l 1)
    {p : V} {u t : ℝ} (hu : 0 < u) (hp : box p (5*u))
    (ht : t ∈ Icc (F p) (F (fun i => p i+5*u))) :
    ∃ j, t ∈ Icc (F (point p u j 0)) (F (point p u j 1)) := by
  apply chain
  · intro i
    let q := point p u i.succ 0
    let a := point p u i.castSucc 1
    obtain ⟨w,hw,he⟩ := hs a q (point_cube hu.le hp _ (by norm_num))
      (point_cube hu.le hp _ (by norm_num))
    have diff : F q - F a =
        (w 0*(corner i.succ 0-corner i.castSucc 0-1) +
         w 1*(corner i.succ 1-corner i.castSucc 1-1) +
         w 2*(corner i.succ 2-corner i.castSucc 2-1))*u := by
      rw [he]; dsimp only [a,q,point]; ring
    have bound : w 0*(corner i.succ 0-corner i.castSucc 0-1) +
        w 1*(corner i.succ 1-corner i.castSucc 1-1) +
        w 2*(corner i.succ 2-corner i.castSucc 2-1) ≤ 0 := by
      fin_cases i <;> norm_num [corner, Fin.succ, Fin.castSucc] <;>
        linarith [(hw 0).1,(hw 0).2,(hw 1).1,(hw 1).2,(hw 2).1,(hw 2).2]
    exact sub_nonpos.mp (diff ▸ mul_nonpos_of_nonpos_of_nonneg bound hu.le)
  · have hb : point p u 0 0 = p := by funext i; fin_cases i <;> norm_num [point,corner]
    have he : point p u 7 1 = (fun i => p i + 5*u) := by
      funext i; fin_cases i <;> norm_num [point,corner]
    simpa only [hb,he] using ht

/-- The corner overlap inequalities give actual points in three copies of the infinite
attractor for every target between the two extreme outputs. -/
private theorem cube_cover {F : V → ℝ} {l h : V} (hF : Continuous F) (hs : secants F l h)
    (h0 : 3*h 0 ≤ l 1+l 2) (h1 : 3*h 1 ≤ 5*l 0+l 2) (h2 : 3*h 2 ≤ 5*l 0+5*l 1) :
    Icc (F (fun _ => 0)) (F (fun _ => 1)) ⊆ F '' (univ.pi fun _ => unitFifths) := by
  intro t ht
  let size (n : ℕ) := (1/5:ℝ)^n
  have hsize (n) : 0 < size n := pow_pos (by norm_num) n
  have step (n) : size n = 5*size (n+1) := by simp [size,pow_succ]
  have reach (n : ℕ) : ∃ p : V, box p (size n) ∧
      (∀ i, MapsTo (fun z => p i+size n*z) unitFifths unitFifths) ∧
      t ∈ Icc (F p) (F (fun i => p i+size n)) := by
    induction n with
    | zero =>
      refine ⟨fun _ => 0,fun _ => by simp [size],fun _ z hz => by simpa [size] using hz, ?_⟩
      simpa [size] using ht
    | succ n ih =>
      obtain ⟨p,hp,hm,htp⟩ := ih
      obtain ⟨j,hj⟩ := next_cube hs h0 h1 h2 (hsize (n+1)) (step n ▸ hp) (step n ▸ htp)
      let q := point p (size (n+1)) j 0
      have eqi (i) : q i+size (n+1) = point p (size (n+1)) j 1 i := by
        dsimp [q,point]; ring
      refine ⟨q,fun i => ⟨(point_cube (hsize _).le (step n ▸ hp) j (by norm_num : (0:ℝ) ∈ _) i).1,
        eqi i ▸ (point_cube (hsize _).le (step n ▸ hp) j (by norm_num : (1:ℝ) ∈ _) i).2⟩,?_,?_⟩
      · intro i z hz
        have hh := hm i (push_digit _ (is_digit j i) hz)
        convert hh using 1
        dsimp [q,point]
        rw [step n]; ring
      · simpa only [eqi] using hj
  choose p hp hm ht' using reach
  have lo (n) : F (p n) ≤ t := (ht' n).1
  have hi (n) : t-F (p n) ≤ (h 0+h 1+h 2)*size n := by
    have hp' : cube (p n) := fun i => ⟨(hp n i).1, by linarith [(hp n i).2,hsize n]⟩
    have he' : cube (fun i => p n i + size n) := fun i => ⟨by linarith [(hp n i).1,hsize n],
      (hp n i).2⟩
    obtain ⟨w,hw,he⟩ := hs _ _ hp' he'
    have hb := mul_le_mul_of_nonneg_right
      (add_le_add (add_le_add (hw 0).2 (hw 1).2) (hw 2).2) (hsize n).le
    linarith only [(ht' n).2,he,hb]
  have hlim : Tendsto (fun n => F (p n)) atTop (𝓝 t) := by
    have hm0 : Tendsto (fun n => (h 0+h 1+h 2)*size n) atTop (𝓝 0) := by
      simpa [size] using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0:ℝ) ≤ 1/5) (by norm_num : (1/5:ℝ) < 1)).const_mul (h 0+h 1+h 2)
    have hlower : Tendsto (fun n => t-(h 0+h 1+h 2)*size n) atTop (𝓝 t) := by
      simpa using (tendsto_const_nhds (x := t)).sub hm0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlower tendsto_const_nhds
      (fun n => by linarith [hi n]) lo
  apply ((isCompact_univ_pi fun _ : Fin 3 => Hutchinson.isCompact_attractorSet fifthsSystem).image
    hF).isClosed.mem_of_tendsto hlim
  exact .of_forall fun n => ⟨p n, fun i _ => by simpa using hm n i zero_mem, rfl⟩

/-- A sufficient condition on six physical endpoints. The boxes have normalized
Cantor coordinates. The three displayed inequalities check all seven overlaps. -/
theorem product_box_interval (a b c dx dy dz : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hx : 0 ≤ dx) (hy : 0 ≤ dy) (hz : 0 ≤ dz)
    (h0 : 3*(dx*(b+dy)*(c+dz)) ≤ dy*a*c + dz*a*b)
    (h1 : 3*(dy*(a+dx)*(c+dz)) ≤ 5*(dx*b*c) + dz*a*b)
    (h2 : 3*(dz*(a+dx)*(b+dy)) ≤ 5*(dx*b*c) + 5*(dy*a*c)) :
    Icc (a*b*c) ((a+dx)*(b+dy)*(c+dz)) ⊆
      (fun v : V => (a+dx*v 0)*(b+dy*v 1)*(c+dz*v 2)) '' (univ.pi fun _ => unitFifths) := by
  let F (v : V) := (a+dx*v 0)*(b+dy*v 1)*(c+dz*v 2)
  let l : V := ![dx*b*c, dy*a*c, dz*a*b]
  let h : V := ![dx*(b+dy)*(c+dz), dy*(a+dx)*(c+dz), dz*(a+dx)*(b+dy)]
  have fit : secants F l h := by
    intro p q hp hq
    let x (v : V) := a+dx*v 0
    let y (v : V) := b+dy*v 1
    let z (v : V) := c+dz*v 2
    have bound {k d t : ℝ} (hd : 0 ≤ d) (ht : t ∈ Icc (0:ℝ) 1) :
        k+d*t ∈ Icc k (k+d) := by
      constructor <;> nlinarith [mul_nonneg hd ht.1,mul_nonneg hd (sub_nonneg.mpr ht.2)]
    have xp : x p ∈ Icc a (a+dx) := bound hx (hp 0)
    have yp : y p ∈ Icc b (b+dy) := bound hy (hp 1)
    have yq : y q ∈ Icc b (b+dy) := bound hy (hq 1)
    have zq : z q ∈ Icc c (c+dz) := bound hz (hq 2)
    have pair {d u v U V' b₀ c₀ : ℝ} (hd : 0 ≤ d) (hu : u ∈ Icc b₀ U)
        (hv : v ∈ Icc c₀ V') (hb₀ : 0 ≤ b₀) (hc₀ : 0 ≤ c₀) :
        d*u*v ∈ Icc (d*b₀*c₀) (d*U*V') := by
      constructor
      · exact mul_le_mul (mul_le_mul_of_nonneg_left hu.1 hd) hv.1 hc₀
          (mul_nonneg hd (hb₀.trans hu.1))
      · exact mul_le_mul (mul_le_mul_of_nonneg_left hu.2 hd) hv.2 (hc₀.trans hv.1)
          (mul_nonneg hd (hb₀.trans (hu.1.trans hu.2)))
    refine ⟨![dx*y q*z q,dy*x p*z q,dz*x p*y p],?_,?_⟩
    · intro i
      fin_cases i
      · exact pair hx yq zq hb hc
      · exact pair hy xp zq ha hc
      · exact pair hz xp yp ha hb
    · change F q-F p = dx*y q*z q*_ + dy*x p*z q*_ + dz*x p*y p*_
      dsimp [F,x,y,z]
      ring
  simpa [F] using cube_cover (F := F) (by dsimp [F]; fun_prop) fit h0 h1 h2

/-- For every shift in this interval, three copies of the same two-digit set
contain the full interval between the displayed endpoint products. -/
theorem shifted_fifths_product_interval (s : ℝ) (hlo : 1/8 ≤ s) (hhi : s ≤ 1/7) :
    Icc ((s+1/5)*s*(s+1/5)) ((s+1/5+1/500)*(s+1/500)*(s+1/5+1/100)) ⊆
      arithmeticProduct (fun _ : Fin 3 => shiftFifths s) := by
  have hs : 0 ≤ s := by linarith
  have sqlo := sq_nonneg (s-1/8)
  have sqhi := mul_nonneg hs (sub_nonneg.mpr hhi)
  have h := product_box_interval (s+1/5) s (s+1/5) (1/500) (1/500) (1/100)
    (by linarith) hs (by linarith) (by norm_num) (by norm_num) (by norm_num)
    (by nlinarith) (by nlinarith) (by nlinarith)
  intro t ht
  obtain ⟨v,hv,he⟩ := h ht
  let x : V := ![s+1/5+1/500*v 0, s+1/500*v 1, s+1/5+1/100*v 2]
  refine ⟨x,?_,?_⟩
  · intro i _
    fin_cases i
    · exact ⟨_,push_digit 4 (Or.inr rfl) (push_digit 0 (Or.inl rfl)
        (push_digit 0 (Or.inl rfl) (hv 0 trivial))), by change s+_/4 = s+1/5+1/500*v 0; ring⟩
    · exact ⟨_,push_digit 0 (Or.inl rfl) (push_digit 0 (Or.inl rfl)
        (push_digit 0 (Or.inl rfl) (hv 1 trivial))), by change s+_/4 = s+1/500*v 1; ring⟩
    · exact ⟨_,push_digit 4 (Or.inr rfl) (push_digit 0 (Or.inl rfl) (hv 2 trivial)),
        by change s+_/4 = s+1/5+1/100*v 2; ring⟩
  · change (∏ i, x i) = t
    rw [Fin.prod_univ_three]
    exact he

theorem shifted_fifths_triple_product_positive {s : ℝ} (hlo : 1/8 ≤ s) (hhi : s ≤ 1/7) :
    0 < volume (arithmeticProduct (fun _ : Fin 3 => shiftFifths s)) := by
  apply lt_of_lt_of_le _ (measure_mono (shifted_fifths_product_interval s hlo hhi))
  rw [Real.volume_Icc, ENNReal.ofReal_pos]
  nlinarith [sq_nonneg s]

theorem shifted_fifths_triple_sum_null (s : ℝ) :
    volume {t : ℝ | ∃ x ∈ shiftFifths s, ∃ y ∈ shiftFifths s, ∃ z ∈ shiftFifths s,
      t = x+y+z} = 0 := by
  let S := {t : ℝ | ∃ x ∈ fifths, ∃ y ∈ fifths, ∃ z ∈ fifths, t = x+y+z}
  have shifted {x : ℝ} (hx : x ∈ shiftFifths s) : x+(1-s) ∈ fifths := by
    obtain ⟨u,hu,rfl⟩ := hx
    exact ⟨u,hu,by change 1/4*u+1 = s+u/4+(1-s); ring⟩
  have sub : {t : ℝ | ∃ x ∈ shiftFifths s, ∃ y ∈ shiftFifths s, ∃ z ∈ shiftFifths s,
      t = x+y+z} ⊆ (fun t : ℝ => t+3*(1-s)) ⁻¹' S := by
    rintro _ ⟨x,hx,y,hy,z,hz,rfl⟩
    exact ⟨_,shifted hx,_,shifted hy,_,shifted hz,by ring⟩
  apply measure_mono_null sub
  rw [measure_preimage_add_right]
  exact fifths_triple_sum_null

/-- The hard example has a genuine open gap already at its first subdivision. -/
theorem fifths_triple_product_gap :
    Disjoint (Ioo ((21/20:ℝ)^3) (6/5)) (arithmeticProduct (fun _ : Fin 3 => fifths)) := by
  apply Set.disjoint_left.mpr
  rintro _ ht ⟨v,hv,rfl⟩
  change (21/20:ℝ)^3 < ∏ i, v i ∧ ∏ i, v i < 6/5 at ht
  simp only [Fin.prod_univ_three] at ht
  have small (i : Fin 3) : v i ≤ 21/20 ∨ 6/5 ≤ v i := by
    obtain ⟨y,hy,e,he,hx⟩ := fifths_decompose (hv i trivial)
    obtain h := fifths_subset_Icc hy
    rcases (by omega : e=0 ∨ e=1) with rfl | rfl
    · left; norm_num at hx; linarith [h.2]
    · right; norm_num at hx; linarith [h.1]
  have one (i : Fin 3) : 1 ≤ v i := (fifths_subset_Icc (hv i trivial)).1
  have low (i : Fin 3) : v i ≤ 21/20 := by
    rcases small i with h | h
    · exact h
    exfalso
    have below (j : Fin 3) : v j ≤ v 0*v 1*v 2 := by
      have a := one 0
      have b := one 1
      have c := one 2
      have ab := one_le_mul_of_one_le_of_one_le a b
      have hab := le_mul_of_one_le_right (zero_le_one.trans ab) c
      fin_cases j
      · exact (le_mul_of_one_le_right (zero_le_one.trans a) b).trans hab
      · exact (le_mul_of_one_le_left (zero_le_one.trans b) a).trans hab
      · exact le_mul_of_one_le_left (zero_le_one.trans c) ab
    linarith [below i,ht.2]
  have upper : v 0*v 1*v 2 ≤ (21/20:ℝ)*(21/20)*(21/20) := by
    have h₀ := one 0
    have h₁ := one 1
    have h₂ := one 2
    gcongr <;> apply low
  linarith [ht.1]

#print axioms product_box_interval
#print axioms shifted_fifths_product_interval
#print axioms shifted_fifths_triple_product_positive
#print axioms shifted_fifths_triple_sum_null
#print axioms fifths_triple_product_gap

/-- The first corner breaks away in every equally deep cylinder of the hard
triple. Here u is the width of one child, at most 1/20. -/
theorem fifths_equal_depth_corner_gap {a b c u : ℝ}
    (ha : a ∈ Icc (1:ℝ) (5/4)) (hb : b ∈ Icc (1:ℝ) (5/4)) (hc : c ∈ Icc (1:ℝ) (5/4))
    (hu : 0 < u) (ht : u ≤ 1/20) :
    (a+u)*(b+u)*(c+u) < min ((a+4*u)*b*c) (min (a*(b+4*u)*c) (a*b*(c+4*u))) := by
  have low {z : ℝ} (hz : 1 ≤ z) : z+u ≤ z*(1+u) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hz) hu.le]
  have high {z : ℝ} (hz : z ≤ 5/4) : z*(1+(16/5)*u) ≤ z+4*u := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hz) hu.le]
  have p : (1+u)^3 < 1+(16/5)*u := by
    nlinarith [mul_nonneg hu.le (sub_nonneg.mpr ht),mul_nonneg (sq_nonneg u) (sub_nonneg.mpr ht)]
  have ap : 0 < a := zero_lt_one.trans_le ha.1
  have bp : 0 < b := zero_lt_one.trans_le hb.1
  have cp : 0 < c := zero_lt_one.trans_le hc.1
  have first : (a+u)*(b+u)*(c+u) < a*b*c*(1+(16/5)*u) := by
    calc (a+u)*(b+u)*(c+u) ≤ (a*(1+u))*(b*(1+u))*(c*(1+u)) := by
            gcongr <;> first | exact low ha.1 | exact low hb.1 | exact low hc.1
         _ = a*b*c*(1+u)^3 := by ring
         _ < _ := mul_lt_mul_of_pos_left p (by positivity)
  apply lt_min
  · apply first.trans_le
    calc a*b*c*(1+(16/5)*u) = (a*(1+(16/5)*u))*b*c := by ring
         _ ≤ _ := by gcongr; exact high ha.2
  · apply lt_min
    · apply first.trans_le
      calc a*b*c*(1+(16/5)*u) = a*(b*(1+(16/5)*u))*c := by ring
           _ ≤ _ := by gcongr; exact high hb.2
    · apply first.trans_le
      rw [mul_assoc (a*b) c]
      exact mul_le_mul_of_nonneg_left (high hc.2) (mul_nonneg ap.le bp.le)

#print axioms fifths_equal_depth_corner_gap

end BanajiYu.Continue45
