import OMAStatements.S_mo_168079
import Mathlib
-- Credit: @pankajarm

namespace X271B
open OMA.S_mo_168079 Polynomial MeasureTheory

theorem deg_D : D.natDegree ≤ 2 := by unfold D; compute_degree!

theorem deg_U (R : ℝ) : (U R).natDegree ≤ 2 := by unfold U; compute_degree!

theorem deg_Y (R : ℝ) : (Y R).natDegree ≤ 2 := by unfold Y; compute_degree!

theorem deg_add {p q : Poly} {k : ℕ} (hp : p.natDegree ≤ k) (hq : q.natDegree ≤ k) :
    (p + q).natDegree ≤ k := natDegree_add_le_of_degree_le hp hq

theorem deg_sub {p q : Poly} {k : ℕ} (hp : p.natDegree ≤ k) (hq : q.natDegree ≤ k) :
    (p - q).natDegree ≤ k := (natDegree_sub_le p q).trans (max_le hp hq)

theorem deg_Cmul {p : Poly} {k : ℕ} (a : ℝ) (hp : p.natDegree ≤ k) : (C a * p).natDegree ≤ k :=
  (natDegree_C_mul_le a p).trans hp

theorem deg_mul {p q : Poly} {k l : ℕ} (hp : p.natDegree ≤ k) (hq : q.natDegree ≤ l) :
    (p * q).natDegree ≤ k + l := (natDegree_mul_le).trans (add_le_add hp hq)

def Good (p : Piece) : Prop := (∀ a ∈ ends p, a.natDegree ≤ 2) ∧ p.offset.natDegree ≤ 2

theorem good_component (R : ℝ) (A B : Cell) (i j : Bool) : Good (component R A B i j) := by
  refine ⟨?_, ?_⟩
  · intro a ha
    simp only [ends, component, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact deg_Cmul _ deg_D
    · exact deg_Cmul _ deg_D
    · exact deg_add (deg_Cmul _ deg_D) (deg_U R)
    · exact deg_add (deg_Cmul _ deg_D) (deg_U R)
  · simp only [component]
    exact deg_sub (deg_add (deg_Cmul _ deg_D) (deg_Cmul _ (deg_U R))) (deg_Y R)

theorem good_parts (P Q : Polygon) (R : ℝ) (k : Index P Q) : Good (parts P Q R k) :=
  good_component _ _ _ _ _

theorem deg_height {p : Piece} (hp : Good p) {x : Poly} (hx : x.natDegree ≤ 2) :
    (height p x).natDegree ≤ 2 := deg_add (deg_Cmul _ hx) hp.2

theorem upper_mem {s : Finset Poly} {a b : Poly} (t : ℝ) (ha : a ∈ s) (hb : b ∈ s) : upper a b t ∈ s := by
  unfold upper; split_ifs <;> assumption

theorem lower_mem {s : Finset Poly} {a b : Poly} (t : ℝ) (ha : a ∈ s) (hb : b ∈ s) : lower a b t ∈ s := by
  unfold lower; split_ifs <;> assumption

theorem deg_positive {p : Poly} (t : ℝ) (hp : p.natDegree ≤ 2) : (positive p t).natDegree ≤ 2 := by
  unfold positive; split_ifs
  · exact hp
  · simp

theorem l_mem (p : Piece) : p.l ∈ ends p := by simp [ends]
theorem r_mem (p : Piece) : p.r ∈ ends p := by simp [ends]
theorem l'_mem (p : Piece) : p.l' ∈ ends p := by simp [ends]
theorem r'_mem (p : Piece) : p.r' ∈ ends p := by simp [ends]

theorem deg_active {p : Piece} (hp : Good p) (t : ℝ) : (active p t).natDegree ≤ 4 := by
  have ha : upper p.l p.l' t ∈ ends p := upper_mem t (l_mem p) (l'_mem p)
  have hb : upper (upper p.l p.l' t) (lower p.r p.r' t) t ∈ ends p :=
    upper_mem t ha (lower_mem t (r_mem p) (r'_mem p))
  have da := hp.1 _ ha
  have db := hp.1 _ hb
  unfold active
  dsimp only
  apply deg_Cmul
  split_ifs
  · exact deg_mul (k := 2) (l := 2) (deg_sub db da) (deg_positive t (deg_height hp da))
  · apply deg_Cmul
    have hv := deg_positive t (deg_height hp db)
    have hu := deg_positive t (deg_height hp da)
    apply deg_sub
    · exact (natDegree_pow_le).trans (by nlinarith)
    · exact (natDegree_pow_le).trans (by nlinarith)

theorem deg_profile {ι : Type} [Fintype ι] (f : ι → Piece) (hf : ∀ i, Good (f i)) (t : ℝ) :
    (profile f t).natDegree ≤ 4 := by
  unfold profile
  exact natDegree_sum_le_of_forall_le _ _ (fun i _ => deg_active (hf i) t)

theorem deg_station (p : Poly) (hp : p.natDegree ≤ 4) : (station p).natDegree ≤ 4 := by
  rw [natDegree_le_iff_coeff_eq_zero] at hp ⊢
  intro N hN
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 5 := ⟨N - 5, by omega⟩
  unfold station D
  have e1 : (derivative p * (1 + X ^ 2)).coeff (M + 5) =
      (derivative p).coeff (M + 5) + (derivative p).coeff (M + 3) := by
    rw [mul_add, mul_one, coeff_add, show M + 5 = (M + 3) + 2 by omega, coeff_mul_X_pow]
  have e2 : (C 4 * X * p).coeff (M + 5) = 4 * p.coeff (M + 4) := by
    rw [mul_assoc, coeff_C_mul, show M + 5 = (M + 4) + 1 by omega, coeff_X_mul]
  rw [coeff_sub, e1, e2, coeff_derivative, coeff_derivative, hp (M + 5 + 1) (by omega)]
  rcases Nat.eq_zero_or_pos M with h | h
  · subst h; push_cast; ring
  · rw [show M + 3 + 1 = M + 4 by omega, hp (M + 4) (by omega)]; ring

theorem part2 (P Q : Polygon) (R t : ℝ) : (station (profile (parts P Q R) t)).natDegree ≤ 4 :=
  deg_station _ (deg_profile _ (good_parts P Q R) t)

theorem card_rootsOf (p : Poly) : (rootsOf p).card ≤ p.natDegree :=
  (Multiset.toFinset_card_le _).trans (card_roots' p)

theorem card_ends (p : Piece) : (ends p).card ≤ 4 := Finset.card_le_four

theorem card_tests (p : Piece) : (tests p).card ≤ 20 := by
  unfold tests
  refine (Finset.card_union_le _ _).trans ?_
  have h1 : ((ends p).biUnion fun a => (ends p).image fun b => a - b).card ≤ 16 := by
    refine (Finset.card_biUnion_le_card_mul _ _ 4 ?_).trans ?_
    · intro a _; exact (Finset.card_image_le).trans (card_ends p)
    · have := card_ends p; nlinarith
  have h2 : ((ends p).image (height p)).card ≤ 4 := (Finset.card_image_le).trans (card_ends p)
  omega

theorem deg_tests {p : Piece} (hp : Good p) : ∀ q ∈ tests p, q.natDegree ≤ 2 := by
  intro q hq
  simp only [tests, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image] at hq
  rcases hq with ⟨a, ha, b, hb, rfl⟩ | ⟨a, ha, rfl⟩
  · exact deg_sub (hp.1 a ha) (hp.1 b hb)
  · exact deg_height hp (hp.1 a ha)

theorem card_piece_roots {p : Piece} (hp : Good p) : ((tests p).biUnion rootsOf).card ≤ 40 := by
  refine (Finset.card_biUnion_le_card_mul _ _ 2 ?_).trans ?_
  · intro q hq; exact (card_rootsOf q).trans (deg_tests hp q hq)
  · have := card_tests p; omega

theorem card_breaks {ι : Type} [Fintype ι] (f : ι → Piece) (hf : ∀ i, Good (f i)) :
    (breaks f).card ≤ 2 + 40 * Fintype.card ι := by
  unfold breaks
  refine (Finset.card_insert_le _ _).trans ?_
  have : (insert (1 : ℝ) ((Finset.univ.biUnion fun i =>
      (tests (f i)).biUnion rootsOf).filter fun t => t ∈ Set.Icc (-1 : ℝ) 1)).card ≤
      1 + 40 * Fintype.card ι := by
    refine (Finset.card_insert_le _ _).trans ?_
    have h := (Finset.card_filter_le (Finset.univ.biUnion fun i =>
      (tests (f i)).biUnion rootsOf) fun t => t ∈ Set.Icc (-1 : ℝ) 1)
    have h2 := Finset.card_biUnion_le_card_mul (Finset.univ : Finset ι)
      (fun i => (tests (f i)).biUnion rootsOf) 40 (fun i _ => card_piece_roots (hf i))
    rw [Finset.card_univ] at h2
    omega
  omega

theorem card_candidates {ι : Type} [Fintype ι] (f : ι → Piece) (hf : ∀ i, Good (f i)) :
    (candidates f).card ≤ 5 * (breaks f).card := by
  unfold candidates
  dsimp only
  refine (Finset.card_union_le _ _).trans ?_
  have := Finset.card_biUnion_le_card_mul (breaks f) (fun a =>
    (rootsOf (station (profile f ((a + rightEnd (breaks f) a) / 2)))).filter fun t =>
      a < t ∧ t < rightEnd (breaks f) a) 4 ?_
  · omega
  · intro a _
    refine (Finset.card_filter_le _ _).trans ((card_rootsOf _).trans ?_)
    exact deg_station _ (deg_profile f hf _)

theorem card_index (P Q : Polygon) : Fintype.card (Index P Q) = 4 * P.n * Q.n := by
  simp only [Index, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring

theorem part3 (P Q : Polygon) (r : ℝ) : (directions P Q r).card ≤ 20 + 1600 * P.n * Q.n := by
  unfold directions
  refine (Finset.card_union_le _ _).trans ?_
  have h1 := (Finset.card_image_le (s := candidates (parts P Q r)) (f := shift r)).trans
    ((card_candidates _ (good_parts P Q r)).trans
      (Nat.mul_le_mul_left 5 (card_breaks _ (good_parts P Q r))))
  have h2 := (Finset.card_image_le (s := candidates (parts P Q (-r))) (f := shift (-r))).trans
    ((card_candidates _ (good_parts P Q (-r))).trans
      (Nat.mul_le_mul_left 5 (card_breaks _ (good_parts P Q (-r)))))
  rw [card_index] at h1 h2
  nlinarith


noncomputable def phi (u : ℝ) : ℝ := (max u 0) ^ 2 / 2

theorem phi_int (u : ℝ) : ∫ v in (0 : ℝ)..u, max v 0 = phi u := by
  unfold phi
  rcases le_total 0 u with h | h
  · rw [intervalIntegral.integral_congr (g := fun v => v)]
    · rw [integral_id, max_eq_left h]; ring
    · intro v hv
      rw [Set.uIcc_of_le h] at hv
      exact max_eq_left hv.1
  · rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · rw [intervalIntegral.integral_zero, max_eq_right h]; ring
    · intro v hv
      rw [Set.uIcc_of_ge h] at hv
      exact max_eq_right hv.2

theorem cont_maxz : Continuous (fun v : ℝ => max v 0) := continuous_id.max continuous_const

theorem phi_deriv (u : ℝ) : HasDerivAt phi (max u 0) u := by
  have h := (cont_maxz.integral_hasStrictDerivAt 0 u).hasDerivAt
  have e : (fun u => ∫ v in (0 : ℝ)..u, max v 0) = phi := funext phi_int
  rw [e] at h; exact h

noncomputable def pint (s c α β : ℝ) : ℝ :=
  if s = 0 then (β - α) * max c 0 else ((max (s * β + c) 0) ^ 2 - (max (s * α + c) 0) ^ 2) / (2 * s)

theorem int_le (s c α β : ℝ) (h : α ≤ β) :
    ∫ x in Set.Ioc α β, max (s * x + c) 0 = pint s c α β := by
  rw [← intervalIntegral.integral_of_le h]
  unfold pint
  split_ifs with hs
  · subst hs
    simp only [zero_mul, zero_add, intervalIntegral.integral_const, smul_eq_mul]
  · have hd : ∀ x ∈ Set.uIcc α β, HasDerivAt (fun x => phi (s * x + c) / s) (max (s * x + c) 0) x := by
      intro x _
      have h1 : HasDerivAt (fun x => s * x + c) s x := by
        simpa using ((hasDerivAt_id x).const_mul s).add_const c
      have h2 := ((phi_deriv (s * x + c)).comp x h1).div_const s
      rw [mul_div_cancel_right₀ _ hs] at h2
      exact h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((cont_maxz.comp ((continuous_const.mul continuous_id).add continuous_const)).intervalIntegrable _ _)]
    unfold phi
    field_simp

theorem int_any (s c α β : ℝ) :
    ∫ x in Set.Ioc α β, max (s * x + c) 0 = pint s c α (max α β) := by
  rcases le_total α β with h | h
  · rw [max_eq_right h, int_le s c α β h]
  · rw [max_eq_left h, Set.Ioc_eq_empty (not_lt.mpr h), Measure.restrict_empty, integral_zero_measure]
    unfold pint; split_ifs <;> simp

theorem overlap_len (l1 h1 l2 h2 : ℝ) (e1 : l1 ≤ h1) (e2 : l2 ≤ h2) :
    max (min h1 h2) (max l1 l2) - max l1 l2 =
      max (h1 - l2) 0 + max (l1 - h2) 0 - max (h1 - h2) 0 - max (l1 - l2) 0 := by
  simp only [max_def, min_def]
  split_ifs <;> linarith


def cc (a b : Line) (z1 z2 : ℝ) : ℝ := a.b - b.b + b.m * z1 - z2

def al (A B : Cell) (z : Point) : ℝ := max A.l (B.l + z.1)
def be (A B : Cell) (z : Point) : ℝ := min A.r (B.r + z.1)

noncomputable def term (A B : Cell) (z : Point) (a b : Line) : ℝ :=
  pint (a.m - b.m) (cc a b z.1 z.2) (al A B z) (max (al A B z) (be A B z))

noncomputable def pairInt (A B : Cell) (z : Point) : ℝ :=
  term A B z A.hi B.lo + term A B z A.lo B.hi - term A B z A.hi B.hi - term A B z A.lo B.lo

theorem line_diff (a b : Line) (z1 z2 x : ℝ) :
    a.y x - (b.y (x - z1) + z2) = (a.m - b.m) * x + cc a b z1 z2 := by
  unfold Line.y cc; ring

theorem cont_line (a : Line) : Continuous a.y := by
  unfold Line.y; fun_prop

theorem pair_set (A B : Cell) (z : Point) :
    tile A ∩ {p | p - z ∈ tile B} =
      regionBetween (fun x => max (A.lo.y x) (B.lo.y (x - z.1) + z.2))
        (fun x => max (min (A.hi.y x) (B.hi.y (x - z.1) + z.2)) (max (A.lo.y x) (B.lo.y (x - z.1) + z.2)))
        (Set.Ioc (al A B z) (be A B z)) := by
  ext ⟨x, y⟩
  simp only [tile, regionBetween, al, be, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioc,
    Set.mem_Ioo, Prod.fst_sub, Prod.snd_sub, max_lt_iff, le_min_iff, lt_min_iff, lt_max_iff]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, ⟨h5, h6⟩, h7, h8⟩
    refine ⟨⟨⟨h1, by linarith⟩, h2, by linarith⟩, ⟨h3, by linarith⟩, Or.inl ⟨h4, by linarith⟩⟩
  · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, ⟨h5, h6⟩, h7⟩
    rcases h7 with ⟨h7, h8⟩ | h7 | h7
    · exact ⟨⟨⟨h1, h3⟩, h5, h7⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · exact absurd h7 (not_lt.mpr h5.le)
    · exact absurd h7 (not_lt.mpr h6.le)

theorem int_term (A B : Cell) (z : Point) (a b : Line) :
    ∫ x in Set.Ioc (al A B z) (be A B z), max (a.y x - (b.y (x - z.1) + z.2)) 0 = term A B z a b := by
  simp_rw [line_diff]
  exact int_any _ _ _ _

theorem cont_term (a b : Line) (z : Point) :
    Continuous (fun x => max (a.y x - (b.y (x - z.1) + z.2)) 0) := by
  simp_rw [line_diff]
  exact cont_maxz.comp ((continuous_const.mul continuous_id).add continuous_const)

theorem int4 {S : Set ℝ} (f1 f2 f3 f4 : ℝ → ℝ) (h1 : IntegrableOn f1 S) (h2 : IntegrableOn f2 S)
    (h3 : IntegrableOn f3 S) (h4 : IntegrableOn f4 S) :
    ∫ x in S, (f1 x + f2 x - f3 x - f4 x) =
      (∫ x in S, f1 x) + (∫ x in S, f2 x) - (∫ x in S, f3 x) - (∫ x in S, f4 x) := by
  rw [integral_sub, integral_sub, integral_add]
  · exact h1
  · exact h2
  · exact h1.add h2
  · exact h3
  · exact (h1.add h2).sub h3
  · exact h4

theorem pair_integral (A B : Cell) (z : Point) :
    ∫ x in Set.Ioc (al A B z) (be A B z),
      (max (min (A.hi.y x) (B.hi.y (x - z.1) + z.2)) (max (A.lo.y x) (B.lo.y (x - z.1) + z.2)) -
        max (A.lo.y x) (B.lo.y (x - z.1) + z.2)) = pairInt A B z := by
  rw [setIntegral_congr_fun measurableSet_Ioc (g := fun x =>
    max (A.hi.y x - (B.lo.y (x - z.1) + z.2)) 0 + max (A.lo.y x - (B.hi.y (x - z.1) + z.2)) 0 -
      max (A.hi.y x - (B.hi.y (x - z.1) + z.2)) 0 - max (A.lo.y x - (B.lo.y (x - z.1) + z.2)) 0)]
  · have i1 := (cont_term A.hi B.lo z).integrableOn_Ioc (μ := volume) (a := al A B z) (b := be A B z)
    have i2 := (cont_term A.lo B.hi z).integrableOn_Ioc (μ := volume) (a := al A B z) (b := be A B z)
    have i3 := (cont_term A.hi B.hi z).integrableOn_Ioc (μ := volume) (a := al A B z) (b := be A B z)
    have i4 := (cont_term A.lo B.lo z).integrableOn_Ioc (μ := volume) (a := al A B z) (b := be A B z)
    rw [int4 _ _ _ _ i1 i2 i3 i4, int_term, int_term, int_term, int_term]
    rfl
  · intro x hx
    simp only [al, be, Set.mem_Ioc, max_lt_iff, le_min_iff] at hx
    have e1 := A.ordered x ⟨hx.1.1, hx.2.1⟩
    have e2 := B.ordered (x - z.1) ⟨by linarith [hx.1.2], by linarith [hx.2.2]⟩
    exact overlap_len _ _ _ _ e1 (by linarith)

theorem pair_vol (A B : Cell) (z : Point) :
    volume (tile A ∩ {p | p - z ∈ tile B}) = ENNReal.ofReal (pairInt A B z) := by
  rw [pair_set, Measure.volume_eq_prod, volume_regionBetween_eq_integral]
  · rw [← pair_integral]; rfl
  · exact Continuous.integrableOn_Ioc (by unfold Line.y; fun_prop)
  · exact Continuous.integrableOn_Ioc (by unfold Line.y; fun_prop)
  · exact measurableSet_Ioc
  · intro x _; exact le_max_right _ _


theorem pairInt_nonneg (A B : Cell) (z : Point) : 0 ≤ pairInt A B z := by
  rw [← pair_integral]
  exact integral_nonneg (fun x => sub_nonneg.mpr (le_max_right _ _))

theorem meas_tile (A : Cell) : MeasurableSet (tile A) :=
  measurableSet_regionBetween (cont_line _).measurable (cont_line _).measurable measurableSet_Ioc

theorem overlap_sum (P Q : Polygon) (z : Point) :
    overlap P Q z = ∑ k : Fin P.n × Fin Q.n, pairInt (P.cell k.1) (Q.cell k.2) z := by
  unfold overlap
  have hset : region P ∩ {p | p - z ∈ region Q} =
      ⋃ k : Fin P.n × Fin Q.n, (tile (P.cell k.1) ∩ {p | p - z ∈ tile (Q.cell k.2)}) := by
    ext p
    simp only [region, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred_eq, Prod.exists]
    constructor
    · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩; exact ⟨i, j, hi, hj⟩
    · rintro ⟨i, j, hi, hj⟩; exact ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  have hdisj : Pairwise (Function.onFun Disjoint
      fun k : Fin P.n × Fin Q.n => tile (P.cell k.1) ∩ {p | p - z ∈ tile (Q.cell k.2)}) := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ hne
    simp only [Function.onFun]
    by_cases hi : i = i'
    · have hj : j ≠ j' := fun h => hne (by rw [hi, h])
      have d := Q.disjoint j j' hj
      rw [Set.disjoint_left] at d ⊢
      intro p hp hp'
      exact d hp.2 hp'.2
    · have d := P.disjoint i i' hi
      rw [Set.disjoint_left] at d ⊢
      intro p hp hp'
      exact d hp.1 hp'.1
  have hmeas : ∀ k : Fin P.n × Fin Q.n,
      MeasurableSet (tile (P.cell k.1) ∩ {p | p - z ∈ tile (Q.cell k.2)}) := fun k =>
    (meas_tile _).inter ((measurable_id.sub_const z) (meas_tile _))
  have hfin : ∀ k : Fin P.n × Fin Q.n,
      volume (tile (P.cell k.1) ∩ {p | p - z ∈ tile (Q.cell k.2)}) ≠ ⊤ := fun k => by
    rw [pair_vol]; exact ENNReal.ofReal_ne_top
  rw [hset, measureReal_iUnion_fintype hdisj hmeas hfin]
  apply Finset.sum_congr rfl
  intro k _
  rw [measureReal_def, pair_vol, ENNReal.toReal_ofReal (pairInt_nonneg _ _ _)]

theorem eval_upper (a b : Poly) (t : ℝ) : (upper a b t).eval t = max (a.eval t) (b.eval t) := by
  unfold upper; split_ifs with h
  · exact (max_eq_right h.le).symm
  · exact (max_eq_left (not_lt.mp h)).symm

theorem eval_lower (a b : Poly) (t : ℝ) : (lower a b t).eval t = min (a.eval t) (b.eval t) := by
  unfold lower; split_ifs with h
  · exact (min_eq_left h.le).symm
  · exact (min_eq_right (not_lt.mp h)).symm

theorem eval_positive (p : Poly) (t : ℝ) : (positive p t).eval t = max (p.eval t) 0 := by
  unfold positive; split_ifs with h
  · exact (max_eq_left h.le).symm
  · rw [eval_zero]; exact (max_eq_right (not_lt.mp h)).symm

theorem eval_height (p : Piece) (x : Poly) (t : ℝ) :
    (height p x).eval t = p.slope * x.eval t + p.offset.eval t := by
  unfold height; simp

theorem eval_active (p : Piece) (t : ℝ) :
    (active p t).eval t = p.sign * pint p.slope (p.offset.eval t)
      (max (p.l.eval t) (p.l'.eval t))
      (max (max (p.l.eval t) (p.l'.eval t)) (min (p.r.eval t) (p.r'.eval t))) := by
  unfold active pint
  dsimp only
  split_ifs with h
  · simp only [eval_mul, eval_C, eval_sub, eval_positive, eval_height, eval_upper, eval_lower, h]
    simp
  · simp only [eval_mul, eval_C, eval_sub, eval_pow, eval_positive, eval_height, eval_upper,
      eval_lower]
    ring

theorem max_scale {d : ℝ} (hd : 0 < d) (a b : ℝ) : max (d * a) (d * b) = d * max a b :=
  (mul_max_of_nonneg a b hd.le).symm

theorem min_scale {d : ℝ} (hd : 0 < d) (a b : ℝ) : min (d * a) (d * b) = d * min a b :=
  (mul_min_of_nonneg a b hd.le).symm

theorem pint_scale {d : ℝ} (hd : 0 < d) (s c α β : ℝ) :
    pint s (d * c) (d * α) (d * β) = d ^ 2 * pint s c α β := by
  unfold pint
  have e : ∀ w : ℝ, max (d * w) 0 = d * max w 0 := by
    intro w; rw [← max_scale hd, mul_zero]
  split_ifs with h
  · rw [e]; ring
  · rw [show s * (d * β) + d * c = d * (s * β + c) by ring,
      show s * (d * α) + d * c = d * (s * α + c) by ring, e, e]
    field_simp

theorem D_pos (t : ℝ) : 0 < D.eval t := by
  unfold D; simp; positivity

theorem active_parts (A B : Cell) (R t : ℝ) (i j : Bool) :
    (active (component R A B i j) t).eval t = (D.eval t) ^ 2 * ((if i = j then -1 else 1) *
      term A B (shift R t) (if i then A.hi else A.lo) (if j then B.hi else B.lo)) := by
  have hd := D_pos t
  rw [eval_active]
  simp only [component]
  unfold term al be cc shift
  have e1 : (C A.l * D).eval t = D.eval t * A.l := by simp only [eval_mul, eval_C]; ring
  have e2 : (C A.r * D).eval t = D.eval t * A.r := by simp only [eval_mul, eval_C]; ring
  have e3 : (C B.l * D + U R).eval t = D.eval t * (B.l + (U R).eval t / D.eval t) := by
    simp only [eval_add, eval_mul, eval_C]; field_simp
  have e4 : (C B.r * D + U R).eval t = D.eval t * (B.r + (U R).eval t / D.eval t) := by
    simp only [eval_add, eval_mul, eval_C]; field_simp
  have e5 : ∀ a b : Line, (C (a.b - b.b) * D + C b.m * U R - Y R).eval t =
      D.eval t * (a.b - b.b + b.m * ((U R).eval t / D.eval t) - (Y R).eval t / D.eval t) := by
    intro a b
    simp only [eval_add, eval_sub, eval_mul, eval_C]; field_simp
  rw [e1, e2, e3, e4, e5, max_scale hd, min_scale hd, max_scale hd, pint_scale hd]
  ring

theorem part1 (P Q : Polygon) (R t : ℝ) :
    overlap P Q (shift R t) = (profile (parts P Q R) t).eval t / (D.eval t) ^ 2 := by
  have hd := D_pos t
  rw [overlap_sum, profile, eval_finsetSum, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, parts, active_parts]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  unfold pairInt
  field_simp
  simp only [Bool.false_eq_true, Bool.true_eq_false, if_true, if_false]
  ring


theorem cont_pint (s : ℝ) {Z : Type*} [TopologicalSpace Z] {f g h : Z → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hh : Continuous h) : Continuous (fun x => pint s (f x) (g x) (h x)) := by
  by_cases hs : s = 0 <;> simp only [pint, hs, if_true, if_false] <;> fun_prop

theorem cont_pairInt (A B : Cell) : Continuous (fun z : Point => pairInt A B z) := by
  have ht : ∀ a b : Line, Continuous (fun z : Point => term A B z a b) := by
    intro a b
    unfold term al be cc
    apply cont_pint <;> fun_prop
  unfold pairInt
  exact (((ht _ _).add (ht _ _)).sub (ht _ _)).sub (ht _ _)

theorem cont_shift (R : ℝ) : Continuous (shift R) := by
  unfold shift
  exact (((U R).continuous.div D.continuous (fun t => (D_pos t).ne')).prodMk
    ((Y R).continuous.div D.continuous (fun t => (D_pos t).ne')))

theorem cont_ov (P Q : Polygon) (R : ℝ) : Continuous (fun t => overlap P Q (shift R t)) := by
  have e : (fun t => overlap P Q (shift R t)) =
      fun t => ∑ k : Fin P.n × Fin Q.n, pairInt (P.cell k.1) (Q.cell k.2) (shift R t) :=
    funext fun t => overlap_sum P Q _
  rw [e]
  exact continuous_finsetSum _ (fun k _ => (cont_pairInt _ _).comp (cont_shift R))

theorem shift_eq (R t : ℝ) : shift R t = (R * (1 - t ^ 2) / (1 + t ^ 2), 2 * R * t / (1 + t ^ 2)) := by
  simp [shift, U, Y, D]

theorem shift_norm (R t : ℝ) : (shift R t).1 ^ 2 + (shift R t).2 ^ 2 = R ^ 2 := by
  rw [shift_eq]
  have : (0 : ℝ) < 1 + t ^ 2 := by positivity
  simp only
  field_simp
  ring

theorem shift_neg (R t : ℝ) : shift (-R) t = - shift R t := by
  rw [shift_eq, shift_eq]; ext <;> simp <;> ring

theorem cover_pos (r : ℝ) (hr : 0 < r) (w : Point) (hw : w.1 ^ 2 + w.2 ^ 2 = r ^ 2) (h1 : 0 ≤ w.1) :
    ∃ t ∈ Set.Icc (-1 : ℝ) 1, shift r t = w := by
  have hp : 0 < r + w.1 := by linarith
  have hsq : w.2 ^ 2 ≤ (r + w.1) ^ 2 := by nlinarith
  obtain ⟨b1, b2⟩ := abs_le_of_sq_le_sq' hsq hp.le
  refine ⟨w.2 / (r + w.1), ⟨?_, ?_⟩, ?_⟩
  · rw [le_div_iff₀ hp]; linarith
  · rw [div_le_iff₀ hp]; linarith
  · rw [shift_eq]
    have key : (r + w.1) ^ 2 + w.2 ^ 2 = 2 * r * (r + w.1) := by linear_combination hw
    have hD : 1 + (w.2 / (r + w.1)) ^ 2 = 2 * r / (r + w.1) := by
      field_simp; linear_combination key
    ext
    · simp only
      rw [hD, div_eq_iff (by positivity)]
      field_simp
      linear_combination (-1 : ℝ) * hw
    · simp only
      rw [hD, div_eq_iff (by positivity)]
      field_simp

theorem cover (r : ℝ) (hr : 0 < r) (w : Point) (hw : w.1 ^ 2 + w.2 ^ 2 = r ^ 2) :
    ∃ t ∈ Set.Icc (-1 : ℝ) 1, shift r t = w ∨ shift (-r) t = w := by
  rcases le_total 0 w.1 with h | h
  · obtain ⟨t, ht, e⟩ := cover_pos r hr w hw h
    exact ⟨t, ht, Or.inl e⟩
  · obtain ⟨t, ht, e⟩ := cover_pos r hr (-w) (by simp only [Prod.fst_neg, Prod.snd_neg]; linarith)
      (by simp only [Prod.fst_neg]; linarith)
    refine ⟨t, ht, Or.inr ?_⟩
    rw [shift_neg, e, neg_neg]


theorem test_sub {p : Piece} {x y : Poly} (hx : x ∈ ends p) (hy : y ∈ ends p) : y - x ∈ tests p := by
  simp only [tests, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image]
  exact Or.inl ⟨y, hy, x, hx, rfl⟩

theorem test_height {p : Piece} {x : Poly} (hx : x ∈ ends p) : height p x ∈ tests p := by
  simp only [tests, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image]
  exact Or.inr ⟨x, hx, rfl⟩

theorem upper_eq {p : Piece} {t t' : ℝ} (H : ∀ q ∈ tests p, (0 < q.eval t ↔ 0 < q.eval t'))
    {x y : Poly} (hx : x ∈ ends p) (hy : y ∈ ends p) : upper x y t = upper x y t' := by
  have h := H _ (test_sub hx hy)
  simp only [eval_sub, sub_pos] at h
  unfold upper
  by_cases hc : x.eval t < y.eval t
  · rw [if_pos hc, if_pos (h.mp hc)]
  · rw [if_neg hc, if_neg (fun h' => hc (h.mpr h'))]

theorem lower_eq {p : Piece} {t t' : ℝ} (H : ∀ q ∈ tests p, (0 < q.eval t ↔ 0 < q.eval t'))
    {x y : Poly} (hx : x ∈ ends p) (hy : y ∈ ends p) : lower x y t = lower x y t' := by
  have h := H _ (test_sub hx hy)
  simp only [eval_sub, sub_pos] at h
  unfold lower
  by_cases hc : x.eval t < y.eval t
  · rw [if_pos hc, if_pos (h.mp hc)]
  · rw [if_neg hc, if_neg (fun h' => hc (h.mpr h'))]

theorem positive_eq {p : Piece} {t t' : ℝ} (H : ∀ q ∈ tests p, (0 < q.eval t ↔ 0 < q.eval t'))
    {x : Poly} (hx : x ∈ ends p) : positive (height p x) t = positive (height p x) t' := by
  have h := H _ (test_height hx)
  unfold positive
  by_cases hc : 0 < (height p x).eval t
  · rw [if_pos hc, if_pos (h.mp hc)]
  · rw [if_neg hc, if_neg (fun h' => hc (h.mpr h'))]

theorem active_eq {p : Piece} {t t' : ℝ} (H : ∀ q ∈ tests p, (0 < q.eval t ↔ 0 < q.eval t')) :
    active p t = active p t' := by
  have e1 : upper p.l p.l' t = upper p.l p.l' t' := upper_eq H (l_mem p) (l'_mem p)
  have e2 : lower p.r p.r' t = lower p.r p.r' t' := lower_eq H (r_mem p) (r'_mem p)
  have ha := upper_mem t' (l_mem p) (l'_mem p)
  have hl := lower_mem t' (r_mem p) (r'_mem p)
  have e3 : upper (upper p.l p.l' t') (lower p.r p.r' t') t =
      upper (upper p.l p.l' t') (lower p.r p.r' t') t' := upper_eq H ha hl
  have hb := upper_mem t' ha hl
  have e4 := positive_eq H ha
  have e5 := positive_eq H hb
  unfold active
  dsimp only
  rw [e1, e2, e3, e4, e5]

theorem sign_const (q : Poly) {a b : ℝ} (hq : ∀ x ∈ Set.Ioo a b, q.eval x ≠ 0) {t t' : ℝ}
    (ht : t ∈ Set.Ioo a b) (ht' : t' ∈ Set.Ioo a b) : (0 < q.eval t ↔ 0 < q.eval t') := by
  have key : ∀ u v, u ∈ Set.Ioo a b → v ∈ Set.Ioo a b → 0 < q.eval u → 0 < q.eval v := by
    intro u v hu hv hpos
    by_contra hneg
    push Not at hneg
    have hsub : Set.uIcc u v ⊆ Set.Ioo a b := Set.ordConnected_Ioo.uIcc_subset hu hv
    have h0 : (0 : ℝ) ∈ Set.uIcc (q.eval u) (q.eval v) := Set.mem_uIcc.mpr (Or.inr ⟨hneg, hpos.le⟩)
    obtain ⟨w, hw, hw0⟩ := intermediate_value_uIcc (q.continuous.continuousOn) h0
    exact hq w (hsub hw) hw0
  exact ⟨key t t' ht ht', key t' t ht' ht⟩

theorem ratio_deriv (p : Poly) (t : ℝ) :
    HasDerivAt (fun x => p.eval x / (D.eval x) ^ 2) ((station p).eval t / (D.eval t) ^ 3) t := by
  have hD := D_pos t
  have h1 := p.hasDerivAt t
  have h2 := (D.hasDerivAt t).pow 2
  have h3 := h1.div h2 (pow_pos hD 2).ne'
  refine h3.congr_deriv ?_
  have dD : (derivative D).eval t = 2 * t := by simp [D]; norm_num
  have eD : D.eval t = 1 + t ^ 2 := by simp [D]
  unfold station
  simp only [Pi.pow_apply, eval_sub, eval_mul, eval_C, eval_X, dD]
  rw [eD] at hD ⊢
  field_simp
  ring

theorem min_exists (P Q : Polygon) (R : ℝ) :
    ∃ c ∈ candidates (parts P Q R), ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      overlap P Q (shift R c) ≤ overlap P Q (shift R t) := by
  set f := parts P Q R with hf
  set g := fun t => overlap P Q (shift R t) with hg
  have gc : Continuous g := cont_ov P Q R
  set B := breaks f with hB
  have hBsub : ∀ x ∈ B, x ∈ Set.Icc (-1 : ℝ) 1 := by
    intro x hx
    simp only [hB, breaks, Finset.mem_insert, Finset.mem_filter] at hx
    rcases hx with rfl | rfl | ⟨_, h⟩
    · constructor <;> norm_num
    · constructor <;> norm_num
    · exact h
  have hm1 : (-1 : ℝ) ∈ B := Finset.mem_insert_self _ _
  have hp1 : (1 : ℝ) ∈ B := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hBc : ∀ x ∈ B, x ∈ candidates f := by
    intro x hx; unfold candidates; exact Finset.mem_union_left _ hx
  obtain ⟨t0, ht0, hmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1)) gc.continuousOn
  by_cases h0 : t0 ∈ B
  · exact ⟨t0, hBc t0 h0, fun t ht => hmin ht⟩
  have hlo : -1 < t0 := lt_of_le_of_ne ht0.1 (fun h => h0 (h ▸ hm1))
  have hhi : t0 < 1 := lt_of_le_of_ne ht0.2 (fun h => h0 (h ▸ hp1))
  set L := B.filter (· < t0) with hL
  have hLne : L.Nonempty := ⟨-1, Finset.mem_filter.mpr ⟨hm1, hlo⟩⟩
  set a := L.max' hLne with ha
  have haL : a ∈ L := L.max'_mem hLne
  have haB : a ∈ B := (Finset.mem_filter.mp haL).1
  have hat : a < t0 := (Finset.mem_filter.mp haL).2
  have hamax : ∀ x ∈ B, x < t0 → x ≤ a := fun x hx hxt =>
    L.le_max' x (Finset.mem_filter.mpr ⟨hx, hxt⟩)
  set T := B.filter (fun x => a < x) with hT
  have hTne : T.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨hp1, by linarith⟩⟩
  have hb_def : rightEnd B a = T.min' hTne := by unfold rightEnd; rw [dif_pos hTne]
  set b := rightEnd B a with hbd
  have hbT : b ∈ T := hb_def ▸ T.min'_mem hTne
  have hbB : b ∈ B := (Finset.mem_filter.mp hbT).1
  have hab : a < b := (Finset.mem_filter.mp hbT).2
  have hbmin : ∀ x ∈ B, a < x → b ≤ x := fun x hx hax =>
    hb_def ▸ T.min'_le x (Finset.mem_filter.mpr ⟨hx, hax⟩)
  have htb : t0 < b := by
    by_contra hc
    push Not at hc
    rcases lt_or_eq_of_le hc with hc | hc
    · have := hamax b hbB hc; linarith
    · exact h0 (hc ▸ hbB)
  have hgap : ∀ x ∈ Set.Ioo a b, x ∉ B := by
    intro x hx hxB
    rcases lt_or_ge x t0 with h | h
    · have := hamax x hxB h; linarith [hx.1]
    · have := hbmin x hxB hx.1; linarith [hx.2]
  have hIa := hBsub a haB
  have hIb := hBsub b hbB
  have hnr : ∀ i, ∀ q ∈ tests (f i), ∀ x ∈ Set.Ioo a b, q ≠ 0 → q.eval x ≠ 0 := by
    intro i q hq x hx hq0 hqx
    apply hgap x hx
    simp only [hB, breaks]
    apply Finset.mem_insert_of_mem
    apply Finset.mem_insert_of_mem
    rw [Finset.mem_filter]
    refine ⟨?_, ⟨by linarith [hx.1, hIa.1], by linarith [hx.2, hIb.2]⟩⟩
    rw [Finset.mem_biUnion]
    refine ⟨i, Finset.mem_univ _, ?_⟩
    rw [Finset.mem_biUnion]
    refine ⟨q, hq, ?_⟩
    unfold rootsOf
    rw [Multiset.mem_toFinset, mem_roots hq0]
    exact hqx
  have hm : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hprof : ∀ t ∈ Set.Ioo a b, profile f t = profile f ((a + b) / 2) := by
    intro t ht
    unfold profile
    apply Finset.sum_congr rfl
    intro i _
    apply active_eq
    intro q hq
    by_cases hq0 : q = 0
    · simp [hq0]
    · exact sign_const q (fun x hx => hnr i q hq x hx hq0) ht hm
  set Pc := profile f ((a + b) / 2) with hPc
  have hgeq : ∀ t ∈ Set.Ioo a b, g t = Pc.eval t / (D.eval t) ^ 2 := by
    intro t ht
    simp only [hg]
    rw [part1, hprof t ht]
  have hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt g ((station Pc).eval t / (D.eval t) ^ 3) t := by
    intro t ht
    apply (ratio_deriv Pc t).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
    exact hgeq x hx
  by_cases hs : station Pc = 0
  · refine ⟨a, hBc a haB, fun t ht => ?_⟩
    obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope g
      (fun t => (station Pc).eval t / (D.eval t) ^ 3) hat gc.continuousOn
      (fun x hx => hderiv x ⟨hx.1, lt_trans hx.2 htb⟩)
    rw [hs, eval_zero, zero_div] at hc'
    have hne : t0 - a ≠ 0 := by linarith
    have e : g t0 = g a := by
      have := (div_eq_zero_iff.mp hc'.symm).resolve_right hne
      linarith
    calc g a = g t0 := e.symm
      _ ≤ g t := hmin ht
  · refine ⟨t0, ?_, fun t ht => hmin ht⟩
    have hloc : IsLocalMin g t0 := hmin.isLocalMin (Icc_mem_nhds hlo hhi)
    have hz := hloc.hasDerivAt_eq_zero (hderiv t0 ⟨hat, htb⟩)
    have hz' : (station Pc).eval t0 = 0 := by
      have := pow_pos (D_pos t0) 3
      rwa [div_eq_zero_iff, or_iff_left this.ne'] at hz
    unfold candidates
    apply Finset.mem_union_right
    rw [Finset.mem_biUnion]
    refine ⟨a, haB, ?_⟩
    rw [Finset.mem_filter]
    refine ⟨?_, hat, htb⟩
    unfold rootsOf
    rw [Multiset.mem_toFinset, mem_roots hs]
    exact hz'


theorem part4 (P Q : Polygon) (r : ℝ) (hr : 0 < r) :
    ∃ z ∈ directions P Q r, z.1 ^ 2 + z.2 ^ 2 = r ^ 2 ∧
      ∀ w : Point, w.1 ^ 2 + w.2 ^ 2 = r ^ 2 → overlap P Q z ≤ overlap P Q w := by
  obtain ⟨c1, hc1, m1⟩ := min_exists P Q r
  obtain ⟨c2, hc2, m2⟩ := min_exists P Q (-r)
  have d1 : shift r c1 ∈ directions P Q r := by
    unfold directions; exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hc1)
  have d2 : shift (-r) c2 ∈ directions P Q r := by
    unfold directions; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hc2)
  have n1 : (shift r c1).1 ^ 2 + (shift r c1).2 ^ 2 = r ^ 2 := shift_norm r c1
  have n2 : (shift (-r) c2).1 ^ 2 + (shift (-r) c2).2 ^ 2 = r ^ 2 := by rw [shift_norm]; ring
  have hall : ∀ w : Point, w.1 ^ 2 + w.2 ^ 2 = r ^ 2 →
      overlap P Q (shift r c1) ≤ overlap P Q w ∨ overlap P Q (shift (-r) c2) ≤ overlap P Q w := by
    intro w hw
    obtain ⟨t, ht, e | e⟩ := cover r hr w hw
    · left; rw [← e]; exact m1 t ht
    · right; rw [← e]; exact m2 t ht
  rcases le_total (overlap P Q (shift r c1)) (overlap P Q (shift (-r) c2)) with h | h
  · refine ⟨_, d1, n1, fun w hw => ?_⟩
    rcases hall w hw with h' | h'
    · exact h'
    · exact h.trans h'
  · refine ⟨_, d2, n2, fun w hw => ?_⟩
    rcases hall w hw with h' | h'
    · exact h.trans h'
    · exact h'

end X271B

theorem OMA.solution : type_of% @OMA.S_mo_168079.main := by
  intro P Q r hr
  exact ⟨X271B.part1 P Q, X271B.part2 P Q, X271B.part3 P Q r, X271B.part4 P Q r hr⟩
