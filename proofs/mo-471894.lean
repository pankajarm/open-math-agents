import OMAStatements.S_mo_471894

open OMA.S_mo_471894

/-! ### Basic `Q` arithmetic lemmas -/

private lemma den_pos_int (a : Q) : (0 : Int) < (a.den : Int) :=
  Int.natCast_pos.mpr a.den_pos

private lemma den_nonneg_int (a : Q) : (0 : Int) ≤ (a.den : Int) :=
  Int.le_of_lt (den_pos_int a)

private lemma qLe_trans {a b c : Q} (h1 : qLe a b) (h2 : qLe b c) : qLe a c := by
  unfold qLe at h1 h2 ⊢
  have hb := den_pos_int b
  have h1' := Int.mul_le_mul_of_nonneg_right h1 (den_nonneg_int c)
  have h2' := Int.mul_le_mul_of_nonneg_right h2 (den_nonneg_int a)
  have h3 : a.num * (c.den : Int) * (b.den : Int) ≤ c.num * (a.den : Int) * (b.den : Int) := by
    grind
  exact Int.le_of_mul_le_mul_right h3 hb

private lemma qLe_of_qEq {a b : Q} (h : qEq a b) : qLe a b := Int.le_of_eq h

private lemma qLt_of_qLt_of_qLe {a b c : Q} (h1 : qLt a b) (h2 : qLe b c) : qLt a c := by
  simp only [qLt, qLe] at h1 h2 ⊢
  have hb := den_pos_int b
  have h1' := Int.mul_lt_mul_of_pos_right h1 (den_pos_int c)
  have h2' := Int.mul_le_mul_of_nonneg_right h2 (den_nonneg_int a)
  have h3 : a.num * (c.den : Int) * (b.den : Int) < c.num * (a.den : Int) * (b.den : Int) := by
    grind
  exact Int.lt_of_mul_lt_mul_right h3 (Int.le_of_lt hb)

private lemma qLe_add_le {a b c d : Q} (h1 : qLe a b) (h2 : qLe c d) :
    qLe (qAdd a c) (qAdd b d) := by
  simp only [qLe, qAdd, Int.natCast_mul] at h1 h2 ⊢
  have h1' := Int.mul_le_mul_of_nonneg_right h1 (Int.mul_nonneg (den_nonneg_int c) (den_nonneg_int d))
  have h2' := Int.mul_le_mul_of_nonneg_right h2 (Int.mul_nonneg (den_nonneg_int a) (den_nonneg_int b))
  grind

private lemma qLe_mul_nonneg_left {a b c : Q} (ha : qLe (qOfInt 0) a) (hbc : qLe b c) :
    qLe (qMul a b) (qMul a c) := by
  simp only [qLe, qMul, qOfInt, Int.natCast_mul] at ha hbc ⊢
  have ha' : 0 ≤ a.num := by omega
  have h1 := Int.mul_le_mul_of_nonneg_left hbc (Int.mul_nonneg ha' (den_nonneg_int a))
  grind

private lemma qAdd_sub_cancel (a b : Q) : qEq (qAdd (qSub a b) b) a := by
  simp only [qEq, qSub, qAdd, qNeg, Int.natCast_mul]
  grind

private lemma qLe_conv_upper {x y c t : Q} (hx : qLe x c) (hy : qLe y c)
    (ht0 : qLe (qOfInt 0) t) (ht1 : qLe t (qOfInt 1)) :
    qLe (qAdd (qMul (qSub (qOfInt 1) t) x) (qMul t y)) c := by
  have h1t : qLe (qOfInt 0) (qSub (qOfInt 1) t) := by
    simp only [qLe, qSub, qAdd, qNeg, qOfInt, Int.natCast_mul] at ht1 ⊢
    omega
  have h1 := qLe_mul_nonneg_left h1t hx
  have h2 := qLe_mul_nonneg_left ht0 hy
  have hsum := qLe_add_le h1 h2
  have heq : qEq (qAdd (qMul (qSub (qOfInt 1) t) c) (qMul t c)) c := by
    simp only [qEq, qSub, qAdd, qMul, qNeg, qOfInt, Int.natCast_mul]
    grind
  exact qLe_trans hsum (qLe_of_qEq heq)

private lemma qLe_conv_lower {x y c t : Q} (hx : qLe c x) (hy : qLe c y)
    (ht0 : qLe (qOfInt 0) t) (ht1 : qLe t (qOfInt 1)) :
    qLe c (qAdd (qMul (qSub (qOfInt 1) t) x) (qMul t y)) := by
  have h1t : qLe (qOfInt 0) (qSub (qOfInt 1) t) := by
    simp only [qLe, qSub, qAdd, qNeg, qOfInt, Int.natCast_mul] at ht1 ⊢
    omega
  have h1 := qLe_mul_nonneg_left h1t hx
  have h2 := qLe_mul_nonneg_left ht0 hy
  have hsum := qLe_add_le h1 h2
  have heq : qEq c (qAdd (qMul (qSub (qOfInt 1) t) c) (qMul t c)) := by
    simp only [qEq, qSub, qAdd, qMul, qNeg, qOfInt, Int.natCast_mul]
    grind
  exact qLe_trans (qLe_of_qEq heq) hsum

private lemma qLe_sq_of_bounds {x y lo hi : Q}
    (hx1 : qLe lo x) (hx2 : qLe x hi) (hy1 : qLe lo y) (hy2 : qLe y hi) :
    qLe (qMul (qSub x y) (qSub x y)) (qMul (qSub hi lo) (qSub hi lo)) := by
  have hd1 : qLe (qSub x y) (qSub hi lo) := by
    simp only [qLe, qSub, qAdd, qNeg, Int.natCast_mul] at hx2 hy1 ⊢
    have h1 := Int.mul_le_mul_of_nonneg_right hx2 (Int.mul_nonneg (den_nonneg_int y) (den_nonneg_int lo))
    have h2 := Int.mul_le_mul_of_nonneg_right hy1 (Int.mul_nonneg (den_nonneg_int x) (den_nonneg_int hi))
    grind
  have hd2 : qLe (qSub y x) (qSub hi lo) := by
    simp only [qLe, qSub, qAdd, qNeg, Int.natCast_mul] at hx1 hy2 ⊢
    have h1 := Int.mul_le_mul_of_nonneg_right hy2 (Int.mul_nonneg (den_nonneg_int x) (den_nonneg_int lo))
    have h2 := Int.mul_le_mul_of_nonneg_right hx1 (Int.mul_nonneg (den_nonneg_int y) (den_nonneg_int hi))
    grind
  have hnonneg : qLe (qOfInt 0) (qSub hi lo) := by
    have hlo_hi := qLe_trans hx1 hx2
    simp only [qLe, qSub, qAdd, qNeg, qOfInt, Int.natCast_mul] at hlo_hi ⊢
    grind
  by_cases hxy : qLe (qOfInt 0) (qSub x y)
  · exact qLe_trans (qLe_mul_nonneg_left hxy hd1)
      (by
        have h1 := qLe_mul_nonneg_left hnonneg hd1
        unfold qLe qMul at h1 ⊢
        simp only [Int.natCast_mul] at h1 ⊢
        grind)
  · have hyx : qLe (qOfInt 0) (qSub y x) := by
      unfold qLe qSub qAdd qNeg qOfInt at hxy ⊢
      simp only [Int.natCast_mul] at hxy ⊢
      grind
    have hsq_eq : qEq (qMul (qSub x y) (qSub x y)) (qMul (qSub y x) (qSub y x)) := by
      unfold qEq qMul qSub qAdd qNeg
      simp only [Int.natCast_mul]
      grind
    exact qLe_trans (qLe_of_qEq hsq_eq)
      (qLe_trans (qLe_mul_nonneg_left hyx hd2)
        (by
          have h1 := qLe_mul_nonneg_left hnonneg hd2
          unfold qLe qMul at h1 ⊢
          simp only [Int.natCast_mul] at h1 ⊢
          grind))

/-! ### Part 1: Half-Space Convexity -/

private lemma convex_inter_halfspace (S : QPt → Prop) (u v c : Q) (hS : IsConvex S) :
    IsConvex (fun p => S p ∧ qLe (qAdd (qMul u p.1) (qMul v p.2)) c) := by
  intro p q ⟨hpS, hpH⟩ ⟨hqS, hqH⟩ t ht0 ht1
  refine ⟨hS p q hpS hqS t ht0 ht1, ?_⟩
  have hlin : qEq
      (qAdd (qMul u (qAdd (qMul (qSub (qOfInt 1) t) p.1) (qMul t q.1)))
            (qMul v (qAdd (qMul (qSub (qOfInt 1) t) p.2) (qMul t q.2))))
      (qAdd (qMul (qSub (qOfInt 1) t) (qAdd (qMul u p.1) (qMul v p.2)))
            (qMul t (qAdd (qMul u q.1) (qMul v q.2)))) := by
    simp only [qEq, qSub, qAdd, qMul, qNeg, qOfInt, Int.natCast_mul]
    grind
  exact qLe_trans (qLe_of_qEq hlin) (qLe_conv_upper hpH hqH ht0 ht1)

/-! ### Translation & Central Inversion Isometries -/

private lemma qEq_dist2_of_qSub {p1 q1 p2 q2 : QPt}
    (hx : qEq (qSub p1.1 q1.1) (qSub p2.1 q2.1))
    (hy : qEq (qSub p1.2 q1.2) (qSub p2.2 q2.2)) :
    qEq (dist2 p1 q1) (dist2 p2 q2) := by
  dsimp only [dist2]
  generalize hdx1 : qSub p1.1 q1.1 = dx1 at hx ⊢
  generalize hdx2 : qSub p2.1 q2.1 = dx2 at hx ⊢
  generalize hdy1 : qSub p1.2 q1.2 = dy1 at hy ⊢
  generalize hdy2 : qSub p2.2 q2.2 = dy2 at hy ⊢
  simp only [qEq, qAdd, qMul, Int.natCast_mul] at hx hy ⊢
  grind

private lemma qSub_add_right (a b c : Q) : qEq (qSub (qAdd a c) (qAdd b c)) (qSub a b) := by
  simp only [qEq, qSub, qAdd, qNeg, Int.natCast_mul]
  grind

private lemma translation_isometry (dx dy : Q) :
    IsIsometry (fun p : QPt => (qAdd p.1 dx, qAdd p.2 dy)) := by
  constructor
  · intro p q
    exact qEq_dist2_of_qSub (qSub_add_right p.1 q.1 dx) (qSub_add_right p.2 q.2 dy)
  · intro y
    refine ⟨(qSub y.1 dx, qSub y.2 dy), qAdd_sub_cancel y.1 dx, qAdd_sub_cancel y.2 dy⟩

private lemma central_inv_isometry :
    IsIsometry (fun p : QPt => (qNeg p.1, qNeg p.2)) := by
  constructor
  · intro p q
    dsimp only [dist2]
    have hx : qEq (qMul (qSub (qNeg p.1) (qNeg q.1)) (qSub (qNeg p.1) (qNeg q.1)))
        (qMul (qSub p.1 q.1) (qSub p.1 q.1)) := by
      simp only [qEq, qMul, qSub, qAdd, qNeg, Int.natCast_mul]; grind
    have hy : qEq (qMul (qSub (qNeg p.2) (qNeg q.2)) (qSub (qNeg p.2) (qNeg q.2)))
        (qMul (qSub p.2 q.2) (qSub p.2 q.2)) := by
      simp only [qEq, qMul, qSub, qAdd, qNeg, Int.natCast_mul]; grind
    generalize h1 : qMul (qSub (qNeg p.1) (qNeg q.1)) (qSub (qNeg p.1) (qNeg q.1)) = a1 at hx ⊢
    generalize h2 : qMul (qSub p.1 q.1) (qSub p.1 q.1) = a2 at hx ⊢
    generalize h3 : qMul (qSub (qNeg p.2) (qNeg q.2)) (qSub (qNeg p.2) (qNeg q.2)) = b1 at hy ⊢
    generalize h4 : qMul (qSub p.2 q.2) (qSub p.2 q.2) = b2 at hy ⊢
    simp only [qEq, qAdd, Int.natCast_mul] at hx hy ⊢
    grind
  · intro y
    refine ⟨(qNeg y.1, qNeg y.2), ?_, ?_⟩
    · unfold qEq qNeg; grind
    · unfold qEq qNeg; grind

/-! ### Main Theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_471894.main := by
  refine ⟨convex_inter_halfspace, ?_, ?_, ?_⟩
  · -- Part 2: Non-square rectangles
    intro a b m hm ha hab
    have hm_pos : m > 0 := by omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- rectRegion is convex
      intro p q ⟨hp1, hp2, hp3, hp4⟩ ⟨hq1, hq2, hq3, hq4⟩ t ht0 ht1
      exact ⟨qLe_conv_lower hp1 hq1 ht0 ht1, qLe_conv_upper hp2 hq2 ht0 ht1,
             qLe_conv_lower hp3 hq3 ht0 ht1, qLe_conv_upper hp4 hq4 ht0 ht1⟩
    · -- vertStrip convex & congruent
      intro j _
      constructor
      · intro p q ⟨hp1, hp2, hp3, hp4⟩ ⟨hq1, hq2, hq3, hq4⟩ t ht0 ht1
        exact ⟨qLe_conv_lower hp1 hq1 ht0 ht1, qLe_conv_upper hp2 hq2 ht0 ht1,
               qLe_conv_lower hp3 hq3 ht0 ht1, qLe_conv_upper hp4 hq4 ht0 ht1⟩
      · let shift := qMul (qOfNatPair j m hm_pos) a
        refine ⟨fun p => (qAdd p.1 shift, p.2), ?_, ?_, ?_⟩
        · constructor
          · intro p q
            exact qEq_dist2_of_qSub (qSub_add_right p.1 q.1 shift) rfl
          · intro y
            refine ⟨(qSub y.1 shift, y.2), qAdd_sub_cancel y.1 shift, rfl⟩
        · intro p ⟨hp1, hp2, hp3, hp4⟩
          refine ⟨?_, ?_, hp3, hp4⟩
          · simp only [qLe, qAdd, qMul, qOfNatPair, shift, Int.natCast_mul] at hp1 ⊢
            have hm' : (0 : Int) < (m : Int) := Int.natCast_pos.mpr hm_pos
            have ha' : (0 : Int) < (a.den : Int) := den_pos_int a
            have h1 := Int.mul_le_mul_of_nonneg_right hp1 (Int.mul_nonneg (Int.le_of_lt hm') (Int.le_of_lt ha'))
            grind
          · simp only [qLe, qAdd, qMul, qOfNatPair, shift, Int.natCast_mul, Int.natCast_add] at hp2 ⊢
            have hm' : (0 : Int) < (m : Int) := Int.natCast_pos.mpr hm_pos
            have ha' : (0 : Int) < (a.den : Int) := den_pos_int a
            have h1 := Int.mul_le_mul_of_nonneg_right hp2 (Int.mul_nonneg (Int.le_of_lt hm') (Int.le_of_lt ha'))
            grind
        · intro q ⟨hq1, hq2, hq3, hq4⟩
          refine ⟨(qSub q.1 shift, q.2), ⟨?_, ?_, hq3, hq4⟩, ?_, rfl⟩
          · simp only [qLe, qSub, qAdd, qNeg, qMul, qOfNatPair, shift, Int.natCast_mul] at hq1 ⊢
            have hm' : (0 : Int) < (m : Int) := Int.natCast_pos.mpr hm_pos
            have ha' : (0 : Int) < (a.den : Int) := den_pos_int a
            have h1 := Int.mul_le_mul_of_nonneg_right hq1 (Int.mul_nonneg (Int.le_of_lt hm') (Int.le_of_lt ha'))
            grind
          · simp only [qLe, qSub, qAdd, qNeg, qMul, qOfNatPair, shift, Int.natCast_mul, Int.natCast_add] at hq2 ⊢
            have hm' : (0 : Int) < (m : Int) := Int.natCast_pos.mpr hm_pos
            have ha' : (0 : Int) < (a.den : Int) := den_pos_int a
            have h1 := Int.mul_le_mul_of_nonneg_right hq2 (Int.mul_nonneg (Int.le_of_lt hm') (Int.le_of_lt ha'))
            grind
          · exact qAdd_sub_cancel q.1 shift
    · -- horizStrip convex & congruent
      intro j _
      constructor
      · intro p q ⟨hp1, hp2, hp3, hp4⟩ ⟨hq1, hq2, hq3, hq4⟩ t ht0 ht1
        exact ⟨qLe_conv_lower hp1 hq1 ht0 ht1, qLe_conv_upper hp2 hq2 ht0 ht1,
               qLe_conv_lower hp3 hq3 ht0 ht1, qLe_conv_upper hp4 hq4 ht0 ht1⟩
      · let shift := qMul (qOfNatPair j m hm_pos) b
        refine ⟨fun p => (p.1, qAdd p.2 shift), ?_, ?_, ?_⟩
        · constructor
          · intro p q
            exact qEq_dist2_of_qSub rfl (qSub_add_right p.2 q.2 shift)
          · intro y
            refine ⟨(y.1, qSub y.2 shift), rfl, qAdd_sub_cancel y.2 shift⟩
        · intro p ⟨hp1, hp2, hp3, hp4⟩
          refine ⟨hp1, hp2, ?_, ?_⟩
          · simp only [qLe, qAdd, qMul, qOfNatPair, shift, Int.natCast_mul] at hp3 ⊢
            have hm' : (0 : Int) < (m : Int) := Int.natCast_pos.mpr hm_pos
            have hb' : (0 : Int) < (b.den : Int) := den_pos_int b
            have h1 := Int.mul_le_mul_of_nonneg_right hp3 (Int.mul_nonneg (Int.le_of_lt hm') (Int.le_of_lt hb'))
            grind
          · simp only [qLe, qAdd, qMul, qOfNatPair, shift, Int.natCast_mul, Int.natCast_add] at hp4 ⊢
            have hm' : (0 : Int) < (m : Int) := Int.natCast_pos.mpr hm_pos
            have hb' : (0 : Int) < (b.den : Int) := den_pos_int b
            have h1 := Int.mul_le_mul_of_nonneg_right hp4 (Int.mul_nonneg (Int.le_of_lt hm') (Int.le_of_lt hb'))
            grind
        · intro q ⟨hq1, hq2, hq3, hq4⟩
          refine ⟨(q.1, qSub q.2 shift), ⟨hq1, hq2, ?_, ?_⟩, rfl, ?_⟩
          · simp only [qLe, qSub, qAdd, qNeg, qMul, qOfNatPair, shift, Int.natCast_mul] at hq3 ⊢
            have hm' : (0 : Int) < (m : Int) := Int.natCast_pos.mpr hm_pos
            have hb' : (0 : Int) < (b.den : Int) := den_pos_int b
            have h1 := Int.mul_le_mul_of_nonneg_right hq3 (Int.mul_nonneg (Int.le_of_lt hm') (Int.le_of_lt hb'))
            grind
          · simp only [qLe, qSub, qAdd, qNeg, qMul, qOfNatPair, shift, Int.natCast_mul, Int.natCast_add] at hq4 ⊢
            have hm' : (0 : Int) < (m : Int) := Int.natCast_pos.mpr hm_pos
            have hb' : (0 : Int) < (b.den : Int) := den_pos_int b
            have h1 := Int.mul_le_mul_of_nonneg_right hq4 (Int.mul_nonneg (Int.le_of_lt hm') (Int.le_of_lt hb'))
            grind
          · exact qAdd_sub_cancel q.2 shift
    · -- ¬ IsCongruent (vertStrip 0) (horizStrip 0)
      intro ⟨T, hTiso, hTmap, _⟩
      let p0 : QPt := (qOfInt 0, qOfInt 0)
      let p1 : QPt := (qMul (qOfNatPair 1 m hm_pos) a, b)
      have ha_pos : (0 : Int) < a.num := by
        unfold qLt qOfInt at ha; dsimp only at ha; omega
      have hb_pos : (0 : Int) < b.num := by
        unfold qLt at hab
        have h1 := Int.mul_pos ha_pos (den_pos_int b)
        have h2 : 0 < b.num * (a.den : Int) := Int.lt_trans h1 hab
        exact Classical.byContradiction fun hle => by
          have hle' : b.num ≤ 0 := by omega
          have := Int.mul_nonpos_of_nonpos_of_nonneg hle' (den_nonneg_int a)
          omega
      have hp0 : vertStrip a b m 0 hm_pos p0 := by
        refine ⟨?_, ?_, Int.le_refl _, ?_⟩
        · simp [p0, qLe, qMul, qOfNatPair, qOfInt]
        · simp [p0, qLe, qMul, qOfNatPair, qOfInt]; omega
        · simp [p0, qLe, qOfInt]; omega
      have hp1 : vertStrip a b m 0 hm_pos p1 := by
        refine ⟨?_, Int.le_refl _, ?_, Int.le_refl _⟩
        · simp only [p1, qLe, qMul, qOfNatPair, Int.natCast_mul]
          have := Int.mul_pos ha_pos (Int.mul_pos (Int.natCast_pos.mpr hm_pos) (den_pos_int a))
          grind
        · simp [p1, qLe, qOfInt]; omega
      have hTp0 := hTmap p0 hp0
      have hTp1 := hTmap p1 hp1
      have hdx := qLe_sq_of_bounds hTp0.1 hTp0.2.1 hTp1.1 hTp1.2.1
      have hdy := qLe_sq_of_bounds hTp0.2.2.1 hTp0.2.2.2 hTp1.2.2.1 hTp1.2.2.2
      have hdist_le : qLe (dist2 (T p0) (T p1))
          (qAdd (qMul a a)
                (qMul (qMul (qOfNatPair 1 m hm_pos) b) (qMul (qOfNatPair 1 m hm_pos) b))) := by
        have h1 := qLe_add_le hdx hdy
        have heq : qEq
            (qAdd (qMul (qSub a (qOfInt 0)) (qSub a (qOfInt 0)))
                  (qMul (qSub (qMul (qOfNatPair 1 m hm_pos) b) (qMul (qOfNatPair 0 m hm_pos) b))
                        (qSub (qMul (qOfNatPair 1 m hm_pos) b) (qMul (qOfNatPair 0 m hm_pos) b))))
            (qAdd (qMul a a)
                  (qMul (qMul (qOfNatPair 1 m hm_pos) b) (qMul (qOfNatPair 1 m hm_pos) b))) := by
          simp only [qEq, qSub, qAdd, qNeg, qMul, qOfNatPair, qOfInt, Int.natCast_mul]
          grind
        exact qLe_trans h1 (qLe_of_qEq heq)
      have hdist_eq : qEq (dist2 p0 p1) (dist2 (T p0) (T p1)) := (hTiso.1 p0 p1).symm
      have hle_final := qLe_trans (qLe_of_qEq hdist_eq) hdist_le
      have hlt_strict : qLt
          (qAdd (qMul a a)
                (qMul (qMul (qOfNatPair 1 m hm_pos) b) (qMul (qOfNatPair 1 m hm_pos) b)))
          (dist2 p0 p1) := by
        simp only [qLt, dist2, p0, p1, qSub, qAdd, qNeg, qMul, qOfNatPair, qOfInt, Int.natCast_mul]
        unfold qLt at hab
        have hba : (0 : Int) < b.num * (a.den : Int) - a.num * (b.den : Int) := by omega
        have hba_sum : (0 : Int) < b.num * (a.den : Int) + a.num * (b.den : Int) := by
          have h1 := Int.mul_pos hb_pos (den_pos_int a)
          have h2 := Int.mul_pos ha_pos (den_pos_int b)
          omega
        have hm2 : (0 : Int) < (m : Int) * (m : Int) - 1 := by
          have : (2 : Int) ≤ (m : Int) := by omega
          have : (4 : Int) ≤ (m : Int) * (m : Int) := Int.mul_le_mul this this (by omega) (by omega)
          omega
        have hprod_pos : (0 : Int) <
            (b.num * (a.den : Int) - a.num * (b.den : Int)) *
            (b.num * (a.den : Int) + a.num * (b.den : Int)) *
            ((m : Int) * (m : Int) - 1) *
            ((m : Int) * (m : Int) * ((a.den : Int) * (a.den : Int)) * ((b.den : Int) * (b.den : Int))) :=
          Int.mul_pos (Int.mul_pos (Int.mul_pos hba hba_sum) hm2)
            (Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.natCast_pos.mpr hm_pos) (Int.natCast_pos.mpr hm_pos))
              (Int.mul_pos (den_pos_int a) (den_pos_int a)))
              (Int.mul_pos (den_pos_int b) (den_pos_int b)))
        apply Int.sub_pos.mp
        refine Eq.subst (motive := fun x => 0 < x) ?_ hprod_pos
        grind
      exact Int.lt_irrefl _ (qLt_of_qLt_of_qLe hlt_strict hle_final)
  · -- Part 3: Central symmetry halves
    intro k hk
    have hsq_conv : IsConvex unitSquare := by
      intro p q ⟨hp1, hp2, hp3, hp4⟩ ⟨hq1, hq2, hq3, hq4⟩ t ht0 ht1
      exact ⟨qLe_conv_lower hp1 hq1 ht0 ht1, qLe_conv_upper hp2 hq2 ht0 ht1,
             qLe_conv_lower hp3 hq3 ht0 ht1, qLe_conv_upper hp4 hq4 ht0 ht1⟩
    refine ⟨?_, ?_, ?_⟩
    · -- halfPos k is convex
      intro p q ⟨hpS, hpH⟩ ⟨hqS, hqH⟩ t ht0 ht1
      refine ⟨hsq_conv p q hpS hqS t ht0 ht1, ?_⟩
      have hlin : qEq
          (qAdd (qMul (qSub (qOfInt 1) t) (qAdd p.1 (qMul (qOfInt k) p.2)))
                (qMul t (qAdd q.1 (qMul (qOfInt k) q.2))))
          (qAdd (qAdd (qMul (qSub (qOfInt 1) t) p.1) (qMul t q.1))
                (qMul (qOfInt k) (qAdd (qMul (qSub (qOfInt 1) t) p.2) (qMul t q.2)))) := by
        simp only [qEq, qSub, qAdd, qMul, qNeg, qOfInt, Int.natCast_mul]
        grind
      exact qLe_trans (qLe_conv_lower hpH hqH ht0 ht1) (qLe_of_qEq hlin)
    · -- halfNeg k is convex
      intro p q ⟨hpS, hpH⟩ ⟨hqS, hqH⟩ t ht0 ht1
      refine ⟨hsq_conv p q hpS hqS t ht0 ht1, ?_⟩
      have hlin : qEq
          (qAdd (qAdd (qMul (qSub (qOfInt 1) t) p.1) (qMul t q.1))
                (qMul (qOfInt k) (qAdd (qMul (qSub (qOfInt 1) t) p.2) (qMul t q.2))))
          (qAdd (qMul (qSub (qOfInt 1) t) (qAdd p.1 (qMul (qOfInt k) p.2)))
                (qMul t (qAdd q.1 (qMul (qOfInt k) q.2)))) := by
        simp only [qEq, qSub, qAdd, qMul, qNeg, qOfInt, Int.natCast_mul]
        grind
      exact qLe_trans (qLe_of_qEq hlin) (qLe_conv_upper hpH hqH ht0 ht1)
    · -- IsCongruent (halfPos k) (halfNeg k)
      refine ⟨fun p => (qNeg p.1, qNeg p.2), central_inv_isometry, ?_, ?_⟩
      · intro p ⟨⟨hp1, hp2, hp3, hp4⟩, hpH⟩
        refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
        · simp only [qLe, qNeg, qOfInt] at hp2 ⊢; omega
        · simp only [qLe, qNeg, qOfInt] at hp1 ⊢; omega
        · simp only [qLe, qNeg, qOfInt] at hp4 ⊢; omega
        · simp only [qLe, qNeg, qOfInt] at hp3 ⊢; omega
        · simp only [qLe, qAdd, qMul, qNeg, qOfInt, Int.natCast_mul] at hpH ⊢
          grind
      · intro q ⟨⟨hq1, hq2, hq3, hq4⟩, hqH⟩
        refine ⟨(qNeg q.1, qNeg q.2), ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
        · simp only [qLe, qNeg, qOfInt] at hq2 ⊢; omega
        · simp only [qLe, qNeg, qOfInt] at hq1 ⊢; omega
        · simp only [qLe, qNeg, qOfInt] at hq4 ⊢; omega
        · simp only [qLe, qNeg, qOfInt] at hq3 ⊢; omega
        · simp only [qLe, qAdd, qMul, qNeg, qOfInt, Int.natCast_mul] at hqH ⊢
          grind
        · simp only [qEq, qNeg]; grind
        · simp only [qEq, qNeg]; grind
  · -- Part 4: ¬ IsCongruent (halfPos k1) (halfPos k2) for 1 ≤ k1 < k2
    intro k1 k2 hk1 hk12 ⟨T, hTiso, hTmap, _⟩
    have hk1_pos : k1 > 0 := by omega
    have hk2_pos : k2 > 0 := by omega
    let p0 : QPt := (qOfInt (-1), qOfInt 1)
    let p1 : QPt := (qOfInt 1, qNeg (qOfNatPair 1 k1 hk1_pos))
    have hp0 : halfPos k1 p0 := by
      refine ⟨⟨by simp [p0, qLe, qOfInt], by simp [p0, qLe, qOfInt],
               by simp [p0, qLe, qOfInt], by simp [p0, qLe, qOfInt]⟩, ?_⟩
      simp [p0, qLe, qAdd, qMul, qOfInt]; omega
    have hp1 : halfPos k1 p1 := by
      refine ⟨⟨by simp [p1, qLe, qOfInt], by simp [p1, qLe, qOfInt], ?_, ?_⟩, ?_⟩
      · simp [p1, qLe, qNeg, qOfNatPair, qOfInt]; omega
      · simp [p1, qLe, qNeg, qOfNatPair, qOfInt]
      · simp [p1, qLe, qAdd, qMul, qNeg, qOfNatPair, qOfInt]; omega
    have hTp0 := hTmap p0 hp0
    have hTp1 := hTmap p1 hp1
    have hy_lower : ∀ p : QPt, halfPos k2 p → qLe (qNeg (qOfNatPair 1 k2 hk2_pos)) p.2 := by
      intro p ⟨⟨_, hp2, _, _⟩, hpH⟩
      simp only [qLe, qAdd, qMul, qNeg, qOfNatPair, qOfInt, Int.natCast_mul] at hp2 hpH ⊢
      have hp1d := den_pos_int p.1
      have h1 := Int.mul_le_mul_of_nonneg_right hp2 (den_nonneg_int p.2)
      have h2 : -(p.2.den : Int) ≤ (k2 : Int) * p.2.num := by
        have : (p.1.den : Int) * ((k2 : Int) * p.2.num + (p.2.den : Int)) ≥ 0 := by grind
        exact Classical.byContradiction fun hlt => by
          have hlt' : (k2 : Int) * p.2.num + (p.2.den : Int) < 0 := by omega
          have := Int.mul_neg_of_pos_of_neg hp1d hlt'
          omega
      grind
    have hdx := qLe_sq_of_bounds hTp0.1.1 hTp0.1.2.1 hTp1.1.1 hTp1.1.2.1
    have hdy := qLe_sq_of_bounds (hy_lower (T p0) hTp0) hTp0.1.2.2.2
      (hy_lower (T p1) hTp1) hTp1.1.2.2.2
    have hdist_le : qLe (dist2 (T p0) (T p1))
        (qAdd (qMul (qSub (qOfInt 1) (qOfInt (-1))) (qSub (qOfInt 1) (qOfInt (-1))))
              (qMul (qSub (qOfInt 1) (qNeg (qOfNatPair 1 k2 hk2_pos)))
                    (qSub (qOfInt 1) (qNeg (qOfNatPair 1 k2 hk2_pos))))) :=
      qLe_add_le hdx hdy
    have hle_final := qLe_trans (qLe_of_qEq (hTiso.1 p0 p1).symm) hdist_le
    have hlt_strict : qLt
        (qAdd (qMul (qSub (qOfInt 1) (qOfInt (-1))) (qSub (qOfInt 1) (qOfInt (-1))))
              (qMul (qSub (qOfInt 1) (qNeg (qOfNatPair 1 k2 hk2_pos)))
                    (qSub (qOfInt 1) (qNeg (qOfNatPair 1 k2 hk2_pos)))))
        (dist2 p0 p1) := by
      simp only [qLt, dist2, p0, p1, qSub, qAdd, qNeg, qMul, qOfNatPair, qOfInt, Int.natCast_mul]
      have hk1' : (1 : Int) ≤ (k1 : Int) := by omega
      have hk12' : (k1 : Int) < (k2 : Int) := by omega
      have hdiff : (0 : Int) < (k2 : Int) - (k1 : Int) := by omega
      have hsum : (0 : Int) < 2 * ((k1 : Int) * (k2 : Int)) + (k1 : Int) + (k2 : Int) := by
        have := Int.mul_pos (by omega : (0 : Int) < (k1 : Int)) (by omega : (0 : Int) < (k2 : Int))
        omega
      have hprod := Int.mul_pos hdiff hsum
      grind
    exact Int.lt_irrefl _ (qLt_of_qLt_of_qLe hlt_strict hle_final)
