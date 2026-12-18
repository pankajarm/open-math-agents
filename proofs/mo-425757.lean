import OMAStatements.S_mo_425757

open OMA.S_mo_425757

namespace OMA.P_mo_425757

/-! ### Group laws and length/descent lemmas for `W2` -/

private lemma mulW2_assoc (u v w : W2) : mulW2 (mulW2 u v) w = mulW2 u (mulW2 v w) := by
  rcases u with ⟨bu, au, bu'⟩
  rcases v with ⟨bv, av, bv'⟩
  rcases w with ⟨bw, aw, bw'⟩
  cases bu <;> cases bv <;> cases bw <;> simp only [mulW2, Prod.mk.injEq, true_and] <;> omega

private lemma mulW2_one_left (u : W2) : mulW2 (piW2 0 0) u = u := by
  rcases u with ⟨b, a, c⟩
  cases b <;> simp only [mulW2, piW2, Int.zero_add]

private lemma mulW2_one_right (u : W2) : mulW2 u (piW2 0 0) = u := by
  rcases u with ⟨b, a, c⟩
  cases b <;> simp only [mulW2, piW2, Int.add_zero]

private lemma mulW2_inv_left (u : W2) : mulW2 (invW2 u) u = piW2 0 0 := by
  rcases u with ⟨b, a, c⟩
  cases b <;> simp only [mulW2, invW2, piW2, Prod.mk.injEq, true_and] <;> omega

private lemma mulW2_inv_right (u : W2) : mulW2 u (invW2 u) = piW2 0 0 := by
  rcases u with ⟨b, a, c⟩
  cases b <;> simp only [mulW2, invW2, piW2, Prod.mk.injEq, true_and] <;> omega

private lemma mulW2_s1_s1 (u : W2) : mulW2 s1W2 (mulW2 s1W2 u) = u := by
  rcases u with ⟨b, a, c⟩
  cases b <;> simp only [mulW2, s1W2, Prod.mk.injEq, true_and] <;> omega

private lemma mulW2_s0_s0 (u : W2) : mulW2 s0W2 (mulW2 s0W2 u) = u := by
  rcases u with ⟨b, a, c⟩
  cases b <;> simp only [mulW2, s0W2, Prod.mk.injEq, true_and] <;> omega

private lemma invW2_mulW2 (u v : W2) : invW2 (mulW2 u v) = mulW2 (invW2 v) (invW2 u) := by
  rcases u with ⟨bu, au, bu'⟩
  rcases v with ⟨bv, av, bv'⟩
  cases bu <;> cases bv <;> simp only [mulW2, invW2, Prod.mk.injEq, true_and] <;> omega

private lemma detValW2_mul (u v : W2) : detValW2 (mulW2 u v) = detValW2 u + detValW2 v := by
  rcases u with ⟨bu, au, bu'⟩
  rcases v with ⟨bv, av, bv'⟩
  cases bu <;> cases bv <;> simp only [mulW2, detValW2] <;> omega

private lemma detValW2_inv (u : W2) : detValW2 (invW2 u) = -detValW2 u := by
  rcases u with ⟨b, a, c⟩
  cases b <;> simp only [invW2, detValW2] <;> omega

private lemma lenW2_inv (u : W2) : lenW2 (invW2 u) = lenW2 u := by
  rcases u with ⟨b, a, c⟩
  cases b <;> simp only [invW2, lenW2] <;> omega

private lemma lenW2_s1_step (u : W2) :
    lenW2 (mulW2 s1W2 u) = lenW2 u + 1 ∨ lenW2 (mulW2 s1W2 u) + 1 = lenW2 u := by
  rcases u with ⟨b, a, c⟩
  cases b <;> simp only [mulW2, s1W2, lenW2] <;> omega

private lemma lenW2_s0_step (u : W2) :
    lenW2 (mulW2 s0W2 u) = lenW2 u + 1 ∨ lenW2 (mulW2 s0W2 u) + 1 = lenW2 u := by
  rcases u with ⟨b, a, c⟩
  cases b <;> simp only [mulW2, s0W2, lenW2] <;> omega

private lemma lenW2_pos_descent (u : W2) (h : lenW2 u ≠ 0) :
    lenW2 (mulW2 s1W2 u) < lenW2 u ∨ lenW2 (mulW2 s0W2 u) < lenW2 u := by
  rcases u with ⟨b, a, c⟩
  cases b <;> simp only [mulW2, s1W2, s0W2, lenW2] at h ⊢ <;> omega

private lemma lenW2_zero_mul (w u : W2) (hw : lenW2 w = 0) : lenW2 (mulW2 w u) = lenW2 u := by
  rcases w with ⟨bw, aw, cw⟩
  rcases u with ⟨bu, au, cu⟩
  cases bw <;> cases bu <;> simp only [mulW2, lenW2] at hw ⊢ <;> omega

private lemma lenW2_zero_conj_s1 (w : W2) (hw : lenW2 w = 0) :
    (w.1 = false ∧ mulW2 w s1W2 = mulW2 s1W2 w) ∨
    (w.1 = true ∧ mulW2 w s1W2 = mulW2 s0W2 w) := by
  rcases w with ⟨bw, aw, cw⟩
  cases bw <;> simp only [mulW2, s1W2, s0W2, lenW2, Prod.mk.injEq, true_and] at hw ⊢
  · left; exact ⟨by omega, by omega⟩
  · right; exact ⟨by omega, by omega⟩

private lemma lenW2_zero_conj_s0 (w : W2) (hw : lenW2 w = 0) :
    (w.1 = false ∧ mulW2 w s0W2 = mulW2 s0W2 w) ∨
    (w.1 = true ∧ mulW2 w s0W2 = mulW2 s1W2 w) := by
  rcases w with ⟨bw, aw, cw⟩
  cases bw <;> simp only [mulW2, s1W2, s0W2, lenW2, Prod.mk.injEq, true_and] at hw ⊢
  · left; exact ⟨by omega, by omega⟩
  · right; exact ⟨by omega, by omega⟩

/-! ### `heckeEval` linearity and `heckeMulS1` / `heckeMulS0` explicit formulas -/

private lemma heckeEval_nil {R : Type} [CommRing R] (u : W2) :
    heckeEval ([] : List (W2 × R)) u = 0 := rfl

private lemma heckeEval_cons {R : Type} [CommRing R] (wc : W2 × R) (h : List (W2 × R)) (u : W2) :
    heckeEval (wc :: h) u = (if u = wc.1 then wc.2 else 0) + heckeEval h u := rfl

private lemma heckeEval_append {R : Type} [CommRing R] (h1 h2 : List (W2 × R)) (u : W2) :
    heckeEval (h1 ++ h2) u = heckeEval h1 u + heckeEval h2 u := by
  induction h1 with
  | nil => simp [heckeEval]
  | cons wc tl ih => simp only [List.cons_append, heckeEval_cons, ih, add_assoc]

private lemma heckeEval_scale {R : Type} [CommRing R] (c : R) (h : List (W2 × R)) (u : W2) :
    heckeEval (h.map (fun wc => (wc.1, c * wc.2))) u = c * heckeEval h u := by
  induction h with
  | nil => simp [heckeEval]
  | cons wc tl ih =>
    simp only [List.map_cons, heckeEval_cons, ih, mul_add]
    split <;> simp

private lemma heckeEval_shift {R : Type} [CommRing R] (w : W2) (h : List (W2 × R)) (u : W2) :
    heckeEval (h.map (fun wc => (mulW2 w wc.1, wc.2))) u = heckeEval h (mulW2 (invW2 w) u) := by
  induction h with
  | nil => rfl
  | cons wc tl ih =>
    simp only [List.map_cons, heckeEval_cons, ih]
    have hiff : u = mulW2 w wc.1 ↔ mulW2 (invW2 w) u = wc.1 := by
      constructor
      · intro h; rw [h, ← mulW2_assoc, mulW2_inv_left, mulW2_one_left]
      · intro h; rw [← h, ← mulW2_assoc, mulW2_inv_right, mulW2_one_left]
    by_cases h1 : u = mulW2 w wc.1
    · rw [if_pos h1, if_pos (hiff.mp h1)]
    · rw [if_neg h1, if_neg (fun h2 => h1 (hiff.mpr h2))]

private lemma heckeEval_mulS1 {R : Type} [CommRing R] (q : R) (h : List (W2 × R)) (u : W2) :
    heckeEval (heckeMulS1 q h) u =
      if lenW2 (mulW2 s1W2 u) < lenW2 u then
        heckeEval h (mulW2 s1W2 u) + (q - 1) * heckeEval h u
      else
        q * heckeEval h (mulW2 s1W2 u) := by
  induction h with
  | nil =>
    simp only [heckeMulS1, List.flatMap_nil, heckeEval_nil, mul_zero, add_zero, ite_self]
  | cons wc tl ih =>
    unfold heckeMulS1 at ih ⊢
    rw [List.flatMap_cons, heckeEval_append, ih]
    have hstep := lenW2_s1_step wc.1
    have hinv : mulW2 s1W2 (mulW2 s1W2 wc.1) = wc.1 := mulW2_s1_s1 wc.1
    by_cases hwc : lenW2 (mulW2 s1W2 wc.1) < lenW2 wc.1
    · rw [if_pos hwc]
      simp only [heckeEval_cons, heckeEval_nil, add_zero]
      by_cases hu : lenW2 (mulW2 s1W2 u) < lenW2 u
      · rw [if_pos hu, if_pos hu]
        by_cases h1 : u = wc.1
        · subst h1
          have hne : mulW2 s1W2 wc.1 ≠ wc.1 := fun heq => by rw [heq] at hwc; omega
          rw [if_pos rfl, if_neg hne.symm, if_neg hne, if_pos rfl]
          have hcomm : wc.2 * (q - 1) = (q - 1) * wc.2 := mul_comm _ _
          rw [hcomm, mul_add, zero_add, add_zero]
          rw [add_comm ((q - 1) * wc.2), add_assoc, add_comm (heckeEval tl (mulW2 s1W2 wc.1))]
          rw [add_comm ((q - 1) * heckeEval tl wc.1), ← add_assoc,
            add_comm ((q - 1) * wc.2 + (q - 1) * heckeEval tl wc.1), ← add_assoc]
        · by_cases h2 : u = mulW2 s1W2 wc.1
          · subst h2
            rw [hinv] at hu
            omega
          · have h3 : mulW2 s1W2 u ≠ wc.1 := fun heq => h2 (by rw [← heq, mulW2_s1_s1])
            rw [if_neg h1, if_neg h2, if_neg h3, if_neg h1]
            simp only [zero_add, add_zero]
      · rw [if_neg hu, if_neg hu]
        by_cases h1 : u = wc.1
        · subst h1; exact absurd hwc hu
        · by_cases h2 : u = mulW2 s1W2 wc.1
          · subst h2
            rw [if_neg h1, if_pos rfl, hinv, if_pos rfl, zero_add, mul_add, mul_comm q wc.2]
          · have h3 : mulW2 s1W2 u ≠ wc.1 := fun heq => h2 (by rw [← heq, mulW2_s1_s1])
            rw [if_neg h1, if_neg h2, if_neg h3]
            simp only [zero_add, add_zero]
    · rw [if_neg hwc]
      simp only [heckeEval_cons, heckeEval_nil, add_zero]
      by_cases hu : lenW2 (mulW2 s1W2 u) < lenW2 u
      · rw [if_pos hu, if_pos hu]
        by_cases h1 : u = mulW2 s1W2 wc.1
        · subst h1
          have hne : mulW2 s1W2 wc.1 ≠ wc.1 := fun heq => by
            rw [heq] at hstep; omega
          rw [if_pos rfl, hinv, if_pos rfl, if_neg hne, zero_add, add_assoc]
        · have h2 : mulW2 s1W2 u ≠ wc.1 := fun heq => h1 (by rw [← heq, mulW2_s1_s1])
          have h3 : u ≠ wc.1 := fun heq => by subst heq; exact hwc hu
          rw [if_neg h1, if_neg h2, if_neg h3]
          simp only [zero_add]
      · rw [if_neg hu, if_neg hu]
        by_cases h1 : u = mulW2 s1W2 wc.1
        · subst h1
          rw [hinv] at hu
          rcases hstep with hs | hs
          · omega
          · omega
        · have h2 : mulW2 s1W2 u ≠ wc.1 := fun heq => h1 (by rw [← heq, mulW2_s1_s1])
          rw [if_neg h1, if_neg h2]
          simp only [zero_add]

private lemma heckeEval_mulS0 {R : Type} [CommRing R] (q : R) (h : List (W2 × R)) (u : W2) :
    heckeEval (heckeMulS0 q h) u =
      if lenW2 (mulW2 s0W2 u) < lenW2 u then
        heckeEval h (mulW2 s0W2 u) + (q - 1) * heckeEval h u
      else
        q * heckeEval h (mulW2 s0W2 u) := by
  induction h with
  | nil =>
    simp only [heckeMulS0, List.flatMap_nil, heckeEval_nil, mul_zero, add_zero, ite_self]
  | cons wc tl ih =>
    unfold heckeMulS0 at ih ⊢
    rw [List.flatMap_cons, heckeEval_append, ih]
    have hstep := lenW2_s0_step wc.1
    have hinv : mulW2 s0W2 (mulW2 s0W2 wc.1) = wc.1 := mulW2_s0_s0 wc.1
    by_cases hwc : lenW2 (mulW2 s0W2 wc.1) < lenW2 wc.1
    · rw [if_pos hwc]
      simp only [heckeEval_cons, heckeEval_nil, add_zero]
      by_cases hu : lenW2 (mulW2 s0W2 u) < lenW2 u
      · rw [if_pos hu, if_pos hu]
        by_cases h1 : u = wc.1
        · subst h1
          have hne : mulW2 s0W2 wc.1 ≠ wc.1 := fun heq => by rw [heq] at hwc; omega
          rw [if_pos rfl, if_neg hne.symm, if_neg hne, if_pos rfl]
          have hcomm : wc.2 * (q - 1) = (q - 1) * wc.2 := mul_comm _ _
          rw [hcomm, mul_add, zero_add, add_zero]
          rw [add_comm ((q - 1) * wc.2), add_assoc, add_comm (heckeEval tl (mulW2 s0W2 wc.1))]
          rw [add_comm ((q - 1) * heckeEval tl wc.1), ← add_assoc,
            add_comm ((q - 1) * wc.2 + (q - 1) * heckeEval tl wc.1), ← add_assoc]
        · by_cases h2 : u = mulW2 s0W2 wc.1
          · subst h2
            rw [hinv] at hu
            omega
          · have h3 : mulW2 s0W2 u ≠ wc.1 := fun heq => h2 (by rw [← heq, mulW2_s0_s0])
            rw [if_neg h1, if_neg h2, if_neg h3, if_neg h1]
            simp only [zero_add, add_zero]
      · rw [if_neg hu, if_neg hu]
        by_cases h1 : u = wc.1
        · subst h1; exact absurd hwc hu
        · by_cases h2 : u = mulW2 s0W2 wc.1
          · subst h2
            rw [if_neg h1, if_pos rfl, hinv, if_pos rfl, zero_add, mul_add, mul_comm q wc.2]
          · have h3 : mulW2 s0W2 u ≠ wc.1 := fun heq => h2 (by rw [← heq, mulW2_s0_s0])
            rw [if_neg h1, if_neg h2, if_neg h3]
            simp only [zero_add, add_zero]
    · rw [if_neg hwc]
      simp only [heckeEval_cons, heckeEval_nil, add_zero]
      by_cases hu : lenW2 (mulW2 s0W2 u) < lenW2 u
      · rw [if_pos hu, if_pos hu]
        by_cases h1 : u = mulW2 s0W2 wc.1
        · subst h1
          have hne : mulW2 s0W2 wc.1 ≠ wc.1 := fun heq => by
            rw [heq] at hstep; omega
          rw [if_pos rfl, hinv, if_pos rfl, if_neg hne, zero_add, add_assoc]
        · have h2 : mulW2 s0W2 u ≠ wc.1 := fun heq => h1 (by rw [← heq, mulW2_s0_s0])
          have h3 : u ≠ wc.1 := fun heq => by subst heq; exact hwc hu
          rw [if_neg h1, if_neg h2, if_neg h3]
          simp only [zero_add]
      · rw [if_neg hu, if_neg hu]
        by_cases h1 : u = mulW2 s0W2 wc.1
        · subst h1
          rw [hinv] at hu
          rcases hstep with hs | hs
          · omega
          · omega
        · have h2 : mulW2 s0W2 u ≠ wc.1 := fun heq => h1 (by rw [← heq, mulW2_s0_s0])
          rw [if_neg h1, if_neg h2]
          simp only [zero_add]

/-! ### Congruence & linearity of `heckeMulBasis` and `heckeMul` -/

private lemma heckeEval_mulBasis_congr {R : Type} [CommRing R] (q : R) (w : W2)
    {h1 h2 : List (W2 × R)} (heq : heckeEval h1 = heckeEval h2) :
    heckeEval (heckeMulBasis q w h1) = heckeEval (heckeMulBasis q w h2) := by
  funext u
  unfold heckeMulBasis
  split
  · rw [heckeEval_shift, heckeEval_shift, heq]
  · split
    · rw [heckeEval_mulS1, heckeEval_mulS1, heckeEval_mulBasis_congr q (mulW2 s1W2 w) heq]
    · split
      · rw [heckeEval_mulS0, heckeEval_mulS0, heckeEval_mulBasis_congr q (mulW2 s0W2 w) heq]
      · exact congrFun heq u
termination_by lenW2 w

private lemma heckeEval_mul_congr_right {R : Type} [CommRing R] (q : R)
    (h : List (W2 × R)) {h1 h2 : List (W2 × R)} (heq : heckeEval h1 = heckeEval h2) :
    heckeEval (heckeMul q h h1) = heckeEval (heckeMul q h h2) := by
  induction h with
  | nil => rfl
  | cons wc tl ih =>
    funext u
    unfold heckeMul at ih ⊢
    rw [List.flatMap_cons, List.flatMap_cons, heckeEval_append, heckeEval_append,
      heckeEval_scale, heckeEval_scale, heckeEval_mulBasis_congr q wc.1 heq, congrFun ih u]

private lemma heckeEval_mulBasis_append {R : Type} [CommRing R] (q : R) (w : W2)
    (h1 h2 : List (W2 × R)) (u : W2) :
    heckeEval (heckeMulBasis q w (h1 ++ h2)) u =
      heckeEval (heckeMulBasis q w h1) u + heckeEval (heckeMulBasis q w h2) u := by
  unfold heckeMulBasis
  split
  · rw [heckeEval_shift, heckeEval_shift, heckeEval_shift, heckeEval_append]
  · split
    · rw [heckeEval_mulS1, heckeEval_mulS1, heckeEval_mulS1,
        heckeEval_mulBasis_append q (mulW2 s1W2 w) h1 h2,
        heckeEval_mulBasis_append q (mulW2 s1W2 w) h1 h2]
      split
      · rw [mul_add, add_assoc, add_assoc, ← add_assoc (heckeEval (heckeMulBasis q (mulW2 s1W2 w) h2) (mulW2 s1W2 u)),
          add_comm (heckeEval (heckeMulBasis q (mulW2 s1W2 w) h2) (mulW2 s1W2 u)),
          add_assoc]
      · rw [mul_add]
    · split
      · rw [heckeEval_mulS0, heckeEval_mulS0, heckeEval_mulS0,
          heckeEval_mulBasis_append q (mulW2 s0W2 w) h1 h2,
          heckeEval_mulBasis_append q (mulW2 s0W2 w) h1 h2]
        split
        · rw [mul_add, add_assoc, add_assoc, ← add_assoc (heckeEval (heckeMulBasis q (mulW2 s0W2 w) h2) (mulW2 s0W2 u)),
            add_comm (heckeEval (heckeMulBasis q (mulW2 s0W2 w) h2) (mulW2 s0W2 u)),
            add_assoc]
        · rw [mul_add]
      · exact heckeEval_append h1 h2 u
termination_by lenW2 w

private lemma heckeEval_mulBasis_scale {R : Type} [CommRing R] (q : R) (w : W2) (c : R)
    (h : List (W2 × R)) (u : W2) :
    heckeEval (heckeMulBasis q w (h.map (fun wc => (wc.1, c * wc.2)))) u =
      c * heckeEval (heckeMulBasis q w h) u := by
  unfold heckeMulBasis
  split
  · rw [heckeEval_shift, heckeEval_shift, heckeEval_scale]
  · split
    · rw [heckeEval_mulS1, heckeEval_mulS1,
        heckeEval_mulBasis_scale q (mulW2 s1W2 w) c h,
        heckeEval_mulBasis_scale q (mulW2 s1W2 w) c h]
      split
      · rw [mul_add, ← mul_assoc (q - 1) c, mul_comm (q - 1) c, mul_assoc]
      · rw [← mul_assoc q c, mul_comm q c, mul_assoc]
    · split
      · rw [heckeEval_mulS0, heckeEval_mulS0,
          heckeEval_mulBasis_scale q (mulW2 s0W2 w) c h,
          heckeEval_mulBasis_scale q (mulW2 s0W2 w) c h]
        split
        · rw [mul_add, ← mul_assoc (q - 1) c, mul_comm (q - 1) c, mul_assoc]
        · rw [← mul_assoc q c, mul_comm q c, mul_assoc]
      · exact heckeEval_scale c h u
termination_by lenW2 w

private lemma heckeEval_mul_singleton {R : Type} [CommRing R] (q : R) (w : W2) (c : R)
    (h : List (W2 × R)) (u : W2) :
    heckeEval (heckeMul q [(w, c)] h) u = c * heckeEval (heckeMulBasis q w h) u := by
  unfold heckeMul
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, heckeEval_scale]

private lemma heckeEval_mul_one_left {R : Type} [CommRing R] (q : R) (h : List (W2 × R)) :
    heckeEval (heckeMul q [(piW2 0 0, 1)] h) = heckeEval h := by
  funext u
  rw [heckeEval_mul_singleton, one_mul]
  unfold heckeMulBasis
  have h0 : lenW2 (piW2 0 0) = 0 := rfl
  rw [if_pos h0, heckeEval_shift]
  have hinv : invW2 (piW2 0 0) = piW2 0 0 := rfl
  rw [hinv, mulW2_one_left]

private lemma heckeEval_mul_one_right {R : Type} [CommRing R] (q : R) (w : W2) :
    heckeEval (heckeMulBasis q w [(piW2 0 0, 1)]) = heckeEval [(w, 1)] := by
  funext u
  unfold heckeMulBasis
  split
  · rw [heckeEval_shift]
    simp only [heckeEval_cons, heckeEval_nil, add_zero]
    have hiff : mulW2 (invW2 w) u = piW2 0 0 ↔ u = w := by
      constructor
      · intro h
        have h2 := congrArg (mulW2 w) h
        rw [← mulW2_assoc, mulW2_inv_right, mulW2_one_left, mulW2_one_right] at h2
        exact h2
      · intro h; subst h; exact mulW2_inv_left u
    by_cases h1 : u = w
    · rw [if_pos h1, if_pos (hiff.mpr h1)]
    · rw [if_neg h1, if_neg (fun h2 => h1 (hiff.mp h2))]
  · rename_i hne0
    split
    · rename_i hs1
      rw [heckeEval_mulS1, heckeEval_mul_one_right q (mulW2 s1W2 w)]
      simp only [heckeEval_cons, heckeEval_nil, add_zero]
      by_cases hu : lenW2 (mulW2 s1W2 u) < lenW2 u
      · rw [if_pos hu]
        by_cases h1 : u = w
        · subst h1
          have hne : u ≠ mulW2 s1W2 u := fun heq => by rw [← heq] at hs1; omega
          rw [if_pos rfl, if_pos rfl, if_neg hne, mul_zero, add_zero]
        · have h2 : mulW2 s1W2 u ≠ mulW2 s1W2 w := fun heq => h1 (by
            have := congrArg (mulW2 s1W2) heq; rwa [mulW2_s1_s1, mulW2_s1_s1] at this)
          have h3 : u ≠ mulW2 s1W2 w := fun heq => by
            subst heq
            rw [mulW2_s1_s1] at hu
            omega
          rw [if_neg h1, if_neg h2, if_neg h3, mul_zero, add_zero]
      · rw [if_neg hu]
        have h1 : u ≠ w := fun heq => by subst heq; exact hu hs1
        have h2 : mulW2 s1W2 u ≠ mulW2 s1W2 w := fun heq => h1 (by
          have := congrArg (mulW2 s1W2) heq; rwa [mulW2_s1_s1, mulW2_s1_s1] at this)
        rw [if_neg h1, if_neg h2, mul_zero]
    · rename_i hns1
      split
      · rename_i hs0
        rw [heckeEval_mulS0, heckeEval_mul_one_right q (mulW2 s0W2 w)]
        simp only [heckeEval_cons, heckeEval_nil, add_zero]
        by_cases hu : lenW2 (mulW2 s0W2 u) < lenW2 u
        · rw [if_pos hu]
          by_cases h1 : u = w
          · subst h1
            have hne : u ≠ mulW2 s0W2 u := fun heq => by rw [← heq] at hs0; omega
            rw [if_pos rfl, if_pos rfl, if_neg hne, mul_zero, add_zero]
          · have h2 : mulW2 s0W2 u ≠ mulW2 s0W2 w := fun heq => h1 (by
              have := congrArg (mulW2 s0W2) heq; rwa [mulW2_s0_s0, mulW2_s0_s0] at this)
            have h3 : u ≠ mulW2 s0W2 w := fun heq => by
              subst heq
              rw [mulW2_s0_s0] at hu
              omega
            rw [if_neg h1, if_neg h2, if_neg h3, mul_zero, add_zero]
        · rw [if_neg hu]
          have h1 : u ≠ w := fun heq => by subst heq; exact hu hs0
          have h2 : mulW2 s0W2 u ≠ mulW2 s0W2 w := fun heq => h1 (by
            have := congrArg (mulW2 s0W2) heq; rwa [mulW2_s0_s0, mulW2_s0_s0] at this)
          rw [if_neg h1, if_neg h2, mul_zero]
      · rename_i hns0
        exact absurd (lenW2_pos_descent w hne0) (fun h => h.elim hns1 hns0)
termination_by lenW2 w

/-! ### Left action of `heckeMulS1`, `heckeMulS0`, and length-0 shifts -/

private lemma heckeEval_mulS1_sq {R : Type} [CommRing R] (q : R) (h : List (W2 × R)) (u : W2) :
    heckeEval (heckeMulS1 q (heckeMulS1 q h)) u =
      (q - 1) * heckeEval (heckeMulS1 q h) u + q * heckeEval h u := by
  rw [heckeEval_mulS1, heckeEval_mulS1, heckeEval_mulS1, mulW2_s1_s1]
  have hstep := lenW2_s1_step u
  by_cases hu : lenW2 (mulW2 s1W2 u) < lenW2 u
  · have hu' : ¬ (lenW2 u < lenW2 (mulW2 s1W2 u)) := by omega
    rw [if_pos hu, if_neg hu', add_comm (q * heckeEval h u)]
  · have hu' : lenW2 u < lenW2 (mulW2 s1W2 u) := by rcases hstep with h1 | h1 <;> omega
    rw [if_neg hu, if_pos hu', if_neg hu]
    rw [mul_add, ← mul_assoc q (q - 1), mul_comm q (q - 1), mul_assoc, add_comm]

private lemma heckeEval_mulS0_sq {R : Type} [CommRing R] (q : R) (h : List (W2 × R)) (u : W2) :
    heckeEval (heckeMulS0 q (heckeMulS0 q h)) u =
      (q - 1) * heckeEval (heckeMulS0 q h) u + q * heckeEval h u := by
  rw [heckeEval_mulS0, heckeEval_mulS0, heckeEval_mulS0, mulW2_s0_s0]
  have hstep := lenW2_s0_step u
  by_cases hu : lenW2 (mulW2 s0W2 u) < lenW2 u
  · have hu' : ¬ (lenW2 u < lenW2 (mulW2 s0W2 u)) := by omega
    rw [if_pos hu, if_neg hu', add_comm (q * heckeEval h u)]
  · have hu' : lenW2 u < lenW2 (mulW2 s0W2 u) := by rcases hstep with h1 | h1 <;> omega
    rw [if_neg hu, if_pos hu', if_neg hu]
    rw [mul_add, ← mul_assoc q (q - 1), mul_comm q (q - 1), mul_assoc, add_comm]

private lemma heckeEval_mul_s1_left {R : Type} [CommRing R] (q : R) (h : List (W2 × R)) :
    heckeEval (heckeMulBasis q s1W2 h) = heckeEval (heckeMulS1 q h) := by
  unfold heckeMulBasis
  have h1 : lenW2 s1W2 = 1 := rfl
  have h0 : lenW2 (mulW2 s1W2 s1W2) = 0 := rfl
  rw [if_neg (by omega), dif_pos (by omega)]
  funext u
  rw [heckeEval_mulS1, heckeEval_mulS1]
  have hbase : heckeEval (heckeMulBasis q (mulW2 s1W2 s1W2) h) = heckeEval h := by
    funext v
    unfold heckeMulBasis
    rw [if_pos h0, heckeEval_shift]
    have hinv : invW2 (mulW2 s1W2 s1W2) = piW2 0 0 := rfl
    rw [hinv, mulW2_one_left]
  rw [hbase]

private lemma heckeEval_mul_s0_left {R : Type} [CommRing R] (q : R) (h : List (W2 × R)) :
    heckeEval (heckeMulBasis q s0W2 h) = heckeEval (heckeMulS0 q h) := by
  unfold heckeMulBasis
  have h1 : lenW2 s0W2 = 1 := rfl
  have h0 : lenW2 (mulW2 s0W2 s0W2) = 0 := rfl
  have hns1 : ¬ (lenW2 (mulW2 s1W2 s0W2) < lenW2 s0W2) := by decide
  rw [if_neg (by omega), dif_neg hns1, dif_pos (by omega)]
  funext u
  rw [heckeEval_mulS0, heckeEval_mulS0]
  have hbase : heckeEval (heckeMulBasis q (mulW2 s0W2 s0W2) h) = heckeEval h := by
    funext v
    unfold heckeMulBasis
    rw [if_pos h0, heckeEval_shift]
    have hinv : invW2 (mulW2 s0W2 s0W2) = piW2 0 0 := rfl
    rw [hinv, mulW2_one_left]
  rw [hbase]

/-! ### Part 5: `domLenSum` additivity and `heckeWordProd` / `heckeWordInv` -/

private lemma domLenSum_add (n : Nat) (lam mu : Fin n → Int) :
    domLenSum n (fun i => lam i + mu i) = domLenSum n lam + domLenSum n mu := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [domLenSum]
    rw [ih (fun i => lam i.succ) (fun i => mu i.succ)]
    have hlist : ∀ {m : Nat} (f g : Fin m → Int),
        (List.ofFn (fun i : Fin m => f i + g i)).sum =
          (List.ofFn f).sum + (List.ofFn g).sum := by
      intro m
      induction m with
      | zero => intro _ _; rfl
      | succ m ihm =>
        intro f g
        simp only [List.ofFn_succ, List.sum_cons, ihm (fun i => f i.succ) (fun i => g i.succ)]
        omega
    have heq : (fun i : Fin n => (lam 0 + mu 0) - (lam i.succ + mu i.succ)) =
        fun i : Fin n => (lam 0 - lam i.succ) + (mu 0 - mu i.succ) := by
      funext i; omega
    rw [heq, hlist]
    omega

private lemma pow_mul_pow_inv {A : Type} [Ring A] {om omInv : A}
    (h1 : om * omInv = 1) (m : Nat) : om ^ m * omInv ^ m = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc om omInv, h1, one_mul, ih]

private lemma heckeWord_inv_both {A : Type} [Ring A] (q qInv : A) (gen : Nat → A) (om omInv : A)
    (hq : ∀ x : A, q * x = x * q) (hqInv : ∀ x : A, qInv * x = x * qInv)
    (hqq : q * qInv = 1) (hom1 : om * omInv = 1) (hom2 : omInv * om = 1)
    (hgen : ∀ i : Nat, gen i * gen i = (q - 1) * gen i + q)
    (word : List Nat) (k : Int) :
    heckeWordProd gen om omInv word k * heckeWordInv q qInv gen om omInv word k = 1 ∧
    heckeWordInv q qInv gen om omInv word k * heckeWordProd gen om omInv word k = 1 := by
  have hgen_inv_r : ∀ i : Nat, gen i * (qInv * (gen i - (q - 1))) = 1 := by
    intro i
    have h1 : gen i * (gen i - (q - 1)) = q := by
      rw [mul_sub, hgen i, mul_sub, mul_one, sub_mul, one_mul, ← hq (gen i)]
      rw [sub_eq_add_neg, sub_eq_add_neg,
        add_comm (q * gen i + -gen i) q, add_assoc, add_neg_cancel, add_zero]
    rw [← mul_assoc, ← hqInv (gen i), mul_assoc, h1, hqInv q, hqq]
  have hgen_inv_l : ∀ i : Nat, (qInv * (gen i - (q - 1))) * gen i = 1 := by
    intro i
    rw [mul_assoc, sub_mul, hgen i, sub_eq_add_neg, add_comm ((q - 1) * gen i) q,
      add_assoc, add_neg_cancel, add_zero, hqInv q, hqq]
  have hfold_mul : ∀ (l : List Nat) (a : A),
      l.foldl (fun acc i => acc * gen i) a = a * l.foldl (fun acc i => acc * gen i) 1 := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons x xs ih =>
      intro a
      simp only [List.foldl_cons, one_mul]
      rw [ih (a * gen x), ih (gen x), mul_assoc]
  have hfold_inv_mul : ∀ (l : List Nat) (a : A),
      l.foldl (fun acc i => acc * (qInv * (gen i - (q - 1)))) a =
        a * l.foldl (fun acc i => acc * (qInv * (gen i - (q - 1)))) 1 := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons x xs ih =>
      intro a
      simp only [List.foldl_cons, one_mul]
      rw [ih (a * _), ih (qInv * (gen x - (q - 1))), mul_assoc]
  have hword_r : ∀ l : List Nat,
      l.foldl (fun acc i => acc * gen i) 1 *
        l.reverse.foldl (fun acc i => acc * (qInv * (gen i - (q - 1)))) 1 = 1 := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons, List.reverse_cons, List.foldl_append, List.foldl_nil, one_mul]
      rw [hfold_mul xs (gen x), mul_assoc, ← mul_assoc (xs.foldl _ 1), ih, one_mul, hgen_inv_r x]
  have hword_l : ∀ l : List Nat,
      l.reverse.foldl (fun acc i => acc * (qInv * (gen i - (q - 1)))) 1 *
        l.foldl (fun acc i => acc * gen i) 1 = 1 := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons, List.reverse_cons, List.foldl_append, List.foldl_nil, one_mul]
      rw [hfold_mul xs (gen x), mul_assoc, ← mul_assoc (qInv * (gen x - (q - 1))), hgen_inv_l x,
        one_mul, ih]
  unfold heckeWordProd heckeWordInv
  cases k with
  | ofNat m =>
    rw [hfold_inv_mul word.reverse (omInv ^ m)]
    constructor
    · rw [mul_assoc, ← mul_assoc (om ^ m) (omInv ^ m), pow_mul_pow_inv hom1 m, one_mul, hword_r]
    · rw [mul_assoc, ← mul_assoc (word.reverse.foldl _ 1), hword_l, one_mul, pow_mul_pow_inv hom2 m]
  | negSucc m =>
    rw [hfold_inv_mul word.reverse (om ^ (m + 1))]
    constructor
    · rw [mul_assoc, ← mul_assoc (omInv ^ (m + 1)) (om ^ (m + 1)), pow_mul_pow_inv hom2 (m + 1),
        one_mul, hword_r]
    · rw [mul_assoc, ← mul_assoc (word.reverse.foldl _ 1), hword_l, one_mul,
        pow_mul_pow_inv hom1 (m + 1)]

/-! ### Associativity of `heckeMul` and Parts 1–4 -/

private lemma heckeEval_mul_append_left {R : Type} [CommRing R] (q : R)
    (h1 h2 h3 : List (W2 × R)) (u : W2) :
    heckeEval (heckeMul q (h1 ++ h2) h3) u =
      heckeEval (heckeMul q h1 h3) u + heckeEval (heckeMul q h2 h3) u := by
  unfold heckeMul
  rw [List.flatMap_append, heckeEval_append]

private lemma heckeEval_mul_cons_left {R : Type} [CommRing R] (q : R)
    (wc : W2 × R) (h1 h2 : List (W2 × R)) (u : W2) :
    heckeEval (heckeMul q (wc :: h1) h2) u =
      wc.2 * heckeEval (heckeMulBasis q wc.1 h2) u + heckeEval (heckeMul q h1 h2) u := by
  unfold heckeMul
  rw [List.flatMap_cons, heckeEval_append, heckeEval_scale]

private lemma heckeEval_mul_congr_left {R : Type} [CommRing R] (q : R)
    {h1 h2 : List (W2 × R)} (heq : heckeEval h1 = heckeEval h2) (h3 : List (W2 × R)) :
    heckeEval (heckeMul q h1 h3) = heckeEval (heckeMul q h2 h3) := by
  -- Express heckeEval (heckeMul q h h3) u as a linear combination of heckeEval h w
  -- Even simpler: prove heckeEval (heckeMul q h h3) u = (h.map (fun wc => wc.2 * heckeEval (heckeMulBasis q wc.1 h3) u)).sum
  -- Wait: for general h1, h2 with same heckeEval, group by unique elements!
  -- Actually, we only need heckeEval_mul_congr_left for Lists whose elements are known, OR prove it generally via List.dedup/Finset!
  -- Let's prove it generally by induction on (h1 ++ h2).map Prod.fst:
  have hsum_eq : ∀ (f : W2 → R) (l1 l2 : List (W2 × R)),
      heckeEval l1 = heckeEval l2 →
      (l1.map (fun wc => wc.2 * f wc.1)).sum = (l2.map (fun wc => wc.2 * f wc.1)).sum := by
    intro f l1 l2 hl
    -- Induct on the length of the list of distinct keys in l1 ++ l2
    have hgen : ∀ (keys : List W2) (a b : List (W2 × R)),
        (∀ wc ∈ a, wc.1 ∈ keys) → (∀ wc ∈ b, wc.1 ∈ keys) →
        heckeEval a = heckeEval b →
        (a.map (fun wc => wc.2 * f wc.1)).sum = (b.map (fun wc => wc.2 * f wc.1)).sum := by
      intro keys
      induction keys with
      | nil =>
        intro a b ha hb _
        cases a with
        | nil =>
          cases b with
          | nil => rfl
          | cons wc _ => exact absurd (hb wc (List.mem_cons_self ..)) (by simp)
        | cons wc _ => exact absurd (ha wc (List.mem_cons_self ..)) (by simp)
      | cons k ks ih =>
        intro a b ha hb hab
        have hsplit : ∀ (l : List (W2 × R)),
            (l.map (fun wc => wc.2 * f wc.1)).sum =
              heckeEval l k * f k +
              ((l.filter (fun wc => wc.1 != k)).map (fun wc => wc.2 * f wc.1)).sum := by
          intro l
          induction l with
          | nil => simp [heckeEval]
          | cons wc tl ihtl =>
            simp only [List.map_cons, List.sum_cons, heckeEval_cons, List.filter_cons]
            by_cases hwk : k = wc.1
            · subst hwk
              simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, ite_true, add_mul, ihtl, add_assoc]
            · have hne : (wc.1 != k) = true := bne_iff_ne.mpr (Ne.symm hwk)
              rw [if_neg hwk, zero_add, hne]
              simp only [ite_true, List.map_cons, List.sum_cons, ihtl]
              rw [add_comm (wc.2 * f wc.1), add_assoc, add_comm (wc.2 * f wc.1)]
        rw [hsplit a, hsplit b, congrFun hab k]
        congr 1
        apply ih (a.filter (fun wc => wc.1 != k)) (b.filter (fun wc => wc.1 != k))
        · intro wc hwc
          rw [List.mem_filter] at hwc
          rcases List.mem_cons.mp (ha wc hwc.1) with rfl | hmem
          · simp at hwc
          · exact hmem
        · intro wc hwc
          rw [List.mem_filter] at hwc
          rcases List.mem_cons.mp (hb wc hwc.1) with rfl | hmem
          · simp at hwc
          · exact hmem
        · funext u
          have hfilt : ∀ (l : List (W2 × R)),
              heckeEval (l.filter (fun wc => wc.1 != k)) u = if u = k then 0 else heckeEval l u := by
            intro l
            induction l with
            | nil => simp [heckeEval]
            | cons wc tl ihtl =>
              simp only [List.filter_cons, heckeEval_cons]
              by_cases hwk : wc.1 = k
              · subst hwk
                simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, ihtl]
                by_cases huk : u = wc.1 <;> simp [huk]
              · have hne : (wc.1 != k) = true := bne_iff_ne.mpr hwk
                rw [hne, if_pos rfl, heckeEval_cons, ihtl]
                by_cases huk : u = k <;> simp [huk, Ne.symm hwk]
          rw [hfilt a, hfilt b, congrFun hab u]
    exact hgen ((l1 ++ l2).map Prod.fst) l1 l2
      (fun wc hwc => List.mem_map_of_mem (List.mem_append_left l2 hwc))
      (fun wc hwc => List.mem_map_of_mem (List.mem_append_right l1 hwc))
      hl
  have hmul_sum : ∀ (l : List (W2 × R)) (u : W2),
      heckeEval (heckeMul q l h3) u = (l.map (fun wc => wc.2 * heckeEval (heckeMulBasis q wc.1 h3) u)).sum := by
    intro l u
    induction l with
    | nil => rfl
    | cons wc tl ih =>
      rw [heckeEval_mul_cons_left, ih, List.map_cons, List.sum_cons]
  funext u
  rw [hmul_sum h1 u, hmul_sum h2 u]
  exact hsum_eq (fun w => heckeEval (heckeMulBasis q w h3) u) h1 h2 heq

private lemma heckeEval_mulBasis_zero_mul {R : Type} [CommRing R] (q : R) (w v : W2)
    (hw : lenW2 w = 0) (h : List (W2 × R)) :
    heckeEval (heckeMulBasis q w (heckeMulBasis q v h)) =
      heckeEval (heckeMulBasis q (mulW2 w v) h) := by
  funext u
  have hlen : lenW2 (mulW2 w v) = lenW2 v := lenW2_zero_mul w v hw
  have hshift_w : ∀ (l : List (W2 × R)),
      heckeEval (heckeMulBasis q w l) u = heckeEval l (mulW2 (invW2 w) u) := by
    intro l
    unfold heckeMulBasis
    rw [if_pos hw, heckeEval_shift]
  rw [hshift_w]
  by_cases hv0 : lenW2 v = 0
  · have hwv0 : lenW2 (mulW2 w v) = 0 := by rw [hlen, hv0]
    unfold heckeMulBasis
    rw [if_pos hv0, if_pos hwv0, heckeEval_shift, heckeEval_shift, invW2_mulW2, mulW2_assoc]
  · rcases lenW2_pos_descent v hv0 with hs1 | hs0
    · -- v has s1 descent
      have hv_step : heckeEval (heckeMulBasis q v h) (mulW2 (invW2 w) u) =
          heckeEval (heckeMulS1 q (heckeMulBasis q (mulW2 s1W2 v) h)) (mulW2 (invW2 w) u) := by
        conv_lhs => unfold heckeMulBasis
        rw [if_neg hv0, dif_pos hs1]
      rw [hv_step, heckeEval_mulS1]
      rcases lenW2_zero_conj_s1 w hw with ⟨_, hconj⟩ | ⟨_, hconj⟩
      · -- w * s1 = s1 * w
        have hdesc : lenW2 (mulW2 s1W2 (mulW2 w v)) < lenW2 (mulW2 w v) := by
          rw [← mulW2_assoc, ← hconj, mulW2_assoc, lenW2_zero_mul w _ hw, hlen]; exact hs1
        have hwv_step : heckeEval (heckeMulBasis q (mulW2 w v) h) u =
            heckeEval (heckeMulS1 q (heckeMulBasis q (mulW2 s1W2 (mulW2 w v)) h)) u := by
          conv_lhs => unfold heckeMulBasis
          rw [if_neg (by rw [hlen]; exact hv0), dif_pos hdesc]
        rw [hwv_step, heckeEval_mulS1]
        have hconj_inv : mulW2 s1W2 (mulW2 (invW2 w) u) = mulW2 (invW2 w) (mulW2 s1W2 u) := by
          have h1 : mulW2 (invW2 w) (mulW2 w s1W2) = mulW2 (invW2 w) (mulW2 s1W2 w) := congrArg (mulW2 (invW2 w)) hconj
          rw [← mulW2_assoc, mulW2_inv_left, mulW2_one_left] at h1
          have h2 := congrArg (fun x => mulW2 x (invW2 w)) h1
          rw [mulW2_assoc, mulW2_assoc, mulW2_inv_right, mulW2_one_right] at h2
          rw [← mulW2_assoc, h2, mulW2_assoc]
        have hlen_u : lenW2 (mulW2 s1W2 (mulW2 (invW2 w) u)) = lenW2 (mulW2 s1W2 u) := by
          rw [hconj_inv, lenW2_zero_mul (invW2 w) _ (by rw [lenW2_inv, hw])]
        have hlen_u2 : lenW2 (mulW2 (invW2 w) u) = lenW2 u :=
          lenW2_zero_mul (invW2 w) u (by rw [lenW2_inv, hw])
        rw [hlen_u, hlen_u2, hconj_inv]
        have hih := heckeEval_mulBasis_zero_mul q w (mulW2 s1W2 v) hw h
        have hmul_eq : mulW2 s1W2 (mulW2 w v) = mulW2 w (mulW2 s1W2 v) := by
          rw [← mulW2_assoc, ← hconj, mulW2_assoc]
        rw [hmul_eq, ← hih]
        have hsw1 : heckeEval (heckeMulBasis q w (heckeMulBasis q (mulW2 s1W2 v) h)) (mulW2 s1W2 u) =
            heckeEval (heckeMulBasis q (mulW2 s1W2 v) h) (mulW2 (invW2 w) (mulW2 s1W2 u)) := by
          conv_lhs => unfold heckeMulBasis
          rw [if_pos hw, heckeEval_shift]
        have hsw2 : heckeEval (heckeMulBasis q w (heckeMulBasis q (mulW2 s1W2 v) h)) u =
            heckeEval (heckeMulBasis q (mulW2 s1W2 v) h) (mulW2 (invW2 w) u) := by
          conv_lhs => unfold heckeMulBasis
          rw [if_pos hw, heckeEval_shift]
        rw [hsw1, hsw2]
      · -- w * s1 = s0 * w
        have hdesc : lenW2 (mulW2 s0W2 (mulW2 w v)) < lenW2 (mulW2 w v) := by
          rw [← mulW2_assoc, ← hconj, mulW2_assoc, lenW2_zero_mul w _ hw, hlen]; exact hs1
        have hndesc : ¬ (lenW2 (mulW2 s1W2 (mulW2 w v)) < lenW2 (mulW2 w v)) := by
          generalize hx : mulW2 w v = x at hdesc ⊢
          rcases x with ⟨b, a, c⟩
          cases b <;> simp only [mulW2, s1W2, s0W2, lenW2] at hdesc ⊢ <;> omega
        have hwv_step : heckeEval (heckeMulBasis q (mulW2 w v) h) u =
            heckeEval (heckeMulS0 q (heckeMulBasis q (mulW2 s0W2 (mulW2 w v)) h)) u := by
          conv_lhs => unfold heckeMulBasis
          rw [if_neg (by rw [hlen]; exact hv0), dif_neg hndesc, dif_pos hdesc]
        rw [hwv_step, heckeEval_mulS0]
        have hconj_inv : mulW2 s1W2 (mulW2 (invW2 w) u) = mulW2 (invW2 w) (mulW2 s0W2 u) := by
          have h1 := congrArg (mulW2 (invW2 w)) hconj
          rw [← mulW2_assoc, mulW2_inv_left, mulW2_one_left] at h1
          have h2 := congrArg (fun x => mulW2 x (invW2 w)) h1
          rw [mulW2_assoc, mulW2_assoc, mulW2_inv_right, mulW2_one_right] at h2
          rw [← mulW2_assoc, h2, mulW2_assoc]
        have hlen_u : lenW2 (mulW2 s1W2 (mulW2 (invW2 w) u)) = lenW2 (mulW2 s0W2 u) := by
          rw [hconj_inv, lenW2_zero_mul (invW2 w) _ (by rw [lenW2_inv, hw])]
        have hlen_u2 : lenW2 (mulW2 (invW2 w) u) = lenW2 u :=
          lenW2_zero_mul (invW2 w) u (by rw [lenW2_inv, hw])
        rw [hlen_u, hlen_u2, hconj_inv]
        have hih := heckeEval_mulBasis_zero_mul q w (mulW2 s1W2 v) hw h
        have hmul_eq : mulW2 s0W2 (mulW2 w v) = mulW2 w (mulW2 s1W2 v) := by
          rw [← mulW2_assoc, ← hconj, mulW2_assoc]
        rw [hmul_eq, ← hih]
        have hsw1 : heckeEval (heckeMulBasis q w (heckeMulBasis q (mulW2 s1W2 v) h)) (mulW2 s0W2 u) =
            heckeEval (heckeMulBasis q (mulW2 s1W2 v) h) (mulW2 (invW2 w) (mulW2 s0W2 u)) := by
          conv_lhs => unfold heckeMulBasis
          rw [if_pos hw, heckeEval_shift]
        have hsw2 : heckeEval (heckeMulBasis q w (heckeMulBasis q (mulW2 s1W2 v) h)) u =
            heckeEval (heckeMulBasis q (mulW2 s1W2 v) h) (mulW2 (invW2 w) u) := by
          conv_lhs => unfold heckeMulBasis
          rw [if_pos hw, heckeEval_shift]
        rw [hsw1, hsw2]
    · -- v has s0 descent
      have hns1 : ¬ (lenW2 (mulW2 s1W2 v) < lenW2 v) := by
        rcases v with ⟨b, a, c⟩
        cases b <;> simp only [mulW2, s1W2, s0W2, lenW2] at hs0 ⊢ <;> omega
      have hv_step : heckeEval (heckeMulBasis q v h) (mulW2 (invW2 w) u) =
          heckeEval (heckeMulS0 q (heckeMulBasis q (mulW2 s0W2 v) h)) (mulW2 (invW2 w) u) := by
        conv_lhs => unfold heckeMulBasis
        rw [if_neg hv0, dif_neg hns1, dif_pos hs0]
      rw [hv_step, heckeEval_mulS0]
      rcases lenW2_zero_conj_s0 w hw with ⟨_, hconj⟩ | ⟨_, hconj⟩
      · -- w * s0 = s0 * w
        have hdesc : lenW2 (mulW2 s0W2 (mulW2 w v)) < lenW2 (mulW2 w v) := by
          rw [← mulW2_assoc, ← hconj, mulW2_assoc, lenW2_zero_mul w _ hw, hlen]; exact hs0
        have hndesc : ¬ (lenW2 (mulW2 s1W2 (mulW2 w v)) < lenW2 (mulW2 w v)) := by
          generalize hx : mulW2 w v = x at hdesc ⊢
          rcases x with ⟨b, a, c⟩
          cases b <;> simp only [mulW2, s1W2, s0W2, lenW2] at hdesc ⊢ <;> omega
        have hwv_step : heckeEval (heckeMulBasis q (mulW2 w v) h) u =
            heckeEval (heckeMulS0 q (heckeMulBasis q (mulW2 s0W2 (mulW2 w v)) h)) u := by
          conv_lhs => unfold heckeMulBasis
          rw [if_neg (by rw [hlen]; exact hv0), dif_neg hndesc, dif_pos hdesc]
        rw [hwv_step, heckeEval_mulS0]
        have hconj_inv : mulW2 s0W2 (mulW2 (invW2 w) u) = mulW2 (invW2 w) (mulW2 s0W2 u) := by
          have h1 := congrArg (mulW2 (invW2 w)) hconj
          rw [← mulW2_assoc, mulW2_inv_left, mulW2_one_left] at h1
          have h2 := congrArg (fun x => mulW2 x (invW2 w)) h1
          rw [mulW2_assoc, mulW2_assoc, mulW2_inv_right, mulW2_one_right] at h2
          rw [← mulW2_assoc, h2, mulW2_assoc]
        have hlen_u : lenW2 (mulW2 s0W2 (mulW2 (invW2 w) u)) = lenW2 (mulW2 s0W2 u) := by
          rw [hconj_inv, lenW2_zero_mul (invW2 w) _ (by rw [lenW2_inv, hw])]
        have hlen_u2 : lenW2 (mulW2 (invW2 w) u) = lenW2 u :=
          lenW2_zero_mul (invW2 w) u (by rw [lenW2_inv, hw])
        rw [hlen_u, hlen_u2, hconj_inv]
        have hih := heckeEval_mulBasis_zero_mul q w (mulW2 s0W2 v) hw h
        have hmul_eq : mulW2 s0W2 (mulW2 w v) = mulW2 w (mulW2 s0W2 v) := by
          rw [← mulW2_assoc, ← hconj, mulW2_assoc]
        rw [hmul_eq, ← hih]
        have hsw1 : heckeEval (heckeMulBasis q w (heckeMulBasis q (mulW2 s0W2 v) h)) (mulW2 s0W2 u) =
            heckeEval (heckeMulBasis q (mulW2 s0W2 v) h) (mulW2 (invW2 w) (mulW2 s0W2 u)) := by
          conv_lhs => unfold heckeMulBasis
          rw [if_pos hw, heckeEval_shift]
        have hsw2 : heckeEval (heckeMulBasis q w (heckeMulBasis q (mulW2 s0W2 v) h)) u =
            heckeEval (heckeMulBasis q (mulW2 s0W2 v) h) (mulW2 (invW2 w) u) := by
          conv_lhs => unfold heckeMulBasis
          rw [if_pos hw, heckeEval_shift]
        rw [hsw1, hsw2]
      · -- w * s0 = s1 * w
        have hdesc : lenW2 (mulW2 s1W2 (mulW2 w v)) < lenW2 (mulW2 w v) := by
          rw [← mulW2_assoc, ← hconj, mulW2_assoc, lenW2_zero_mul w _ hw, hlen]; exact hs0
        have hwv_step : heckeEval (heckeMulBasis q (mulW2 w v) h) u =
            heckeEval (heckeMulS1 q (heckeMulBasis q (mulW2 s1W2 (mulW2 w v)) h)) u := by
          conv_lhs => unfold heckeMulBasis
          rw [if_neg (by rw [hlen]; exact hv0), dif_pos hdesc]
        rw [hwv_step, heckeEval_mulS1]
        have hconj_inv : mulW2 s0W2 (mulW2 (invW2 w) u) = mulW2 (invW2 w) (mulW2 s1W2 u) := by
          have h1 := congrArg (mulW2 (invW2 w)) hconj
          rw [← mulW2_assoc, mulW2_inv_left, mulW2_one_left] at h1
          have h2 := congrArg (fun x => mulW2 x (invW2 w)) h1
          rw [mulW2_assoc, mulW2_assoc, mulW2_inv_right, mulW2_one_right] at h2
          rw [← mulW2_assoc, h2, mulW2_assoc]
        have hlen_u : lenW2 (mulW2 s0W2 (mulW2 (invW2 w) u)) = lenW2 (mulW2 s1W2 u) := by
          rw [hconj_inv, lenW2_zero_mul (invW2 w) _ (by rw [lenW2_inv, hw])]
        have hlen_u2 : lenW2 (mulW2 (invW2 w) u) = lenW2 u :=
          lenW2_zero_mul (invW2 w) u (by rw [lenW2_inv, hw])
        rw [hlen_u, hlen_u2, hconj_inv]
        have hih := heckeEval_mulBasis_zero_mul q w (mulW2 s0W2 v) hw h
        have hmul_eq : mulW2 s1W2 (mulW2 w v) = mulW2 w (mulW2 s0W2 v) := by
          rw [← mulW2_assoc, ← hconj, mulW2_assoc]
        rw [hmul_eq, ← hih]
        have hsw1 : heckeEval (heckeMulBasis q w (heckeMulBasis q (mulW2 s0W2 v) h)) (mulW2 s1W2 u) =
            heckeEval (heckeMulBasis q (mulW2 s0W2 v) h) (mulW2 (invW2 w) (mulW2 s1W2 u)) := by
          conv_lhs => unfold heckeMulBasis
          rw [if_pos hw, heckeEval_shift]
        have hsw2 : heckeEval (heckeMulBasis q w (heckeMulBasis q (mulW2 s0W2 v) h)) u =
            heckeEval (heckeMulBasis q (mulW2 s0W2 v) h) (mulW2 (invW2 w) u) := by
          conv_lhs => unfold heckeMulBasis
          rw [if_pos hw, heckeEval_shift]
        rw [hsw1, hsw2]
termination_by lenW2 v

private lemma heckeEval_mulS1_mulBasis {R : Type} [CommRing R] (q : R) (w : W2)
    (h : List (W2 × R)) :
    heckeEval (heckeMulS1 q (heckeMulBasis q w h)) =
      heckeEval (heckeMul q (heckeMulS1 q [(w, 1)]) h) := by
  funext u
  conv_rhs => unfold heckeMulS1
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, one_mul]
  by_cases hdesc : lenW2 (mulW2 s1W2 w) < lenW2 w
  · rw [if_pos hdesc]
    rw [heckeEval_mul_cons_left, heckeEval_mul_cons_left]
    have hnil : heckeEval (heckeMul q [] h) u = 0 := rfl
    rw [hnil, add_zero]
    have hw_ne0 : lenW2 w ≠ 0 := by omega
    have hw_eq : heckeEval (heckeMulBasis q w h) =
        heckeEval (heckeMulS1 q (heckeMulBasis q (mulW2 s1W2 w) h)) := by
      conv_lhs => unfold heckeMulBasis
      rw [if_neg hw_ne0, dif_pos hdesc]
    rw [heckeEval_mulS1, hw_eq, ← heckeEval_mulS1, heckeEval_mulS1_sq, ← hw_eq]
  · rw [if_neg hdesc, heckeEval_mul_singleton, one_mul]
    have hstep := lenW2_s1_step w
    have hlen_pos : lenW2 (mulW2 s1W2 w) ≠ 0 := by rcases hstep with h1 | h1 <;> omega
    have hdesc' : lenW2 (mulW2 s1W2 (mulW2 s1W2 w)) < lenW2 (mulW2 s1W2 w) := by
      rw [mulW2_s1_s1]; rcases hstep with h1 | h1 <;> omega
    conv_rhs => unfold heckeMulBasis
    rw [if_neg hlen_pos, dif_pos hdesc', mulW2_s1_s1]

private lemma heckeEval_mulS0_mulBasis {R : Type} [CommRing R] (q : R) (w : W2)
    (h : List (W2 × R)) :
    heckeEval (heckeMulS0 q (heckeMulBasis q w h)) =
      heckeEval (heckeMul q (heckeMulS0 q [(w, 1)]) h) := by
  funext u
  conv_rhs => unfold heckeMulS0
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, one_mul]
  by_cases hdesc : lenW2 (mulW2 s0W2 w) < lenW2 w
  · rw [if_pos hdesc]
    rw [heckeEval_mul_cons_left, heckeEval_mul_cons_left]
    have hnil : heckeEval (heckeMul q [] h) u = 0 := rfl
    rw [hnil, add_zero]
    have hw_ne0 : lenW2 w ≠ 0 := by omega
    have hns1 : ¬ (lenW2 (mulW2 s1W2 w) < lenW2 w) := by
      rcases w with ⟨b, a, c⟩
      cases b <;> simp only [mulW2, s1W2, s0W2, lenW2] at hdesc ⊢ <;> omega
    have hw_eq : heckeEval (heckeMulBasis q w h) =
        heckeEval (heckeMulS0 q (heckeMulBasis q (mulW2 s0W2 w) h)) := by
      conv_lhs => unfold heckeMulBasis
      rw [if_neg hw_ne0, dif_neg hns1, dif_pos hdesc]
    rw [heckeEval_mulS0, hw_eq, ← heckeEval_mulS0, heckeEval_mulS0_sq, ← hw_eq]
  · rw [if_neg hdesc, heckeEval_mul_singleton, one_mul]
    have hstep := lenW2_s0_step w
    have hlen_pos : lenW2 (mulW2 s0W2 w) ≠ 0 := by rcases hstep with h1 | h1 <;> omega
    have hdesc' : lenW2 (mulW2 s0W2 (mulW2 s0W2 w)) < lenW2 (mulW2 s0W2 w) := by
      rw [mulW2_s0_s0]; rcases hstep with h1 | h1 <;> omega
    have hns1' : ¬ (lenW2 (mulW2 s1W2 (mulW2 s0W2 w)) < lenW2 (mulW2 s0W2 w)) := by
      generalize hx : mulW2 s0W2 w = x at hdesc' ⊢
      rcases x with ⟨b, a, c⟩
      cases b <;> simp only [mulW2, s1W2, s0W2, lenW2] at hdesc' ⊢ <;> omega
    conv_rhs => unfold heckeMulBasis
    rw [if_neg hlen_pos, dif_neg hns1', dif_pos hdesc', mulW2_s0_s0]

private lemma heckeEval_mulS1_mul {R : Type} [CommRing R] (q : R)
    (h1 h2 : List (W2 × R)) :
    heckeEval (heckeMulS1 q (heckeMul q h1 h2)) =
      heckeEval (heckeMul q (heckeMulS1 q h1) h2) := by
  induction h1 with
  | nil =>
    funext u
    simp only [heckeMul, heckeMulS1, List.flatMap_nil, heckeEval_nil]
  | cons wc tl ih =>
    funext u
    have h1 : heckeEval (heckeMulS1 q (heckeMul q (wc :: tl) h2)) u =
        wc.2 * heckeEval (heckeMulS1 q (heckeMulBasis q wc.1 h2)) u +
        heckeEval (heckeMulS1 q (heckeMul q tl h2)) u := by
      rw [heckeEval_mulS1, heckeEval_mul_cons_left, heckeEval_mul_cons_left,
        heckeEval_mulS1, heckeEval_mulS1]
      split
      · rw [mul_add, mul_add, ← mul_assoc (q - 1) wc.2, mul_comm (q - 1) wc.2, mul_assoc wc.2 (q - 1)]
        rw [add_assoc, add_assoc, ← add_assoc (heckeEval (heckeMul q tl h2) (mulW2 s1W2 u)),
          add_comm (heckeEval (heckeMul q tl h2) (mulW2 s1W2 u)), add_assoc]
      · rw [mul_add, ← mul_assoc q wc.2, mul_comm q wc.2, mul_assoc]
    have h2' : heckeEval (heckeMul q (heckeMulS1 q (wc :: tl)) h2) u =
        wc.2 * heckeEval (heckeMul q (heckeMulS1 q [(wc.1, 1)]) h2) u +
        heckeEval (heckeMul q (heckeMulS1 q tl) h2) u := by
      have hsplit : heckeMulS1 q (wc :: tl) = heckeMulS1 q [wc] ++ heckeMulS1 q tl := by
        unfold heckeMulS1; simp
      rw [hsplit, heckeEval_mul_append_left]
      congr 1
      unfold heckeMulS1
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, one_mul]
      split
      · rw [heckeEval_mul_cons_left, heckeEval_mul_cons_left, heckeEval_mul_cons_left, heckeEval_mul_cons_left]
        have hnil : heckeEval (heckeMul q [] h2) u = 0 := rfl
        rw [hnil, add_zero, add_zero, mul_add, mul_assoc, mul_assoc,
          mul_comm wc.2 (q - 1), mul_comm wc.2 q]
      · rw [heckeEval_mul_singleton, heckeEval_mul_singleton, one_mul]
    rw [h1, h2', heckeEval_mulS1_mulBasis, ih]

private lemma heckeEval_mulS0_mul {R : Type} [CommRing R] (q : R)
    (h1 h2 : List (W2 × R)) :
    heckeEval (heckeMulS0 q (heckeMul q h1 h2)) =
      heckeEval (heckeMul q (heckeMulS0 q h1) h2) := by
  induction h1 with
  | nil =>
    funext u
    simp only [heckeMul, heckeMulS0, List.flatMap_nil, heckeEval_nil]
  | cons wc tl ih =>
    funext u
    have h1 : heckeEval (heckeMulS0 q (heckeMul q (wc :: tl) h2)) u =
        wc.2 * heckeEval (heckeMulS0 q (heckeMulBasis q wc.1 h2)) u +
        heckeEval (heckeMulS0 q (heckeMul q tl h2)) u := by
      rw [heckeEval_mulS0, heckeEval_mul_cons_left, heckeEval_mul_cons_left,
        heckeEval_mulS0, heckeEval_mulS0]
      split
      · rw [mul_add, mul_add, ← mul_assoc (q - 1) wc.2, mul_comm (q - 1) wc.2, mul_assoc wc.2 (q - 1)]
        rw [add_assoc, add_assoc, ← add_assoc (heckeEval (heckeMul q tl h2) (mulW2 s0W2 u)),
          add_comm (heckeEval (heckeMul q tl h2) (mulW2 s0W2 u)), add_assoc]
      · rw [mul_add, ← mul_assoc q wc.2, mul_comm q wc.2, mul_assoc]
    have h2' : heckeEval (heckeMul q (heckeMulS0 q (wc :: tl)) h2) u =
        wc.2 * heckeEval (heckeMul q (heckeMulS0 q [(wc.1, 1)]) h2) u +
        heckeEval (heckeMul q (heckeMulS0 q tl) h2) u := by
      have hsplit : heckeMulS0 q (wc :: tl) = heckeMulS0 q [wc] ++ heckeMulS0 q tl := by
        unfold heckeMulS0; simp
      rw [hsplit, heckeEval_mul_append_left]
      congr 1
      unfold heckeMulS0
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, one_mul]
      split
      · rw [heckeEval_mul_cons_left, heckeEval_mul_cons_left, heckeEval_mul_cons_left, heckeEval_mul_cons_left]
        have hnil : heckeEval (heckeMul q [] h2) u = 0 := rfl
        rw [hnil, add_zero, add_zero, mul_add, mul_assoc, mul_assoc,
          mul_comm wc.2 (q - 1), mul_comm wc.2 q]
      · rw [heckeEval_mul_singleton, heckeEval_mul_singleton, one_mul]
    rw [h1, h2', heckeEval_mulS0_mulBasis, ih]

private lemma heckeEval_mulBasis_mul {R : Type} [CommRing R] (q : R) (w : W2)
    (h1 h2 : List (W2 × R)) :
    heckeEval (heckeMulBasis q w (heckeMul q h1 h2)) =
      heckeEval (heckeMul q (heckeMulBasis q w h1) h2) := by
  by_cases hw0 : lenW2 w = 0
  · induction h1 with
    | nil =>
      funext u
      unfold heckeMulBasis heckeMul
      rw [if_pos hw0, if_pos hw0]
      simp [heckeEval]
    | cons wc tl ih =>
      funext u
      have hL : heckeEval (heckeMulBasis q w (heckeMul q (wc :: tl) h2)) u =
          wc.2 * heckeEval (heckeMulBasis q w (heckeMulBasis q wc.1 h2)) u +
          heckeEval (heckeMulBasis q w (heckeMul q tl h2)) u := by
        unfold heckeMulBasis
        rw [if_pos hw0, if_pos hw0, if_pos hw0, heckeEval_shift, heckeEval_mul_cons_left, heckeEval_shift, heckeEval_shift]
      have hR : heckeEval (heckeMul q (heckeMulBasis q w (wc :: tl)) h2) u =
          wc.2 * heckeEval (heckeMulBasis q (mulW2 w wc.1) h2) u +
          heckeEval (heckeMul q (heckeMulBasis q w tl) h2) u := by
        conv_lhs => rw [show heckeMulBasis q w (wc :: tl) = (wc :: tl).map (fun x => (mulW2 w x.1, x.2)) from by unfold heckeMulBasis; rw [if_pos hw0]]
        rw [List.map_cons, heckeEval_mul_cons_left]
        conv_rhs => rw [show heckeMulBasis q w tl = tl.map (fun x => (mulW2 w x.1, x.2)) from by unfold heckeMulBasis; rw [if_pos hw0]]
      rw [hL, hR, heckeEval_mulBasis_zero_mul q w wc.1 hw0 h2, ih]
  · rcases lenW2_pos_descent w hw0 with hs1 | hs0
    · have hL : heckeMulBasis q w (heckeMul q h1 h2) =
          heckeMulS1 q (heckeMulBasis q (mulW2 s1W2 w) (heckeMul q h1 h2)) := by
        conv_lhs => unfold heckeMulBasis
        rw [if_neg hw0, dif_pos hs1]
      have hR : heckeMulBasis q w h1 =
          heckeMulS1 q (heckeMulBasis q (mulW2 s1W2 w) h1) := by
        conv_lhs => unfold heckeMulBasis
        rw [if_neg hw0, dif_pos hs1]
      rw [hL, hR, ← heckeEval_mulS1_mul]
      funext u
      rw [heckeEval_mulS1, heckeEval_mulS1, heckeEval_mulBasis_mul q (mulW2 s1W2 w) h1 h2]
    · have hns1 : ¬ (lenW2 (mulW2 s1W2 w) < lenW2 w) := by
        rcases w with ⟨b, a, c⟩
        cases b <;> simp only [mulW2, s1W2, s0W2, lenW2] at hs0 ⊢ <;> omega
      have hL : heckeMulBasis q w (heckeMul q h1 h2) =
          heckeMulS0 q (heckeMulBasis q (mulW2 s0W2 w) (heckeMul q h1 h2)) := by
        conv_lhs => unfold heckeMulBasis
        rw [if_neg hw0, dif_neg hns1, dif_pos hs0]
      have hR : heckeMulBasis q w h1 =
          heckeMulS0 q (heckeMulBasis q (mulW2 s0W2 w) h1) := by
        conv_lhs => unfold heckeMulBasis
        rw [if_neg hw0, dif_neg hns1, dif_pos hs0]
      rw [hL, hR, ← heckeEval_mulS0_mul]
      funext u
      rw [heckeEval_mulS0, heckeEval_mulS0, heckeEval_mulBasis_mul q (mulW2 s0W2 w) h1 h2]
termination_by lenW2 w

private lemma heckeEval_mul_assoc {R : Type} [CommRing R] (q : R)
    (h1 h2 h3 : List (W2 × R)) :
    heckeEval (heckeMul q (heckeMul q h1 h2) h3) =
      heckeEval (heckeMul q h1 (heckeMul q h2 h3)) := by
  induction h1 with
  | nil =>
    funext u
    simp only [heckeMul, List.flatMap_nil, heckeEval_nil]
  | cons wc tl ih =>
    funext u
    have hL : heckeEval (heckeMul q (heckeMul q (wc :: tl) h2) h3) u =
        wc.2 * heckeEval (heckeMul q (heckeMulBasis q wc.1 h2) h3) u +
        heckeEval (heckeMul q (heckeMul q tl h2) h3) u := by
      have hsplit : heckeMul q (wc :: tl) h2 =
          (heckeMulBasis q wc.1 h2).map (fun ud => (ud.1, wc.2 * ud.2)) ++ heckeMul q tl h2 := by
        unfold heckeMul; simp
      rw [hsplit, heckeEval_mul_append_left]
      congr 1
      have hsc : ∀ (l : List (W2 × R)),
          heckeEval (heckeMul q (l.map (fun ud => (ud.1, wc.2 * ud.2))) h3) u =
            wc.2 * heckeEval (heckeMul q l h3) u := by
        intro l
        induction l with
        | nil => simp [heckeMul, heckeEval]
        | cons x xs ihx =>
          rw [List.map_cons, heckeEval_mul_cons_left, heckeEval_mul_cons_left, ihx, mul_add, mul_assoc]
      exact hsc (heckeMulBasis q wc.1 h2)
    rw [hL, heckeEval_mul_cons_left, heckeEval_mulBasis_mul, ih]

private lemma heckeEval_mul_one_right_list {R : Type} [CommRing R] (q : R) (h : List (W2 × R)) :
    heckeEval (heckeMul q h [(piW2 0 0, 1)]) = heckeEval h := by
  induction h with
  | nil => rfl
  | cons wc tl ih =>
    funext u
    rw [heckeEval_mul_cons_left, heckeEval_mul_one_right, ih, heckeEval_cons]
    simp only [heckeEval_cons, heckeEval_nil, add_zero]
    split <;> simp

/-! ### Part 1: Quadratic relations, shift conjugation, length additivity -/

private lemma heckeEval_len_add {R : Type} [CommRing R] (q : R) (w1 w2 : W2)
    (hlen : lenW2 (mulW2 w1 w2) = lenW2 w1 + lenW2 w2) :
    heckeEval (heckeMul q [(w1, 1)] [(w2, 1)]) = heckeEval [(mulW2 w1 w2, 1)] := by
  funext u
  rw [heckeEval_mul_singleton, one_mul]
  by_cases hw0 : lenW2 w1 = 0
  · unfold heckeMulBasis
    rw [if_pos hw0, heckeEval_shift]
    simp only [heckeEval_cons, heckeEval_nil, add_zero]
    have hiff : mulW2 (invW2 w1) u = w2 ↔ u = mulW2 w1 w2 := by
      constructor
      · intro h; rw [← h, ← mulW2_assoc, mulW2_inv_right, mulW2_one_left]
      · intro h; rw [h, ← mulW2_assoc, mulW2_inv_left, mulW2_one_left]
    by_cases h1 : u = mulW2 w1 w2
    · rw [if_pos h1, if_pos (hiff.mpr h1)]
    · rw [if_neg h1, if_neg (fun h2 => h1 (hiff.mp h2))]
  · rcases lenW2_pos_descent w1 hw0 with hs1 | hs0
    · have hstep1 : lenW2 (mulW2 s1W2 w1) + 1 = lenW2 w1 := by
        rcases lenW2_s1_step w1 with h | h <;> omega
      have hlen' : lenW2 (mulW2 (mulW2 s1W2 w1) w2) = lenW2 (mulW2 s1W2 w1) + lenW2 w2 := by
        have hstep2 := lenW2_s1_step (mulW2 w1 w2)
        have htri : ∀ a b : W2, lenW2 (mulW2 a b) ≤ lenW2 a + lenW2 b := by
          intro a b
          rcases a with ⟨ba, aa, ca⟩
          rcases b with ⟨bb, ab, cb⟩
          cases ba <;> cases bb <;> simp only [mulW2, lenW2] <;> omega
        have hle := htri (mulW2 s1W2 w1) w2
        rw [mulW2_assoc] at hle ⊢
        rcases hstep2 with h | h <;> omega
      have hdesc_prod : ¬ (lenW2 (mulW2 s1W2 (mulW2 (mulW2 s1W2 w1) w2)) < lenW2 (mulW2 (mulW2 s1W2 w1) w2)) := by
        rw [← mulW2_assoc, mulW2_s1_s1, hlen, hlen']; omega
      have hih := heckeEval_len_add q (mulW2 s1W2 w1) w2 hlen'
      conv_lhs => unfold heckeMulBasis
      rw [if_neg hw0, dif_pos hs1, heckeEval_mulS1]
      have hih_fn : heckeEval (heckeMulBasis q (mulW2 s1W2 w1) [(w2, 1)]) =
          heckeEval [(mulW2 (mulW2 s1W2 w1) w2, 1)] := funext fun v => by
        have := congrFun hih v
        rw [heckeEval_mul_singleton, one_mul] at this
        exact this
      rw [hih_fn, ← heckeEval_mulS1]
      unfold heckeMulS1
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [if_neg hdesc_prod, ← mulW2_assoc, mulW2_s1_s1]
    · have hns1 : ¬ (lenW2 (mulW2 s1W2 w1) < lenW2 w1) := by
        rcases w1 with ⟨b, a, c⟩
        cases b <;> simp only [mulW2, s1W2, s0W2, lenW2] at hs0 ⊢ <;> omega
      have hstep0 : lenW2 (mulW2 s0W2 w1) + 1 = lenW2 w1 := by
        rcases lenW2_s0_step w1 with h | h <;> omega
      have hlen' : lenW2 (mulW2 (mulW2 s0W2 w1) w2) = lenW2 (mulW2 s0W2 w1) + lenW2 w2 := by
        have hstep2 := lenW2_s0_step (mulW2 w1 w2)
        have htri : ∀ a b : W2, lenW2 (mulW2 a b) ≤ lenW2 a + lenW2 b := by
          intro a b
          rcases a with ⟨ba, aa, ca⟩
          rcases b with ⟨bb, ab, cb⟩
          cases ba <;> cases bb <;> simp only [mulW2, lenW2] <;> omega
        have hle := htri (mulW2 s0W2 w1) w2
        rw [mulW2_assoc] at hle ⊢
        rcases hstep2 with h | h <;> omega
      have hdesc_prod : ¬ (lenW2 (mulW2 s0W2 (mulW2 (mulW2 s0W2 w1) w2)) < lenW2 (mulW2 (mulW2 s0W2 w1) w2)) := by
        rw [← mulW2_assoc, mulW2_s0_s0, hlen, hlen']; omega
      have hih := heckeEval_len_add q (mulW2 s0W2 w1) w2 hlen'
      conv_lhs => unfold heckeMulBasis
      rw [if_neg hw0, dif_neg hns1, dif_pos hs0, heckeEval_mulS0]
      have hih_fn : heckeEval (heckeMulBasis q (mulW2 s0W2 w1) [(w2, 1)]) =
          heckeEval [(mulW2 (mulW2 s0W2 w1) w2, 1)] := funext fun v => by
        have := congrFun hih v
        rw [heckeEval_mul_singleton, one_mul] at this
        exact this
      rw [hih_fn, ← heckeEval_mulS0]
      unfold heckeMulS0
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [if_neg hdesc_prod, ← mulW2_assoc, mulW2_s0_s0]
termination_by lenW2 w1

/-! ### Part 2: Inversion, support bounds, and leading coefficient of `invBasis` -/

private lemma heckeEval_s1_inv_right {R : Type} [CommRing R] (q qInv : R) (hqq : q * qInv = 1) :
    heckeEval (heckeMul q [(s1W2, 1)] [(s1W2, qInv), (piW2 0 0, -(qInv * (q - 1)))]) =
      heckeEval [(piW2 0 0, 1)] := by
  funext u
  rw [heckeEval_mul_singleton, one_mul, heckeEval_mul_s1_left, heckeEval_mulS1]
  simp only [heckeEval_cons, heckeEval_nil, add_zero]
  have hlen1 : lenW2 s1W2 = 1 := rfl
  have hlen0 : lenW2 (piW2 0 0) = 0 := rfl
  have hs1_0 : mulW2 s1W2 (piW2 0 0) = s1W2 := rfl
  have hs1_1 : mulW2 s1W2 s1W2 = piW2 0 0 := rfl
  by_cases hu : u = piW2 0 0
  · subst hu
    have hnd : ¬ (lenW2 (mulW2 s1W2 (piW2 0 0)) < lenW2 (piW2 0 0)) := by decide
    rw [if_neg hnd, if_pos rfl, hs1_0, if_pos rfl, if_neg (by decide : s1W2 ≠ piW2 0 0), add_zero, hqq]
  · by_cases hu1 : u = s1W2
    · subst hu1
      have hd : lenW2 (mulW2 s1W2 s1W2) < lenW2 s1W2 := by decide
      rw [if_pos hd, if_neg hu, hs1_1, if_neg (by decide : piW2 0 0 ≠ s1W2), if_pos rfl,
        if_pos rfl, if_neg hu, zero_add, add_zero, mul_comm (q - 1) qInv, neg_add_cancel]
    · have hne1 : mulW2 s1W2 u ≠ s1W2 := fun h => hu (by
        have := congrArg (mulW2 s1W2) h; rwa [mulW2_s1_s1, hs1_1] at this)
      have hne0 : mulW2 s1W2 u ≠ piW2 0 0 := fun h => hu1 (by
        have := congrArg (mulW2 s1W2) h; rwa [mulW2_s1_s1, hs1_0] at this)
      rw [if_neg hu, if_neg hne1, if_neg hne0, if_neg hu1, if_neg hu]
      simp

private lemma heckeEval_s0_inv_right {R : Type} [CommRing R] (q qInv : R) (hqq : q * qInv = 1) :
    heckeEval (heckeMul q [(s0W2, 1)] [(s0W2, qInv), (piW2 0 0, -(qInv * (q - 1)))]) =
      heckeEval [(piW2 0 0, 1)] := by
  funext u
  rw [heckeEval_mul_singleton, one_mul, heckeEval_mul_s0_left, heckeEval_mulS0]
  simp only [heckeEval_cons, heckeEval_nil, add_zero]
  have hs0_0 : mulW2 s0W2 (piW2 0 0) = s0W2 := rfl
  have hs0_1 : mulW2 s0W2 s0W2 = piW2 0 0 := rfl
  by_cases hu : u = piW2 0 0
  · subst hu
    have hnd : ¬ (lenW2 (mulW2 s0W2 (piW2 0 0)) < lenW2 (piW2 0 0)) := by decide
    rw [if_neg hnd, if_pos rfl, hs0_0, if_pos rfl, if_neg (by decide : s0W2 ≠ piW2 0 0), add_zero, hqq]
  · by_cases hu1 : u = s0W2
    · subst hu1
      have hd : lenW2 (mulW2 s0W2 s0W2) < lenW2 s0W2 := by decide
      rw [if_pos hd, if_neg hu, hs0_1, if_neg (by decide : piW2 0 0 ≠ s0W2), if_pos rfl,
        if_pos rfl, if_neg hu, zero_add, add_zero, mul_comm (q - 1) qInv, neg_add_cancel]
    · have hne1 : mulW2 s0W2 u ≠ s0W2 := fun h => hu (by
        have := congrArg (mulW2 s0W2) h; rwa [mulW2_s0_s0, hs0_1] at this)
      have hne0 : mulW2 s0W2 u ≠ piW2 0 0 := fun h => hu1 (by
        have := congrArg (mulW2 s0W2) h; rwa [mulW2_s0_s0, hs0_0] at this)
      rw [if_neg hu, if_neg hne1, if_neg hne0, if_neg hu1, if_neg hu]
      simp

private lemma heckeEval_s1_inv_left {R : Type} [CommRing R] (q qInv : R) (hqq : q * qInv = 1) :
    heckeEval (heckeMul q [(s1W2, qInv), (piW2 0 0, -(qInv * (q - 1)))] [(s1W2, 1)]) =
      heckeEval [(piW2 0 0, 1)] := by
  funext u
  rw [heckeEval_mul_cons_left, heckeEval_mul_singleton, heckeEval_mul_s1_left, heckeEval_mulS1]
  have h1 : heckeEval (heckeMulBasis q (piW2 0 0) [(s1W2, 1)]) u = heckeEval [(s1W2, 1)] u := by
    have := congrFun (heckeEval_mul_one_left q [(s1W2, 1)]) u
    rwa [heckeEval_mul_singleton, one_mul] at this
  rw [h1]
  simp only [heckeEval_cons, heckeEval_nil, add_zero]
  have hs1_0 : mulW2 s1W2 (piW2 0 0) = s1W2 := rfl
  have hs1_1 : mulW2 s1W2 s1W2 = piW2 0 0 := rfl
  by_cases hu : u = piW2 0 0
  · subst hu
    have hnd : ¬ (lenW2 (mulW2 s1W2 (piW2 0 0)) < lenW2 (piW2 0 0)) := by decide
    rw [if_neg hnd, if_pos rfl, hs1_0, if_pos rfl, if_neg (by decide : piW2 0 0 ≠ s1W2),
      mul_zero, add_zero, mul_one, mul_comm qInv q, hqq]
  · by_cases hu1 : u = s1W2
    · subst hu1
      have hd : lenW2 (mulW2 s1W2 s1W2) < lenW2 s1W2 := by decide
      rw [if_pos hd, if_neg hu, hs1_1, if_neg (by decide : piW2 0 0 ≠ s1W2), if_pos rfl,
        zero_add, mul_one, mul_one, add_neg_cancel]
    · have hne1 : mulW2 s1W2 u ≠ s1W2 := fun h => hu (by
        have := congrArg (mulW2 s1W2) h; rwa [mulW2_s1_s1, hs1_1] at this)
      rw [if_neg hu, if_neg hne1, if_neg hu1]
      simp

private lemma heckeEval_s0_inv_left {R : Type} [CommRing R] (q qInv : R) (hqq : q * qInv = 1) :
    heckeEval (heckeMul q [(s0W2, qInv), (piW2 0 0, -(qInv * (q - 1)))] [(s0W2, 1)]) =
      heckeEval [(piW2 0 0, 1)] := by
  funext u
  rw [heckeEval_mul_cons_left, heckeEval_mul_singleton, heckeEval_mul_s0_left, heckeEval_mulS0]
  have h1 : heckeEval (heckeMulBasis q (piW2 0 0) [(s0W2, 1)]) u = heckeEval [(s0W2, 1)] u := by
    have := congrFun (heckeEval_mul_one_left q [(s0W2, 1)]) u
    rwa [heckeEval_mul_singleton, one_mul] at this
  rw [h1]
  simp only [heckeEval_cons, heckeEval_nil, add_zero]
  have hs0_0 : mulW2 s0W2 (piW2 0 0) = s0W2 := rfl
  have hs0_1 : mulW2 s0W2 s0W2 = piW2 0 0 := rfl
  by_cases hu : u = piW2 0 0
  · subst hu
    have hnd : ¬ (lenW2 (mulW2 s0W2 (piW2 0 0)) < lenW2 (piW2 0 0)) := by decide
    rw [if_neg hnd, if_pos rfl, hs0_0, if_pos rfl, if_neg (by decide : piW2 0 0 ≠ s0W2),
      mul_zero, add_zero, mul_one, mul_comm qInv q, hqq]
  · by_cases hu1 : u = s0W2
    · subst hu1
      have hd : lenW2 (mulW2 s0W2 s0W2) < lenW2 s0W2 := by decide
      rw [if_pos hd, if_neg hu, hs0_1, if_neg (by decide : piW2 0 0 ≠ s0W2), if_pos rfl,
        zero_add, mul_one, mul_one, add_neg_cancel]
    · have hne1 : mulW2 s0W2 u ≠ s0W2 := fun h => hu (by
        have := congrArg (mulW2 s0W2) h; rwa [mulW2_s0_s0, hs0_1] at this)
      rw [if_neg hu, if_neg hne1, if_neg hu1]
      simp

private lemma heckeEval_invBasis_both {R : Type} [CommRing R] (q qInv : R) (hqq : q * qInv = 1)
    (w : W2) :
    heckeEval (heckeMul q [(w, 1)] (invBasis q qInv w)) = heckeEval [(piW2 0 0, 1)] ∧
    heckeEval (heckeMul q (invBasis q qInv w) [(w, 1)]) = heckeEval [(piW2 0 0, 1)] := by
  by_cases hw0 : lenW2 w = 0
  · unfold invBasis
    rw [if_pos hw0]
    have hlen1 : lenW2 (mulW2 w (invW2 w)) = lenW2 w + lenW2 (invW2 w) := by
      rw [mulW2_inv_right, hw0, lenW2_inv, hw0]; rfl
    have hlen2 : lenW2 (mulW2 (invW2 w) w) = lenW2 (invW2 w) + lenW2 w := by
      rw [mulW2_inv_left, hw0, lenW2_inv, hw0]; rfl
    exact ⟨by rw [heckeEval_len_add q w (invW2 w) hlen1, mulW2_inv_right],
           by rw [heckeEval_len_add q (invW2 w) w hlen2, mulW2_inv_left]⟩
  · rcases lenW2_pos_descent w hw0 with hs1 | hs0
    · have hstep : lenW2 (mulW2 s1W2 w) + 1 = lenW2 w := by
        rcases lenW2_s1_step w with h | h <;> omega
      have hlen_sw : lenW2 (mulW2 s1W2 (mulW2 s1W2 w)) = lenW2 s1W2 + lenW2 (mulW2 s1W2 w) := by
        rw [mulW2_s1_s1]; change lenW2 w = 1 + lenW2 (mulW2 s1W2 w); omega
      have hw_split : heckeEval [(w, 1)] = heckeEval (heckeMul q [(s1W2, 1)] [(mulW2 s1W2 w, 1)]) := by
        rw [heckeEval_len_add q s1W2 (mulW2 s1W2 w) hlen_sw, mulW2_s1_s1]
      have hinv_eq : invBasis q qInv w =
          heckeMul q (invBasis q qInv (mulW2 s1W2 w)) [(s1W2, qInv), (piW2 0 0, -(qInv * (q - 1)))] := by
        conv_lhs => unfold invBasis
        rw [if_neg hw0, dif_pos hs1]
      have hih := heckeEval_invBasis_both q qInv hqq (mulW2 s1W2 w)
      rw [hinv_eq]
      constructor
      · rw [heckeEval_mul_congr_left q hw_split, heckeEval_mul_assoc,
          heckeEval_mul_congr_right q _ (heckeEval_mul_assoc q [(mulW2 s1W2 w, 1)] _ _).symm,
          heckeEval_mul_congr_right q _ (heckeEval_mul_congr_left q hih.1 _),
          heckeEval_mul_congr_right q _ (heckeEval_mul_one_left q _),
          heckeEval_s1_inv_right q qInv hqq]
      · rw [heckeEval_mul_congr_right q _ hw_split, heckeEval_mul_assoc,
          heckeEval_mul_congr_right q _ (heckeEval_mul_assoc q [(s1W2, qInv), (piW2 0 0, -(qInv * (q - 1)))] _ _).symm,
          heckeEval_mul_congr_right q _ (heckeEval_mul_congr_left q (heckeEval_s1_inv_left q qInv hqq) _),
          heckeEval_mul_congr_right q _ (heckeEval_mul_one_left q _), hih.2]
    · have hns1 : ¬ (lenW2 (mulW2 s1W2 w) < lenW2 w) := by
        rcases w with ⟨b, a, c⟩
        cases b <;> simp only [mulW2, s1W2, s0W2, lenW2] at hs0 ⊢ <;> omega
      have hstep : lenW2 (mulW2 s0W2 w) + 1 = lenW2 w := by
        rcases lenW2_s0_step w with h | h <;> omega
      have hlen_sw : lenW2 (mulW2 s0W2 (mulW2 s0W2 w)) = lenW2 s0W2 + lenW2 (mulW2 s0W2 w) := by
        rw [mulW2_s0_s0]; change lenW2 w = 1 + lenW2 (mulW2 s0W2 w); omega
      have hw_split : heckeEval [(w, 1)] = heckeEval (heckeMul q [(s0W2, 1)] [(mulW2 s0W2 w, 1)]) := by
        rw [heckeEval_len_add q s0W2 (mulW2 s0W2 w) hlen_sw, mulW2_s0_s0]
      have hinv_eq : invBasis q qInv w =
          heckeMul q (invBasis q qInv (mulW2 s0W2 w)) [(s0W2, qInv), (piW2 0 0, -(qInv * (q - 1)))] := by
        conv_lhs => unfold invBasis
        rw [if_neg hw0, dif_neg hns1, dif_pos hs0]
      have hih := heckeEval_invBasis_both q qInv hqq (mulW2 s0W2 w)
      rw [hinv_eq]
      constructor
      · rw [heckeEval_mul_congr_left q hw_split, heckeEval_mul_assoc,
          heckeEval_mul_congr_right q _ (heckeEval_mul_assoc q [(mulW2 s0W2 w, 1)] _ _).symm,
          heckeEval_mul_congr_right q _ (heckeEval_mul_congr_left q hih.1 _),
          heckeEval_mul_congr_right q _ (heckeEval_mul_one_left q _),
          heckeEval_s0_inv_right q qInv hqq]
      · rw [heckeEval_mul_congr_right q _ hw_split, heckeEval_mul_assoc,
          heckeEval_mul_congr_right q _ (heckeEval_mul_assoc q [(s0W2, qInv), (piW2 0 0, -(qInv * (q - 1)))] _ _).symm,
          heckeEval_mul_congr_right q _ (heckeEval_mul_congr_left q (heckeEval_s0_inv_left q qInv hqq) _),
          heckeEval_mul_congr_right q _ (heckeEval_mul_one_left q _), hih.2]
termination_by lenW2 w

private lemma heckeEval_mulBasis_support {R : Type} [CommRing R] (q : R) (w : W2)
    (h : List (W2 × R)) (L : Nat) (D : Int)
    (hsupp : ∀ v, heckeEval h v ≠ 0 → lenW2 v ≤ L ∧ detValW2 v = D) :
    ∀ u, heckeEval (heckeMulBasis q w h) u ≠ 0 →
      lenW2 u ≤ lenW2 w + L ∧ detValW2 u = detValW2 w + D := by
  by_cases hw0 : lenW2 w = 0
  · intro u hu
    unfold heckeMulBasis at hu
    rw [if_pos hw0, heckeEval_shift] at hu
    have hv := hsupp (mulW2 (invW2 w) u) hu
    rw [lenW2_zero_mul (invW2 w) u (by rw [lenW2_inv, hw0])] at hv
    rw [hw0, Nat.zero_add]
    refine ⟨hv.1, ?_⟩
    have hd := hv.2
    rw [detValW2_mul, detValW2_inv] at hd
    omega
  · rcases lenW2_pos_descent w hw0 with hs1 | hs0
    · intro u hu
      have hstep : lenW2 (mulW2 s1W2 w) + 1 = lenW2 w := by
        rcases lenW2_s1_step w with h | h <;> omega
      rw [show heckeMulBasis q w h = heckeMulS1 q (heckeMulBasis q (mulW2 s1W2 w) h) from by conv_lhs => unfold heckeMulBasis; rw [if_neg hw0, dif_pos hs1], heckeEval_mulS1] at hu
      have hih := heckeEval_mulBasis_support q (mulW2 s1W2 w) h L D hsupp
      have hds1 : detValW2 s1W2 = 0 := rfl
      have hdw : detValW2 (mulW2 s1W2 w) = detValW2 w := by rw [detValW2_mul, hds1]; omega
      by_cases hdu : lenW2 (mulW2 s1W2 u) < lenW2 u
      · rw [if_pos hdu] at hu
        by_cases h1 : heckeEval (heckeMulBasis q (mulW2 s1W2 w) h) (mulW2 s1W2 u) ≠ 0
        · have hres := hih (mulW2 s1W2 u) h1
          have hus : lenW2 (mulW2 s1W2 u) + 1 = lenW2 u := by rcases lenW2_s1_step u with h | h <;> omega
          rw [detValW2_mul, hds1, hdw] at hres
          exact ⟨by omega, by omega⟩
        · have h1' : heckeEval (heckeMulBasis q (mulW2 s1W2 w) h) (mulW2 s1W2 u) = 0 := Classical.not_not.mp h1
          rw [h1', zero_add] at hu
          have h2 : heckeEval (heckeMulBasis q (mulW2 s1W2 w) h) u ≠ 0 := fun h0 => hu (by rw [h0, mul_zero])
          have hres := hih u h2
          rw [hdw] at hres
          exact ⟨by omega, hres.2⟩
      · rw [if_neg hdu] at hu
        have h1 : heckeEval (heckeMulBasis q (mulW2 s1W2 w) h) (mulW2 s1W2 u) ≠ 0 :=
          fun h0 => hu (by rw [h0, mul_zero])
        have hres := hih (mulW2 s1W2 u) h1
        rw [detValW2_mul, hds1, hdw] at hres
        exact ⟨by omega, by omega⟩
    · intro u hu
      have hns1 : ¬ (lenW2 (mulW2 s1W2 w) < lenW2 w) := by
        rcases w with ⟨b, a, c⟩
        cases b <;> simp only [mulW2, s1W2, s0W2, lenW2] at hs0 ⊢ <;> omega
      have hstep : lenW2 (mulW2 s0W2 w) + 1 = lenW2 w := by
        rcases lenW2_s0_step w with h | h <;> omega
      rw [show heckeMulBasis q w h = heckeMulS0 q (heckeMulBasis q (mulW2 s0W2 w) h) from by conv_lhs => unfold heckeMulBasis; rw [if_neg hw0, dif_neg hns1, dif_pos hs0], heckeEval_mulS0] at hu
      have hih := heckeEval_mulBasis_support q (mulW2 s0W2 w) h L D hsupp
      have hds0 : detValW2 s0W2 = 0 := rfl
      have hdw : detValW2 (mulW2 s0W2 w) = detValW2 w := by rw [detValW2_mul, hds0]; omega
      by_cases hdu : lenW2 (mulW2 s0W2 u) < lenW2 u
      · rw [if_pos hdu] at hu
        by_cases h1 : heckeEval (heckeMulBasis q (mulW2 s0W2 w) h) (mulW2 s0W2 u) ≠ 0
        · have hres := hih (mulW2 s0W2 u) h1
          have hus : lenW2 (mulW2 s0W2 u) + 1 = lenW2 u := by rcases lenW2_s0_step u with h | h <;> omega
          rw [detValW2_mul, hds0, hdw] at hres
          exact ⟨by omega, by omega⟩
        · have h1' : heckeEval (heckeMulBasis q (mulW2 s0W2 w) h) (mulW2 s0W2 u) = 0 := Classical.not_not.mp h1
          rw [h1', zero_add] at hu
          have h2 : heckeEval (heckeMulBasis q (mulW2 s0W2 w) h) u ≠ 0 := fun h0 => hu (by rw [h0, mul_zero])
          have hres := hih u h2
          rw [hdw] at hres
          exact ⟨by omega, hres.2⟩
      · rw [if_neg hdu] at hu
        have h1 : heckeEval (heckeMulBasis q (mulW2 s0W2 w) h) (mulW2 s0W2 u) ≠ 0 :=
          fun h0 => hu (by rw [h0, mul_zero])
        have hres := hih (mulW2 s0W2 u) h1
        rw [detValW2_mul, hds0, hdw] at hres
        exact ⟨by omega, by omega⟩
termination_by lenW2 w

private lemma heckeEval_filter_ne {R : Type} [CommRing R] (l : List (W2 × R)) (k v : W2) :
    heckeEval (l.filter (fun wc => wc.1 != k)) v = if v = k then 0 else heckeEval l v := by
  induction l with
  | nil => simp [heckeEval]
  | cons wc tl ihtl =>
    simp only [List.filter_cons, heckeEval_cons]
    by_cases hwk : wc.1 = k
    · subst hwk; simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, ihtl]
      by_cases hvk : v = wc.1 <;> simp [hvk]
    · have hne : (wc.1 != k) = true := bne_iff_ne.mpr hwk
      rw [hne, if_pos rfl, heckeEval_cons, ihtl]
      by_cases hvk : v = k <;> simp [hvk, Ne.symm hwk]

private lemma heckeEval_mul_split_key {R : Type} [CommRing R] (q : R) (l b : List (W2 × R)) (k u : W2) :
    heckeEval (heckeMul q l b) u =
      heckeEval l k * heckeEval (heckeMulBasis q k b) u +
      heckeEval (heckeMul q (l.filter (fun wc => wc.1 != k)) b) u := by
  induction l with
  | nil => simp [heckeMul, heckeEval]
  | cons wc tl ihtl =>
    rw [heckeEval_mul_cons_left, heckeEval_cons, List.filter_cons]
    by_cases hwk : k = wc.1
    · subst hwk; simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, ite_true, add_mul, ihtl, add_assoc]
    · have hne : (wc.1 != k) = true := bne_iff_ne.mpr (Ne.symm hwk)
      rw [if_neg hwk, zero_add, hne, if_pos rfl, heckeEval_mul_cons_left, ihtl]
      rw [add_comm (wc.2 * _), add_assoc, add_comm (wc.2 * _)]

private lemma heckeEval_mul_support {R : Type} [CommRing R] (q : R)
    (h1 h2 : List (W2 × R)) (L1 L2 : Nat) (D1 D2 : Int)
    (hsupp1 : ∀ v, heckeEval h1 v ≠ 0 → lenW2 v ≤ L1 ∧ detValW2 v = D1)
    (hsupp2 : ∀ v, heckeEval h2 v ≠ 0 → lenW2 v ≤ L2 ∧ detValW2 v = D2) :
    ∀ u, heckeEval (heckeMul q h1 h2) u ≠ 0 →
      lenW2 u ≤ L1 + L2 ∧ detValW2 u = D1 + D2 := by
  -- Use heckeEval_mul_congr_left on a filtered version of h1? Even simpler:
  -- Induct on h1? No, h1 might have cancelling terms!
  -- Instead, express heckeEval (heckeMul q h1 h2) u using only v with heckeEval h1 v ≠ 0!
  have hmem : ∀ u, heckeEval (heckeMul q h1 h2) u ≠ 0 →
      ∃ v, heckeEval h1 v ≠ 0 ∧ heckeEval (heckeMulBasis q v h2) u ≠ 0 := by
    intro u hu
    by_contra hnone
    have hzero : heckeEval (heckeMul q h1 h2) u = 0 := by
      -- replace h1 by []? No, filter out all v with heckeEval (heckeMulBasis q v h2) u = 0!
      have hsum_eq : ∀ (keys : List W2) (l : List (W2 × R)),
          (∀ wc ∈ l, wc.1 ∈ keys) →
          (∀ v, heckeEval l v ≠ 0 → heckeEval (heckeMulBasis q v h2) u = 0) →
          heckeEval (heckeMul q l h2) u = 0 := by
        intro keys
        induction keys with
        | nil =>
          intro l hl _
          cases l with
          | nil => rfl
          | cons wc _ => exact absurd (hl wc (List.mem_cons_self ..)) (by simp)
        | cons k ks ih =>
          intro l hl h0
          rw [heckeEval_mul_split_key q l h2 k u]
          have hk0 : heckeEval l k * heckeEval (heckeMulBasis q k h2) u = 0 := by
            by_cases hlk : heckeEval l k = 0
            · rw [hlk, zero_mul]
            · rw [h0 k hlk, mul_zero]
          rw [hk0, zero_add]
          apply ih (l.filter (fun wc => wc.1 != k))
          · intro wc hwc
            rw [List.mem_filter] at hwc
            rcases List.mem_cons.mp (hl wc hwc.1) with rfl | hmem
            · simp at hwc
            · exact hmem
          · intro v hv
            rw [heckeEval_filter_ne] at hv
            by_cases hvk : v = k
            · rw [if_pos hvk] at hv; exact absurd rfl hv
            · rw [if_neg hvk] at hv; exact h0 v hv
      exact hsum_eq (h1.map Prod.fst) h1 (fun wc hwc => List.mem_map_of_mem hwc) (fun v hv => by
        by_contra hne; exact hnone ⟨v, hv, hne⟩)
    exact hu hzero
  intro u hu
  rcases hmem u hu with ⟨v, hv1, hv2⟩
  have h1 := hsupp1 v hv1
  have h2 := heckeEval_mulBasis_support q v h2 L2 D2 hsupp2 u hv2
  exact ⟨by omega, by omega⟩

private lemma heckeEval_invBasis_support_and_lead {R : Type} [CommRing R] (q qInv : R) (w : W2) :
    (∀ u, heckeEval (invBasis q qInv w) u ≠ 0 → lenW2 u ≤ lenW2 w ∧ detValW2 u = -detValW2 w) ∧
    heckeEval (invBasis q qInv w) (invW2 w) = qInv ^ lenW2 w := by
  by_cases hw0 : lenW2 w = 0
  · unfold invBasis
    rw [if_pos hw0]
    simp only [heckeEval_cons, heckeEval_nil, add_zero, hw0, pow_zero]
    constructor
    · intro u hu
      by_cases h : u = invW2 w
      · subst h; rw [lenW2_inv, hw0, detValW2_inv]; exact ⟨le_refl 0, rfl⟩
      · rw [if_neg h] at hu; exact absurd rfl hu
    · rw [if_pos trivial]
  · rcases lenW2_pos_descent w hw0 with hs1 | hs0
    · have hstep : lenW2 (mulW2 s1W2 w) + 1 = lenW2 w := by
        rcases lenW2_s1_step w with h | h <;> omega
      have hinv_eq : invBasis q qInv w =
          heckeMul q (invBasis q qInv (mulW2 s1W2 w)) [(s1W2, qInv), (piW2 0 0, -(qInv * (q - 1)))] := by
        conv_lhs => unfold invBasis
        rw [if_neg hw0, dif_pos hs1]
      have hih := heckeEval_invBasis_support_and_lead q qInv (mulW2 s1W2 w)
      have hds1 : detValW2 s1W2 = 0 := rfl
      have hdw : detValW2 (mulW2 s1W2 w) = detValW2 w := by rw [detValW2_mul, hds1]; omega
      have hsupp_fac : ∀ v, heckeEval [(s1W2, qInv), (piW2 0 0, -(qInv * (q - 1)))] v ≠ 0 →
          lenW2 v ≤ 1 ∧ detValW2 v = 0 := by
        intro v hv
        simp only [heckeEval_cons, heckeEval_nil, add_zero] at hv
        by_cases h1 : v = s1W2
        · subst h1; exact ⟨by decide, rfl⟩
        · by_cases h2 : v = piW2 0 0
          · subst h2; exact ⟨by decide, rfl⟩
          · rw [if_neg h1, if_neg h2, zero_add] at hv; exact absurd rfl hv
      rw [hinv_eq]
      constructor
      · intro u hu
        have hres := heckeEval_mul_support q _ _ (lenW2 (mulW2 s1W2 w)) 1 (-detValW2 (mulW2 s1W2 w)) 0
          hih.1 hsupp_fac u hu
        rw [hdw] at hres
        exact ⟨by omega, by omega⟩
      · -- Leading term at invW2 w: only v = invW2 (mulW2 s1W2 w) contributes!
        have hlen_inv : lenW2 (invW2 w) = lenW2 w := lenW2_inv w
        have hinv_split : invW2 w = mulW2 (invW2 (mulW2 s1W2 w)) s1W2 := by
          rw [invW2_mulW2, mulW2_assoc]
          have : invW2 s1W2 = s1W2 := rfl
          have hs1sq : mulW2 s1W2 s1W2 = piW2 0 0 := rfl
          rw [this, hs1sq, mulW2_one_right]
        -- For any v with lenW2 v ≤ lenW2 (mulW2 s1W2 w), compute heckeEval (heckeMulBasis q v fac) (invW2 w)
        have hfac_eval : ∀ v, lenW2 v ≤ lenW2 (mulW2 s1W2 w) →
            heckeEval (heckeMulBasis q v [(s1W2, qInv), (piW2 0 0, -(qInv * (q - 1)))]) (invW2 w) =
              if v = invW2 (mulW2 s1W2 w) then qInv else 0 := by
          intro v hv_len
          have h1 : heckeEval (heckeMulBasis q v [(s1W2, qInv), (piW2 0 0, -(qInv * (q - 1)))]) (invW2 w) =
              qInv * heckeEval (heckeMulBasis q v [(s1W2, 1)]) (invW2 w) +
              (-(qInv * (q - 1))) * heckeEval (heckeMulBasis q v [(piW2 0 0, 1)]) (invW2 w) := by
            have hsp : ([(s1W2, qInv), (piW2 0 0, -(qInv * (q - 1)))] : List (W2 × R)) =
                [(s1W2, 1)].map (fun wc => (wc.1, qInv * wc.2)) ++
                [(piW2 0 0, 1)].map (fun wc => (wc.1, -(qInv * (q - 1)) * wc.2)) := by
              simp
            rw [hsp, heckeEval_mulBasis_append, heckeEval_mulBasis_scale, heckeEval_mulBasis_scale]
          rw [h1, heckeEval_mul_one_right]
          have hne_v : invW2 w ≠ v := fun heq => by rw [← heq, hlen_inv] at hv_len; omega
          simp only [heckeEval_cons, heckeEval_nil, add_zero, if_neg hne_v, mul_zero, add_zero]
          by_cases hvs : lenW2 (mulW2 v s1W2) = lenW2 v + lenW2 s1W2
          · have hev := congrFun (heckeEval_len_add q v s1W2 hvs) (invW2 w)
            rw [heckeEval_mul_singleton, one_mul] at hev
            rw [hev]
            simp only [heckeEval_cons, heckeEval_nil, add_zero]
            have hiff : invW2 w = mulW2 v s1W2 ↔ v = invW2 (mulW2 s1W2 w) := by
              rw [hinv_split]
              constructor
              · intro h; have := congrArg (fun x => mulW2 x s1W2) h
                have hs1sq : mulW2 s1W2 s1W2 = piW2 0 0 := rfl
                rw [mulW2_assoc, mulW2_assoc, hs1sq, mulW2_one_right, mulW2_one_right] at this
                exact this.symm
              · intro h; rw [h]
            by_cases hveq : v = invW2 (mulW2 s1W2 w)
            · rw [if_pos (hiff.mpr hveq), if_pos hveq, mul_one]
            · rw [if_neg (fun h => hveq (hiff.mp h)), if_neg hveq, mul_zero]
          · -- lenW2 (mulW2 v s1W2) < lenW2 v + 1, so v cannot be invW2 (mulW2 s1W2 w)
            have hveq : v ≠ invW2 (mulW2 s1W2 w) := by
              intro h; subst h
              rw [← hinv_split, hlen_inv, lenW2_inv] at hvs
              change lenW2 w ≠ lenW2 (mulW2 s1W2 w) + 1 at hvs
              omega
            rw [if_neg hveq]
            -- And support of heckeMulBasis q v [(s1W2, 1)] has len ≤ lenW2 v + 1?
            -- Wait: if lenW2 v < lenW2 (mulW2 s1W2 w), then lenW2 v + 1 < lenW2 w, so coeff is 0!
            -- What if lenW2 v = lenW2 (mulW2 s1W2 w) and ¬ (lenW2 (mulW2 v s1W2) = lenW2 v + 1)?
            -- Then v has a RIGHT s1-descent, so heckeMulBasis q v [(s1W2, 1)] has support of len ≤ lenW2 v < lenW2 w!
            have hzero : heckeEval (heckeMulBasis q v [(s1W2, 1)]) (invW2 w) = 0 := by
              by_cases hlt : lenW2 v < lenW2 (mulW2 s1W2 w)
              · by_contra hne0
                have hs := heckeEval_mulBasis_support q v [(s1W2, 1)] 1 0
                  (fun x hx => by
                    simp only [heckeEval_cons, heckeEval_nil, add_zero] at hx
                    by_cases h : x = s1W2
                    · subst h; exact ⟨le_refl 1, rfl⟩
                    · rw [if_neg h] at hx; exact absurd rfl hx) (invW2 w) hne0
                rw [hlen_inv] at hs; omega
              · -- lenW2 v = lenW2 (mulW2 s1W2 w) and v has right s1-descent: v = (v * s1) * s1
                have hv_eq_len : lenW2 v = lenW2 (mulW2 s1W2 w) := by omega
                have hvs_lt : lenW2 (mulW2 v s1W2) < lenW2 v := by
                  rcases v with ⟨bv, av, cv⟩
                  cases bv <;> simp only [mulW2, s1W2, lenW2] at hvs ⊢ <;> omega
                have hvs_add : lenW2 (mulW2 (mulW2 v s1W2) s1W2) = lenW2 (mulW2 v s1W2) + lenW2 s1W2 := by
                  have hs1sq : mulW2 s1W2 s1W2 = piW2 0 0 := rfl
                  rw [mulW2_assoc, hs1sq, mulW2_one_right]
                  rcases v with ⟨bv, av, cv⟩
                  cases bv <;> simp only [mulW2, s1W2, lenW2] at hvs_lt ⊢ <;> omega
                have hv_fac : heckeEval [(v, 1)] = heckeEval (heckeMul q [(mulW2 v s1W2, 1)] [(s1W2, 1)]) := by
                  have hs1sq : mulW2 s1W2 s1W2 = piW2 0 0 := rfl
                  rw [heckeEval_len_add q (mulW2 v s1W2) s1W2 hvs_add, mulW2_assoc, hs1sq, mulW2_one_right]
                have hmul1 : heckeEval (heckeMul q [(v, 1)] [(s1W2, 1)]) (invW2 w) =
                    heckeEval (heckeMul q [(mulW2 v s1W2, 1)] (heckeMul q [(s1W2, 1)] [(s1W2, 1)])) (invW2 w) := by
                  rw [heckeEval_mul_congr_left q hv_fac, heckeEval_mul_assoc]
                rw [heckeEval_mul_singleton, one_mul] at hmul1
                rw [hmul1]
                by_contra hne0
                have hs := heckeEval_mul_support q [(mulW2 v s1W2, 1)] (heckeMul q [(s1W2, 1)] [(s1W2, 1)])
                  (lenW2 (mulW2 v s1W2)) 1 (detValW2 (mulW2 v s1W2)) 0
                  (fun x hx => by
                    simp only [heckeEval_cons, heckeEval_nil, add_zero] at hx
                    by_cases h : x = mulW2 v s1W2
                    · subst h; exact ⟨le_refl _, rfl⟩
                    · rw [if_neg h] at hx; exact absurd rfl hx)
                  (fun x hx => by
                    rw [heckeEval_mul_singleton, one_mul, heckeEval_mul_s1_left, heckeEval_mulS1] at hx
                    simp only [heckeEval_cons, heckeEval_nil, add_zero] at hx
                    by_cases h1 : x = s1W2
                    · subst h1; exact ⟨le_refl 1, rfl⟩
                    · by_cases h2 : x = piW2 0 0
                      · subst h2; exact ⟨by decide, rfl⟩
                      · have hne1 : mulW2 s1W2 x ≠ s1W2 := fun h => h2 (by
                          have := congrArg (mulW2 s1W2) h; rwa [mulW2_s1_s1] at this)
                        rw [if_neg h1, if_neg hne1] at hx; simp at hx) (invW2 w) hne0
                rw [hlen_inv] at hs; omega
            rw [hzero, mul_zero]
        -- Now evaluate the sum over invBasis q qInv (mulW2 s1W2 w)
        have hsum_lead : ∀ (keys : List W2) (l : List (W2 × R)),
            (∀ wc ∈ l, wc.1 ∈ keys) →
            (∀ v, heckeEval l v ≠ 0 → lenW2 v ≤ lenW2 (mulW2 s1W2 w)) →
            heckeEval (heckeMul q l [(s1W2, qInv), (piW2 0 0, -(qInv * (q - 1)))]) (invW2 w) =
              heckeEval l (invW2 (mulW2 s1W2 w)) * qInv := by
          intro keys
          induction keys with
          | nil =>
            intro l hl _
            cases l with
            | nil => simp [heckeMul, heckeEval]
            | cons wc _ => exact absurd (hl wc (List.mem_cons_self ..)) (by simp)
          | cons k ks ih =>
            intro l hl hsupp
            rw [heckeEval_mul_split_key q l _ k (invW2 w),
              ih (l.filter (fun wc => wc.1 != k))
                (fun wc hwc => by
                  rw [List.mem_filter] at hwc
                  rcases List.mem_cons.mp (hl wc hwc.1) with rfl | hm
                  · simp at hwc
                  · exact hm)
                (fun v hv => by
                  rw [heckeEval_filter_ne] at hv
                  by_cases hvk : v = k
                  · rw [if_pos hvk] at hv; exact absurd rfl hv
                  · rw [if_neg hvk] at hv; exact hsupp v hv),
              heckeEval_filter_ne]
            by_cases hlk : heckeEval l k = 0
            · rw [hlk, zero_mul, zero_add]
              by_cases hk : invW2 (mulW2 s1W2 w) = k
              · rw [if_pos hk, hk, hlk, zero_mul]
              · rw [if_neg hk]
            · rw [hfac_eval k (hsupp k hlk)]
              by_cases hk : k = invW2 (mulW2 s1W2 w)
              · subst hk; rw [if_pos rfl, if_pos rfl, zero_mul, add_zero]
              · rw [if_neg hk, if_neg (Ne.symm hk), mul_zero, zero_add]
        rw [hsum_lead ((invBasis q qInv (mulW2 s1W2 w)).map Prod.fst) _
          (fun wc hwc => List.mem_map_of_mem hwc) (fun v hv => (hih.1 v hv).1),
          hih.2, ← pow_succ, hstep]
    · -- Symmetric s0 case
      have hns1 : ¬ (lenW2 (mulW2 s1W2 w) < lenW2 w) := by
        rcases w with ⟨b, a, c⟩
        cases b <;> simp only [mulW2, s1W2, s0W2, lenW2] at hs0 ⊢ <;> omega
      have hstep : lenW2 (mulW2 s0W2 w) + 1 = lenW2 w := by
        rcases lenW2_s0_step w with h | h <;> omega
      have hinv_eq : invBasis q qInv w =
          heckeMul q (invBasis q qInv (mulW2 s0W2 w)) [(s0W2, qInv), (piW2 0 0, -(qInv * (q - 1)))] := by
        conv_lhs => unfold invBasis
        rw [if_neg hw0, dif_neg hns1, dif_pos hs0]
      have hih := heckeEval_invBasis_support_and_lead q qInv (mulW2 s0W2 w)
      have hds0 : detValW2 s0W2 = 0 := rfl
      have hdw : detValW2 (mulW2 s0W2 w) = detValW2 w := by rw [detValW2_mul, hds0]; omega
      have hsupp_fac : ∀ v, heckeEval [(s0W2, qInv), (piW2 0 0, -(qInv * (q - 1)))] v ≠ 0 →
          lenW2 v ≤ 1 ∧ detValW2 v = 0 := by
        intro v hv
        simp only [heckeEval_cons, heckeEval_nil, add_zero] at hv
        by_cases h1 : v = s0W2
        · subst h1; exact ⟨by decide, rfl⟩
        · by_cases h2 : v = piW2 0 0
          · subst h2; exact ⟨by decide, rfl⟩
          · rw [if_neg h1, if_neg h2, zero_add] at hv; exact absurd rfl hv
      rw [hinv_eq]
      constructor
      · intro u hu
        have hres := heckeEval_mul_support q _ _ (lenW2 (mulW2 s0W2 w)) 1 (-detValW2 (mulW2 s0W2 w)) 0
          hih.1 hsupp_fac u hu
        rw [hdw] at hres
        exact ⟨by omega, by omega⟩
      · have hlen_inv : lenW2 (invW2 w) = lenW2 w := lenW2_inv w
        have hinv_split : invW2 w = mulW2 (invW2 (mulW2 s0W2 w)) s0W2 := by
          rw [invW2_mulW2, mulW2_assoc]
          have : invW2 s0W2 = s0W2 := rfl
          have hs0sq : mulW2 s0W2 s0W2 = piW2 0 0 := rfl
          rw [this, hs0sq, mulW2_one_right]
        have hfac_eval : ∀ v, lenW2 v ≤ lenW2 (mulW2 s0W2 w) →
            heckeEval (heckeMulBasis q v [(s0W2, qInv), (piW2 0 0, -(qInv * (q - 1)))]) (invW2 w) =
              if v = invW2 (mulW2 s0W2 w) then qInv else 0 := by
          intro v hv_len
          have h1 : heckeEval (heckeMulBasis q v [(s0W2, qInv), (piW2 0 0, -(qInv * (q - 1)))]) (invW2 w) =
              qInv * heckeEval (heckeMulBasis q v [(s0W2, 1)]) (invW2 w) +
              (-(qInv * (q - 1))) * heckeEval (heckeMulBasis q v [(piW2 0 0, 1)]) (invW2 w) := by
            have hsp : ([(s0W2, qInv), (piW2 0 0, -(qInv * (q - 1)))] : List (W2 × R)) =
                [(s0W2, 1)].map (fun wc => (wc.1, qInv * wc.2)) ++
                [(piW2 0 0, 1)].map (fun wc => (wc.1, -(qInv * (q - 1)) * wc.2)) := by
              simp
            rw [hsp, heckeEval_mulBasis_append, heckeEval_mulBasis_scale, heckeEval_mulBasis_scale]
          rw [h1, heckeEval_mul_one_right]
          have hne_v : invW2 w ≠ v := fun heq => by rw [← heq, hlen_inv] at hv_len; omega
          simp only [heckeEval_cons, heckeEval_nil, add_zero, if_neg hne_v, mul_zero, add_zero]
          by_cases hvs : lenW2 (mulW2 v s0W2) = lenW2 v + lenW2 s0W2
          · have hev := congrFun (heckeEval_len_add q v s0W2 hvs) (invW2 w)
            rw [heckeEval_mul_singleton, one_mul] at hev
            rw [hev]
            simp only [heckeEval_cons, heckeEval_nil, add_zero]
            have hiff : invW2 w = mulW2 v s0W2 ↔ v = invW2 (mulW2 s0W2 w) := by
              rw [hinv_split]
              constructor
              · intro h; have := congrArg (fun x => mulW2 x s0W2) h
                have hs0sq : mulW2 s0W2 s0W2 = piW2 0 0 := rfl
                rw [mulW2_assoc, mulW2_assoc, hs0sq, mulW2_one_right, mulW2_one_right] at this
                exact this.symm
              · intro h; rw [h]
            by_cases hveq : v = invW2 (mulW2 s0W2 w)
            · rw [if_pos (hiff.mpr hveq), if_pos hveq, mul_one]
            · rw [if_neg (fun h => hveq (hiff.mp h)), if_neg hveq, mul_zero]
          · have hveq : v ≠ invW2 (mulW2 s0W2 w) := by
              intro h; subst h
              rw [← hinv_split, hlen_inv, lenW2_inv] at hvs
              change lenW2 w ≠ lenW2 (mulW2 s0W2 w) + 1 at hvs
              omega
            rw [if_neg hveq]
            have hzero : heckeEval (heckeMulBasis q v [(s0W2, 1)]) (invW2 w) = 0 := by
              by_cases hlt : lenW2 v < lenW2 (mulW2 s0W2 w)
              · by_contra hne0
                have hs := heckeEval_mulBasis_support q v [(s0W2, 1)] 1 0
                  (fun x hx => by
                    simp only [heckeEval_cons, heckeEval_nil, add_zero] at hx
                    by_cases h : x = s0W2
                    · subst h; exact ⟨le_refl 1, rfl⟩
                    · rw [if_neg h] at hx; exact absurd rfl hx) (invW2 w) hne0
                rw [hlen_inv] at hs; omega
              · have hv_eq_len : lenW2 v = lenW2 (mulW2 s0W2 w) := by omega
                have hvs_lt : lenW2 (mulW2 v s0W2) < lenW2 v := by
                  rcases v with ⟨bv, av, cv⟩
                  cases bv <;> simp only [mulW2, s0W2, lenW2] at hvs ⊢ <;> omega
                have hvs_add : lenW2 (mulW2 (mulW2 v s0W2) s0W2) = lenW2 (mulW2 v s0W2) + lenW2 s0W2 := by
                  have hs0sq : mulW2 s0W2 s0W2 = piW2 0 0 := rfl
                  rw [mulW2_assoc, hs0sq, mulW2_one_right]
                  rcases v with ⟨bv, av, cv⟩
                  cases bv <;> simp only [mulW2, s0W2, lenW2] at hvs_lt ⊢ <;> omega
                have hv_fac : heckeEval [(v, 1)] = heckeEval (heckeMul q [(mulW2 v s0W2, 1)] [(s0W2, 1)]) := by
                  have hs0sq : mulW2 s0W2 s0W2 = piW2 0 0 := rfl
                  rw [heckeEval_len_add q (mulW2 v s0W2) s0W2 hvs_add, mulW2_assoc, hs0sq, mulW2_one_right]
                have hmul1 : heckeEval (heckeMul q [(v, 1)] [(s0W2, 1)]) (invW2 w) =
                    heckeEval (heckeMul q [(mulW2 v s0W2, 1)] (heckeMul q [(s0W2, 1)] [(s0W2, 1)])) (invW2 w) := by
                  rw [heckeEval_mul_congr_left q hv_fac, heckeEval_mul_assoc]
                rw [heckeEval_mul_singleton, one_mul] at hmul1
                rw [hmul1]
                by_contra hne0
                have hs := heckeEval_mul_support q [(mulW2 v s0W2, 1)] (heckeMul q [(s0W2, 1)] [(s0W2, 1)])
                  (lenW2 (mulW2 v s0W2)) 1 (detValW2 (mulW2 v s0W2)) 0
                  (fun x hx => by
                    simp only [heckeEval_cons, heckeEval_nil, add_zero] at hx
                    by_cases h : x = mulW2 v s0W2
                    · subst h; exact ⟨le_refl _, rfl⟩
                    · rw [if_neg h] at hx; exact absurd rfl hx)
                  (fun x hx => by
                    rw [heckeEval_mul_singleton, one_mul, heckeEval_mul_s0_left, heckeEval_mulS0] at hx
                    simp only [heckeEval_cons, heckeEval_nil, add_zero] at hx
                    by_cases h1 : x = s0W2
                    · subst h1; exact ⟨le_refl 1, rfl⟩
                    · by_cases h2 : x = piW2 0 0
                      · subst h2; exact ⟨by decide, rfl⟩
                      · have hne1 : mulW2 s0W2 x ≠ s0W2 := fun h => h2 (by
                          have := congrArg (mulW2 s0W2) h; rwa [mulW2_s0_s0] at this)
                        rw [if_neg h1, if_neg hne1] at hx; simp at hx) (invW2 w) hne0
                rw [hlen_inv] at hs; omega
            rw [hzero, mul_zero]
        have hsum_lead : ∀ (keys : List W2) (l : List (W2 × R)),
            (∀ wc ∈ l, wc.1 ∈ keys) →
            (∀ v, heckeEval l v ≠ 0 → lenW2 v ≤ lenW2 (mulW2 s0W2 w)) →
            heckeEval (heckeMul q l [(s0W2, qInv), (piW2 0 0, -(qInv * (q - 1)))]) (invW2 w) =
              heckeEval l (invW2 (mulW2 s0W2 w)) * qInv := by
          intro keys
          induction keys with
          | nil =>
            intro l hl _
            cases l with
            | nil => simp [heckeMul, heckeEval]
            | cons wc _ => exact absurd (hl wc (List.mem_cons_self ..)) (by simp)
          | cons k ks ih =>
            intro l hl hsupp
            rw [heckeEval_mul_split_key q l _ k (invW2 w),
              ih (l.filter (fun wc => wc.1 != k))
                (fun wc hwc => by
                  rw [List.mem_filter] at hwc
                  rcases List.mem_cons.mp (hl wc hwc.1) with rfl | hm
                  · simp at hwc
                  · exact hm)
                (fun v hv => by
                  rw [heckeEval_filter_ne] at hv
                  by_cases hvk : v = k
                  · rw [if_pos hvk] at hv; exact absurd rfl hv
                  · rw [if_neg hvk] at hv; exact hsupp v hv),
              heckeEval_filter_ne]
            by_cases hlk : heckeEval l k = 0
            · rw [hlk, zero_mul, zero_add]
              by_cases hk : invW2 (mulW2 s0W2 w) = k
              · rw [if_pos hk, hk, hlk, zero_mul]
              · rw [if_neg hk]
            · rw [hfac_eval k (hsupp k hlk)]
              by_cases hk : k = invW2 (mulW2 s0W2 w)
              · subst hk; rw [if_pos rfl, if_pos rfl, zero_mul, add_zero]
              · rw [if_neg hk, if_neg (Ne.symm hk), mul_zero, zero_add]
        rw [hsum_lead ((invBasis q qInv (mulW2 s0W2 w)).map Prod.fst) _
          (fun wc hwc => List.mem_map_of_mem hwc) (fun v hv => (hih.1 v hv).1),
          hih.2, ← pow_succ, hstep]
termination_by lenW2 w

/-! ### Main theorem assembly -/

theorem proof : type_of% @OMA.S_mo_425757.main := by
  refine ⟨?_, ?_, ?_, ?_, ⟨domLenSum_add, fun A _ q qInv gen om omInv hq hqInv hqq hom1 hom2 hgen word k =>
    heckeWord_inv_both q qInv gen om omInv hq hqInv hqq hom1 hom2 hgen word k⟩⟩
  · -- Part 1
    intro R _ q
    refine ⟨?_, ?_, ?_, ?_, heckeEval_len_add q⟩
    · funext u
      rw [heckeEval_mul_singleton, one_mul, heckeEval_mul_s1_left, heckeEval_mulS1]
      simp only [heckeEval_cons, heckeEval_nil, add_zero]
      by_cases h1 : u = s1W2
      · subst h1; have hd : lenW2 (mulW2 s1W2 s1W2) < lenW2 s1W2 := by decide
        rw [if_pos hd, show mulW2 s1W2 s1W2 = piW2 0 0 from rfl, if_pos rfl, if_pos rfl,
          if_neg (by decide : piW2 0 0 ≠ s1W2),
          if_neg (by decide : s1W2 ≠ piW2 0 0), zero_add, add_zero, mul_one]
      · by_cases h0 : u = piW2 0 0
        · subst h0; have hnd : ¬ (lenW2 (mulW2 s1W2 (piW2 0 0)) < lenW2 (piW2 0 0)) := by decide
          rw [if_neg hnd, if_neg h1, if_pos rfl, zero_add, show mulW2 s1W2 (piW2 0 0) = s1W2 from rfl,
            if_pos rfl, mul_one]
        · have hne : mulW2 s1W2 u ≠ s1W2 := fun h => h0 (by
            have := congrArg (mulW2 s1W2) h; rwa [mulW2_s1_s1] at this)
          simp [h1, h0, hne]
    · funext u
      rw [heckeEval_mul_singleton, one_mul, heckeEval_mul_s0_left, heckeEval_mulS0]
      simp only [heckeEval_cons, heckeEval_nil, add_zero]
      by_cases h1 : u = s0W2
      · subst h1; have hd : lenW2 (mulW2 s0W2 s0W2) < lenW2 s0W2 := by decide
        rw [if_pos hd, show mulW2 s0W2 s0W2 = piW2 0 0 from rfl, if_pos rfl, if_pos rfl,
          if_neg (by decide : piW2 0 0 ≠ s0W2),
          if_neg (by decide : s0W2 ≠ piW2 0 0), zero_add, add_zero, mul_one]
      · by_cases h0 : u = piW2 0 0
        · subst h0; have hnd : ¬ (lenW2 (mulW2 s0W2 (piW2 0 0)) < lenW2 (piW2 0 0)) := by decide
          rw [if_neg hnd, if_neg h1, if_pos rfl, zero_add, show mulW2 s0W2 (piW2 0 0) = s0W2 from rfl,
            if_pos rfl, mul_one]
        · have hne : mulW2 s0W2 u ≠ s0W2 := fun h => h0 (by
            have := congrArg (mulW2 s0W2) h; rwa [mulW2_s0_s0] at this)
          simp [h1, h0, hne]
    · have h1 : heckeEval (heckeMul q [(omW2, 1)] [(s1W2, 1)]) = heckeEval [(mulW2 omW2 s1W2, 1)] :=
        heckeEval_len_add q omW2 s1W2 (by decide)
      rw [heckeEval_mul_congr_left q h1, heckeEval_len_add q (mulW2 omW2 s1W2) omInvW2 (by decide)]
      rfl
    · have h1 : heckeEval (heckeMul q [(omW2, 1)] [(s0W2, 1)]) = heckeEval [(mulW2 omW2 s0W2, 1)] :=
        heckeEval_len_add q omW2 s0W2 (by decide)
      rw [heckeEval_mul_congr_left q h1, heckeEval_len_add q (mulW2 omW2 s0W2) omInvW2 (by decide)]
      rfl
  · -- Part 2
    intro R _ q qInv hqq
    exact ⟨heckeEval_invBasis_both q qInv hqq,
           fun w u hu => (heckeEval_invBasis_support_and_lead q qInv w).1 u hu,
           fun w => (heckeEval_invBasis_support_and_lead q qInv w).2⟩
  · -- Part 3: Bernstein realization
    intro R _ q qInv hqq
    have hdom_mul : ∀ (a1 b1 a2 b2 : Int), b1 ≤ a1 → b2 ≤ a2 →
        heckeEval (heckeMul q [(piW2 a1 b1, 1)] [(piW2 a2 b2, 1)]) =
          heckeEval [(piW2 (a1 + a2) (b1 + b2), 1)] := by
      intro a1 b1 a2 b2 h1 h2
      have hlen : lenW2 (mulW2 (piW2 a1 b1) (piW2 a2 b2)) = lenW2 (piW2 a1 b1) + lenW2 (piW2 a2 b2) := by
        simp only [mulW2, piW2, lenW2]; omega
      exact heckeEval_len_add q (piW2 a1 b1) (piW2 a2 b2) hlen
    have hcomm_dom : ∀ (a1 b1 a2 b2 : Int), b1 ≤ a1 → b2 ≤ a2 →
        heckeEval (heckeMul q [(piW2 a1 b1, 1)] [(piW2 a2 b2, 1)]) =
          heckeEval (heckeMul q [(piW2 a2 b2, 1)] [(piW2 a1 b1, 1)]) := by
      intro a1 b1 a2 b2 h1 h2
      rw [hdom_mul a1 b1 a2 b2 h1 h2, hdom_mul a2 b2 a1 b1 h2 h1, Int.add_comm a1 a2, Int.add_comm b1 b2]
    have hcomm_inv : ∀ (a1 b1 c1 d1 : Int), b1 ≤ a1 → d1 ≤ c1 →
        heckeEval (heckeMul q (invBasis q qInv (piW2 c1 d1)) [(piW2 a1 b1, 1)]) =
          heckeEval (heckeMul q [(piW2 a1 b1, 1)] (invBasis q qInv (piW2 c1 d1))) := by
      intro a1 b1 c1 d1 h1 h2
      -- Multiply on the left by T_{(c1,d1)} and on the right by T_{(c1,d1)}^{-1}
      have hL : heckeEval (heckeMul q [(piW2 c1 d1, 1)]
            (heckeMul q (invBasis q qInv (piW2 c1 d1)) [(piW2 a1 b1, 1)])) =
          heckeEval (heckeMul q [(piW2 c1 d1, 1)]
            (heckeMul q [(piW2 a1 b1, 1)] (invBasis q qInv (piW2 c1 d1)))) := by
        rw [← heckeEval_mul_assoc, heckeEval_mul_congr_left q (heckeEval_invBasis_both q qInv hqq _).1,
          heckeEval_mul_one_left]
        rw [← heckeEval_mul_assoc, heckeEval_mul_congr_left q (hcomm_dom c1 d1 a1 b1 h2 h1),
          heckeEval_mul_assoc, heckeEval_mul_congr_right q _ (heckeEval_invBasis_both q qInv hqq _).1,
          heckeEval_mul_one_right_list]
      calc heckeEval (heckeMul q (invBasis q qInv (piW2 c1 d1)) [(piW2 a1 b1, 1)])
          = heckeEval (heckeMul q (invBasis q qInv (piW2 c1 d1))
              (heckeMul q [(piW2 c1 d1, 1)] (heckeMul q (invBasis q qInv (piW2 c1 d1)) [(piW2 a1 b1, 1)]))) := by
            rw [← heckeEval_mul_assoc, heckeEval_mul_congr_left q (heckeEval_invBasis_both q qInv hqq _).2,
              heckeEval_mul_one_left]
        _ = heckeEval (heckeMul q (invBasis q qInv (piW2 c1 d1))
              (heckeMul q [(piW2 c1 d1, 1)] (heckeMul q [(piW2 a1 b1, 1)] (invBasis q qInv (piW2 c1 d1))))) :=
            heckeEval_mul_congr_right q _ hL
        _ = heckeEval (heckeMul q [(piW2 a1 b1, 1)] (invBasis q qInv (piW2 c1 d1))) := by
            rw [← heckeEval_mul_assoc, heckeEval_mul_congr_left q (heckeEval_invBasis_both q qInv hqq _).2,
              heckeEval_mul_one_left]
    refine ⟨hdom_mul, ?_, ?_⟩
    · intro a1 b1 c1 d1 a2 b2 c2 d2 ha1 hc1 ha2 hc2 hac hbd
      have heq_sum : piW2 (a1 + c2) (b1 + d2) = piW2 (a2 + c1) (b2 + d1) := by
        simp only [piW2, Prod.mk.injEq, true_and]; omega
      have hprod : heckeEval (heckeMul q [(piW2 a1 b1, 1)] [(piW2 c2 d2, 1)]) =
          heckeEval (heckeMul q [(piW2 a2 b2, 1)] [(piW2 c1 d1, 1)]) := by
        rw [hdom_mul a1 b1 c2 d2 ha1 hc2, hdom_mul a2 b2 c1 d1 ha2 hc1, heq_sum]
      calc heckeEval (heckeMul q [(piW2 a1 b1, 1)] (invBasis q qInv (piW2 c1 d1)))
          = heckeEval (heckeMul q (heckeMul q [(piW2 a1 b1, 1)] (invBasis q qInv (piW2 c1 d1)))
              (heckeMul q [(piW2 c2 d2, 1)] (invBasis q qInv (piW2 c2 d2)))) := by
            rw [heckeEval_mul_congr_right q _ (heckeEval_invBasis_both q qInv hqq _).1,
              heckeEval_mul_one_right_list]
        _ = heckeEval (heckeMul q
              (heckeMul q [(piW2 a1 b1, 1)] (heckeMul q (invBasis q qInv (piW2 c1 d1)) [(piW2 c2 d2, 1)]))
              (invBasis q qInv (piW2 c2 d2))) := by
            rw [← heckeEval_mul_assoc,
              heckeEval_mul_congr_left q (heckeEval_mul_assoc q [(piW2 a1 b1, 1)] _ _) _]
        _ = heckeEval (heckeMul q
              (heckeMul q [(piW2 a1 b1, 1)] (heckeMul q [(piW2 c2 d2, 1)] (invBasis q qInv (piW2 c1 d1))))
              (invBasis q qInv (piW2 c2 d2))) := by
            rw [heckeEval_mul_congr_left q (heckeEval_mul_congr_right q _ (hcomm_inv c2 d2 c1 d1 hc2 hc1))]
        _ = heckeEval (heckeMul q
              (heckeMul q (heckeMul q [(piW2 a1 b1, 1)] [(piW2 c2 d2, 1)]) (invBasis q qInv (piW2 c1 d1)))
              (invBasis q qInv (piW2 c2 d2))) := by
            rw [heckeEval_mul_congr_left q (heckeEval_mul_assoc q [(piW2 a1 b1, 1)] _ _).symm _]
        _ = heckeEval (heckeMul q
              (heckeMul q (heckeMul q [(piW2 a2 b2, 1)] [(piW2 c1 d1, 1)]) (invBasis q qInv (piW2 c1 d1)))
              (invBasis q qInv (piW2 c2 d2))) := by
            rw [heckeEval_mul_congr_left q (heckeEval_mul_congr_left q hprod _)]
        _ = heckeEval (heckeMul q [(piW2 a2 b2, 1)] (invBasis q qInv (piW2 c2 d2))) := by
            rw [heckeEval_mul_congr_left q (heckeEval_mul_assoc q [(piW2 a2 b2, 1)] _ _) _,
              heckeEval_mul_congr_left q (heckeEval_mul_congr_right q _ (heckeEval_invBasis_both q qInv hqq _).1) _,
              heckeEval_mul_congr_left q (heckeEval_mul_one_right_list q _) _]
    · intro a1 b1 c1 d1 a2 b2 c2 d2 ha1 hc1 ha2 hc2
      have hinv_prod : heckeEval (heckeMul q (invBasis q qInv (piW2 c1 d1)) (invBasis q qInv (piW2 c2 d2))) =
          heckeEval (invBasis q qInv (piW2 (c1 + c2) (d1 + d2))) := by
        have hL : heckeEval (heckeMul q [(piW2 (c1 + c2) (d1 + d2), 1)]
              (heckeMul q (invBasis q qInv (piW2 c1 d1)) (invBasis q qInv (piW2 c2 d2)))) =
            heckeEval [(piW2 0 0, 1)] := by
          have hc_eq : heckeEval [(piW2 (c1 + c2) (d1 + d2), 1)] =
              heckeEval (heckeMul q [(piW2 c2 d2, 1)] [(piW2 c1 d1, 1)]) := by
            rw [hdom_mul c2 d2 c1 d1 hc2 hc1, Int.add_comm c2 c1, Int.add_comm d2 d1]
          rw [heckeEval_mul_congr_left q hc_eq,
            heckeEval_mul_assoc,
            heckeEval_mul_congr_right q _ (heckeEval_mul_assoc q [(piW2 c1 d1, 1)] _ _).symm,
            heckeEval_mul_congr_right q _ (heckeEval_mul_congr_left q (heckeEval_invBasis_both q qInv hqq _).1 _),
            heckeEval_mul_congr_right q _ (heckeEval_mul_one_left q _),
            (heckeEval_invBasis_both q qInv hqq _).1]
        calc heckeEval (heckeMul q (invBasis q qInv (piW2 c1 d1)) (invBasis q qInv (piW2 c2 d2)))
            = heckeEval (heckeMul q (invBasis q qInv (piW2 (c1 + c2) (d1 + d2)))
                (heckeMul q [(piW2 (c1 + c2) (d1 + d2), 1)]
                  (heckeMul q (invBasis q qInv (piW2 c1 d1)) (invBasis q qInv (piW2 c2 d2))))) := by
              rw [← heckeEval_mul_assoc, heckeEval_mul_congr_left q (heckeEval_invBasis_both q qInv hqq _).2,
                heckeEval_mul_one_left]
          _ = heckeEval (invBasis q qInv (piW2 (c1 + c2) (d1 + d2))) := by
              rw [heckeEval_mul_congr_right q _ hL, heckeEval_mul_one_right_list]
      calc heckeEval (heckeMul q (heckeMul q [(piW2 a1 b1, 1)] (invBasis q qInv (piW2 c1 d1)))
            (heckeMul q [(piW2 a2 b2, 1)] (invBasis q qInv (piW2 c2 d2))))
          = heckeEval (heckeMul q [(piW2 a1 b1, 1)]
              (heckeMul q (heckeMul q (invBasis q qInv (piW2 c1 d1)) [(piW2 a2 b2, 1)])
                (invBasis q qInv (piW2 c2 d2)))) := by
            rw [heckeEval_mul_assoc,
              heckeEval_mul_congr_right q _ (heckeEval_mul_assoc q (invBasis q qInv (piW2 c1 d1)) _ _).symm]
        _ = heckeEval (heckeMul q [(piW2 a1 b1, 1)]
              (heckeMul q (heckeMul q [(piW2 a2 b2, 1)] (invBasis q qInv (piW2 c1 d1)))
                (invBasis q qInv (piW2 c2 d2)))) := by
            rw [heckeEval_mul_congr_right q _ (heckeEval_mul_congr_left q (hcomm_inv a2 b2 c1 d1 ha2 hc1) _)]
        _ = heckeEval (heckeMul q (heckeMul q [(piW2 a1 b1, 1)] [(piW2 a2 b2, 1)])
              (heckeMul q (invBasis q qInv (piW2 c1 d1)) (invBasis q qInv (piW2 c2 d2)))) := by
            rw [heckeEval_mul_congr_right q _ (heckeEval_mul_assoc q [(piW2 a2 b2, 1)] _ _),
              ← heckeEval_mul_assoc]
        _ = heckeEval (heckeMul q [(piW2 (a1 + a2) (b1 + b2), 1)]
              (invBasis q qInv (piW2 (c1 + c2) (d1 + d2)))) := by
            rw [heckeEval_mul_congr_left q (hdom_mul a1 b1 a2 b2 ha1 ha2),
              heckeEval_mul_congr_right q _ hinv_prod]
  · -- Part 4: Fundamental coweight (1, 0)
    intro R _ q qInv hqq
    have hinv10 : heckeEval (invBasis q qInv (piW2 1 0)) =
        heckeEval [(piW2 (-1) 0, qInv), (omInvW2, -(1 - qInv))] := by
      funext u
      have hstep : invBasis q qInv (piW2 1 0) =
          heckeMul q [(omInvW2, 1)] [(s1W2, qInv), (piW2 0 0, -(qInv * (q - 1)))] := by
        unfold invBasis
        have h1 : lenW2 (piW2 1 0) ≠ 0 := by decide
        have h2 : lenW2 (mulW2 s1W2 (piW2 1 0)) < lenW2 (piW2 1 0) := by decide
        rw [if_neg h1, dif_pos h2]
        have h4 : mulW2 s1W2 (piW2 1 0) = omW2 := rfl
        rw [h4]
        unfold invBasis
        have h5 : lenW2 omW2 = 0 := rfl
        rw [if_pos h5]
        rfl
      rw [hstep, heckeEval_mul_singleton, one_mul]
      unfold heckeMulBasis
      have hlen_omInv : lenW2 omInvW2 = 0 := rfl
      rw [if_pos hlen_omInv, heckeEval_shift]
      simp only [heckeEval_cons, heckeEval_nil, add_zero]
      have hcoeff : -(qInv * (q - 1)) = -(1 - qInv) := by
        rw [mul_sub, mul_one, mul_comm qInv q, hqq]
      rw [hcoeff]
      have hiff1 : mulW2 (invW2 omInvW2) u = s1W2 ↔ u = piW2 (-1) 0 := by
        constructor
        · intro h; have := congrArg (mulW2 omInvW2) h
          rw [← mulW2_assoc, mulW2_inv_right, mulW2_one_left] at this; exact this
        · intro h; subst h; rfl
      have hiff2 : mulW2 (invW2 omInvW2) u = piW2 0 0 ↔ u = omInvW2 := by
        constructor
        · intro h; have := congrArg (mulW2 omInvW2) h
          rw [← mulW2_assoc, mulW2_inv_right, mulW2_one_left, mulW2_one_right] at this; exact this
        · intro h; subst h; rfl
      by_cases h1 : u = piW2 (-1) 0
      · rw [if_pos h1, if_pos (hiff1.mpr h1), if_neg (by rw [hiff2, h1]; decide),
          if_neg (by rw [h1]; decide)]
      · by_cases h2 : u = omInvW2
        · rw [if_neg h1, if_neg (fun h => h1 (hiff1.mp h)), if_pos h2, if_pos (hiff2.mpr h2)]
        · rw [if_neg h1, if_neg (fun h => h1 (hiff1.mp h)), if_neg h2, if_neg (fun h => h2 (hiff2.mp h))]
    have hprod10 : heckeEval (heckeMul q [(piW2 1 0, 1)] [(piW2 (-1) 0, qInv), (omInvW2, -(1 - qInv))]) =
        heckeEval [(piW2 0 0, 1)] := by
      rw [← heckeEval_mul_congr_right q [(piW2 1 0, 1)] hinv10]
      exact (heckeEval_invBasis_both q qInv hqq (piW2 1 0)).1
    have hrefute : ∀ c : R,
        heckeEval (heckeMul q [(piW2 1 0, 1)] [(piW2 (-1) 0, qInv), (s1W2, -c)]) s1W2 = 1 - qInv := by
      intro c
      rw [heckeEval_mul_singleton, one_mul]
      unfold heckeMulBasis
      rw [if_neg (by decide : lenW2 (piW2 1 0) ≠ 0),
          dif_pos (by decide : lenW2 (mulW2 s1W2 (piW2 1 0)) < lenW2 (piW2 1 0))]
      have h4 : mulW2 s1W2 (piW2 1 0) = omW2 := rfl
      rw [h4]
      unfold heckeMulBasis
      have hlen_om : lenW2 omW2 = 0 := rfl
      rw [if_pos hlen_om, heckeEval_mulS1, heckeEval_shift, heckeEval_shift]
      have hd : lenW2 (mulW2 s1W2 s1W2) < lenW2 s1W2 := by decide
      rw [if_pos hd]
      have hcomp1 : mulW2 (invW2 omW2) (mulW2 s1W2 s1W2) = omInvW2 := rfl
      have hcomp2 : mulW2 (invW2 omW2) s1W2 = piW2 (-1) 0 := rfl
      rw [hcomp1, hcomp2]
      simp only [heckeEval_cons, heckeEval_nil, add_zero]
      rw [if_neg (by decide : omInvW2 ≠ piW2 (-1) 0), if_neg (by decide : omInvW2 ≠ s1W2),
        if_pos trivial, if_neg (by decide : piW2 (-1) 0 ≠ s1W2), zero_add, zero_add, add_zero,
        sub_mul, one_mul, hqq]
    refine ⟨hinv10, hprod10, hrefute, fun hq1 c heq => ?_⟩
    have h1 := congrFun heq s1W2
    rw [hrefute c] at h1
    simp only [heckeEval_cons, heckeEval_nil, add_zero, if_neg (by decide : s1W2 ≠ piW2 0 0)] at h1
    have h2 : qInv = 1 := by
      have := congrArg (fun x => x + qInv) h1
      rw [sub_add_cancel, zero_add] at this
      exact this.symm
    rw [h2, mul_one] at hqq
    exact hq1 hqq

end OMA.P_mo_425757

theorem OMA.solution : type_of% @OMA.S_mo_425757.main :=
  OMA.P_mo_425757.proof
