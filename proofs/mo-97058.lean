import OMAStatements.S_mo_97058

namespace Mo97058Proof

open OMA.S_mo_97058

/-! ## Part 0: Non-vacuity via F_3 -/

def F3Field : KField where
  α := Fin 3
  zero := ⟨0, by decide⟩
  one := ⟨1, by decide⟩
  add a b := ⟨(a.val + b.val) % 3, Nat.mod_lt _ (by decide)⟩
  neg a := ⟨(3 - a.val) % 3, Nat.mod_lt _ (by decide)⟩
  mul a b := ⟨(a.val * b.val) % 3, Nat.mod_lt _ (by decide)⟩
  inv a := a
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_left_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  mul_inv_cancel := by decide
  one_ne_zero := by decide

theorem part0 : ∃ K : KField, HasNonTrivialUnit K :=
  ⟨F3Field, ⟨⟨2, by decide⟩, ⟨(fun h => by cases h), (fun h => by cases h)⟩⟩⟩

/-! ## Field helper lemmas -/

section FieldLemmas
variable (K : KField)

theorem k_add_zero (a : K.α) : K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

theorem k_add_right_neg (a : K.α) : K.add a (K.neg a) = K.zero := by
  rw [K.add_comm, K.add_left_neg]

theorem k_mul_one (a : K.α) : K.mul a K.one = a := by
  rw [K.mul_comm, K.one_mul]

theorem k_mul_zero (a : K.α) : K.mul a K.zero = K.zero := by
  have h0 : K.add (K.mul a K.zero) (K.mul a K.zero) = K.mul a K.zero := by
    rw [← K.left_distrib, K.zero_add]
  have h1 := congrArg (K.add (K.neg (K.mul a K.zero))) h0
  rw [← K.add_assoc, K.add_left_neg, K.zero_add] at h1
  exact h1

theorem k_zero_mul (a : K.α) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm, k_mul_zero]

theorem k_neg_zero : K.neg K.zero = K.zero := by
  have h := K.add_left_neg K.zero
  rw [k_add_zero] at h
  exact h

theorem k_neg_unique (a b : K.α) (h : K.add a b = K.zero) : a = K.neg b := by
  calc a = K.add a K.zero := (k_add_zero K a).symm
    _ = K.add a (K.add b (K.neg b)) := by rw [k_add_right_neg]
    _ = K.add (K.add a b) (K.neg b) := (K.add_assoc a b (K.neg b)).symm
    _ = K.add K.zero (K.neg b) := by rw [h]
    _ = K.neg b := K.zero_add _

theorem k_mul_neg (a b : K.α) : K.mul a (K.neg b) = K.neg (K.mul a b) := by
  apply k_neg_unique
  rw [← K.left_distrib, K.add_left_neg, k_mul_zero]

theorem k_neg_mul (a b : K.α) : K.mul (K.neg a) b = K.neg (K.mul a b) := by
  rw [K.mul_comm, k_mul_neg, K.mul_comm]

theorem k_inv_mul_cancel (a : K.α) (ha : a ≠ K.zero) : K.mul (K.inv a) a = K.one := by
  rw [K.mul_comm, K.mul_inv_cancel a ha]

theorem k_mul_eq_zero_iff (a b : K.α) : K.mul a b = K.zero ↔ a = K.zero ∨ b = K.zero := by
  constructor
  · intro h
    by_cases ha : a = K.zero
    · exact Or.inl ha
    · right
      calc b = K.mul K.one b := (K.one_mul b).symm
        _ = K.mul (K.mul (K.inv a) a) b := by rw [k_inv_mul_cancel K a ha]
        _ = K.mul (K.inv a) (K.mul a b) := K.mul_assoc _ _ _
        _ = K.mul (K.inv a) K.zero := by rw [h]
        _ = K.zero := k_mul_zero K _
  · rintro (rfl | rfl)
    · exact k_zero_mul K b
    · exact k_mul_zero K a

theorem k_mul_ne_zero {a b : K.α} (ha : a ≠ K.zero) (hb : b ≠ K.zero) :
    K.mul a b ≠ K.zero := by
  intro h
  rcases (k_mul_eq_zero_iff K a b).mp h with rfl | rfl
  · exact ha rfl
  · exact hb rfl

theorem k_inv_ne_zero {a : K.α} (ha : a ≠ K.zero) : K.inv a ≠ K.zero := by
  intro h
  have h1 := K.mul_inv_cancel a ha
  rw [h, k_mul_zero] at h1
  exact K.one_ne_zero h1.symm

theorem k_sub_eq_zero_iff (a b : K.α) : ksub K a b = K.zero ↔ a = b := by
  unfold ksub
  constructor
  · intro h
    calc a = K.add a K.zero := (k_add_zero K a).symm
      _ = K.add a (K.add (K.neg b) b) := by rw [K.add_left_neg]
      _ = K.add (K.add a (K.neg b)) b := (K.add_assoc a (K.neg b) b).symm
      _ = K.add K.zero b := by rw [h]
      _ = b := K.zero_add b
  · intro h; subst h; exact k_add_right_neg K a

theorem k_eq_zero_of_mul_eq_self {lam a : K.α} (hlam1 : lam ≠ K.one) (h : K.mul lam a = a) :
    a = K.zero := by
  have h1 : K.mul (ksub K lam K.one) a = K.zero := by
    unfold ksub
    rw [K.mul_comm, K.left_distrib, K.mul_comm a lam, K.mul_comm a (K.neg K.one),
        k_neg_mul, K.one_mul, h, k_add_right_neg]
  rcases (k_mul_eq_zero_iff K (ksub K lam K.one) a).mp h1 with hsub | ha
  · exact absurd ((k_sub_eq_zero_iff K lam K.one).mp hsub) hlam1
  · exact ha

theorem k_mul_cancel_right {a b c : K.α} (hc : c ≠ K.zero) (h : K.mul a c = K.mul b c) :
    a = b := by
  calc a = K.mul a K.one := (k_mul_one K a).symm
    _ = K.mul a (K.mul c (K.inv c)) := by rw [K.mul_inv_cancel c hc]
    _ = K.mul (K.mul a c) (K.inv c) := (K.mul_assoc a c (K.inv c)).symm
    _ = K.mul (K.mul b c) (K.inv c) := by rw [h]
    _ = K.mul b (K.mul c (K.inv c)) := K.mul_assoc b c (K.inv c)
    _ = K.mul b K.one := by rw [K.mul_inv_cancel c hc]
    _ = b := k_mul_one K b

end FieldLemmas

/-! ## Part 1: Atiyah flop geometry -/

section Part1
variable (K : KField)

theorem part1a (a b c : K.α) (hc : c ≠ K.zero) :
    flopTransitionJacDet K a b c = K.neg K.one := by
  unfold flopTransitionJacDet det3x3 ksub
  simp only [k_mul_zero, k_zero_mul, k_neg_zero, k_add_zero]
  rw [k_mul_neg, k_mul_neg, ← K.mul_assoc, K.mul_inv_cancel (K.mul c c) (k_mul_ne_zero K hc hc)]

theorem projEq_refl (u v : K.α) : ProjEq K u v u v :=
  ⟨K.one, K.one_ne_zero, (K.one_mul u).symm, (K.one_mul v).symm⟩

theorem projEq_of_cross {u1 v1 u2 v2 : K.α}
    (h1 : u1 ≠ K.zero ∨ v1 ≠ K.zero)
    (h2 : u2 ≠ K.zero ∨ v2 ≠ K.zero)
    (hcross : K.mul u1 v2 = K.mul v1 u2) :
    ProjEq K u1 v1 u2 v2 := by
  rcases h1 with hu1 | hv1
  · refine ⟨K.mul u2 (K.inv u1), ?_, ?_, ?_⟩
    · intro h0
      rcases (k_mul_eq_zero_iff K u2 (K.inv u1)).mp h0 with hu2 | hinv
      · rw [hu2, k_mul_zero] at hcross
        rcases (k_mul_eq_zero_iff K u1 v2).mp hcross with hu1' | hv2
        · exact hu1 hu1'
        · rcases h2 with h | h
          · exact h hu2
          · exact h hv2
      · exact k_inv_ne_zero K hu1 hinv
    · rw [K.mul_assoc, k_inv_mul_cancel K u1 hu1, k_mul_one]
    · apply k_mul_cancel_right K hu1
      rw [K.mul_assoc, K.mul_assoc, K.mul_comm v1 u1, ← K.mul_assoc (K.inv u1) u1 v1,
          k_inv_mul_cancel K u1 hu1, K.one_mul, K.mul_comm u2 v1, ← hcross, K.mul_comm]
  · refine ⟨K.mul v2 (K.inv v1), ?_, ?_, ?_⟩
    · intro h0
      rcases (k_mul_eq_zero_iff K v2 (K.inv v1)).mp h0 with hv2 | hinv
      · rw [hv2, k_mul_zero] at hcross
        rcases (k_mul_eq_zero_iff K v1 u2).mp hcross.symm with hv1' | hu2
        · exact hv1 hv1'
        · rcases h2 with h | h
          · exact h hu2
          · exact h hv2
      · exact k_inv_ne_zero K hv1 hinv
    · apply k_mul_cancel_right K hv1
      rw [K.mul_assoc, K.mul_assoc, K.mul_comm u1 v1, ← K.mul_assoc (K.inv v1) v1 u1,
          k_inv_mul_cancel K v1 hv1, K.one_mul, K.mul_comm v2 u1, hcross, K.mul_comm]
    · rw [K.mul_assoc, k_inv_mul_cancel K v1 hv1, k_mul_one]

theorem part1b (p : ConifoldPt K) (hp : isSmoothPt K p) :
    (∃ q1 : Y1Pt K, q1.pt = p ∧ ∀ q1' : Y1Pt K, q1'.pt = p → Y1Eq K q1 q1') ∧
    (∃ q2 : Y2Pt K, q2.pt = p ∧ ∀ q2' : Y2Pt K, q2'.pt = p → Y2Eq K q2 q2') := by
  constructor
  · by_cases hxz : p.x ≠ K.zero ∨ p.z ≠ K.zero
    · refine ⟨⟨p, p.x, p.z, hxz, K.mul_comm p.x p.z, by rw [K.mul_comm p.w p.z, ← p.eq_cone, K.mul_comm]⟩, rfl, ?_⟩
      intro q' hq'
      refine ⟨hq'.symm, projEq_of_cross K hxz q'.uv_ne ?_⟩
      have heq1 := q'.eq1
      rw [hq'] at heq1
      rw [heq1, K.mul_comm]
    · have hyw : p.w ≠ K.zero ∨ p.y ≠ K.zero := by
        rcases hp with hx | hy | hz | hw
        · exact absurd (Or.inl hx) hxz
        · exact Or.inr hy
        · exact absurd (Or.inr hz) hxz
        · exact Or.inl hw
      refine ⟨⟨p, p.w, p.y, hyw, by rw [p.eq_cone, K.mul_comm], K.mul_comm p.w p.y⟩, rfl, ?_⟩
      intro q' hq'
      refine ⟨hq'.symm, projEq_of_cross K hyw q'.uv_ne ?_⟩
      have heq2 := q'.eq2
      rw [hq'] at heq2
      rw [heq2, K.mul_comm]
  · by_cases hxw : p.x ≠ K.zero ∨ p.w ≠ K.zero
    · refine ⟨⟨p, p.x, p.w, hxw, K.mul_comm p.x p.w, by rw [K.mul_comm p.y p.x, p.eq_cone]⟩, rfl, ?_⟩
      intro q' hq'
      refine ⟨hq'.symm, projEq_of_cross K hxw q'.st_ne ?_⟩
      have heq1 := q'.eq1
      rw [hq'] at heq1
      rw [heq1, K.mul_comm]
    · have hzy : p.z ≠ K.zero ∨ p.y ≠ K.zero := by
        rcases hp with hx | hy | hz | hw
        · exact absurd (Or.inl hx) hxw
        · exact Or.inr hy
        · exact Or.inl hz
        · exact absurd (Or.inr hw) hxw
      refine ⟨⟨p, p.z, p.y, hzy, by rw [p.eq_cone, K.mul_comm], K.mul_comm p.z p.y⟩, rfl, ?_⟩
      intro q' hq'
      refine ⟨hq'.symm, projEq_of_cross K hzy q'.st_ne ?_⟩
      have heq2 := q'.eq2
      rw [hq'] at heq2
      rw [heq2, K.mul_comm]

theorem part1c_char (hunit : HasNonTrivialUnit K) (q : Y1Pt K) :
    isFixedY1 K q ↔ q.pt.x = K.zero ∧ q.pt.z = K.zero := by
  constructor
  · intro hfix
    rcases hunit with ⟨lam, hlam0, hlam1⟩
    have hpt := (hfix lam hlam0).1
    have hx : K.mul lam q.pt.x = q.pt.x := congrArg ConifoldPt.x hpt
    have hz : K.mul lam q.pt.z = q.pt.z := congrArg ConifoldPt.z hpt
    exact ⟨k_eq_zero_of_mul_eq_self K hlam1 hx, k_eq_zero_of_mul_eq_self K hlam1 hz⟩
  · rintro ⟨hx, hz⟩ lam _
    refine ⟨?_, projEq_refl K q.u q.v⟩
    rcases q with ⟨⟨x, y, z, w, eq_cone⟩, u, v, uv_ne, eq1, eq2⟩
    dsimp only at hx hz
    subst hx; subst hz
    simp only [actY1, actX, k_mul_zero]

theorem part1c_conn (χ : Y1Pt K → Bool) (hχ : IsLocallyConstF1 K χ)
    (q1 q2 : Y1Pt K) (h1 : isFixedY1 K q1) (h2 : isFixedY1 K q2) :
    χ q1 = χ q2 := by
  let q_bridge : Y1Pt K :=
    ⟨conifoldOrigin K, K.one, K.one, Or.inl K.one_ne_zero,
      by simp [conifoldOrigin, k_zero_mul], by simp [conifoldOrigin, k_zero_mul]⟩
  have hto_bridge : ∀ q : Y1Pt K, isFixedY1 K q → χ q = χ q_bridge := by
    intro q hq
    let q0 : Y1Pt K :=
      ⟨conifoldOrigin K, q.u, q.v, q.uv_ne,
        by simp [conifoldOrigin, k_zero_mul], by simp [conifoldOrigin, k_zero_mul]⟩
    have hq0 : χ q = χ q0 := hχ.2.1 q hq q0 rfl (projEq_refl K q.u q.v)
    rw [hq0]
    rcases q.uv_ne with hu | hv
    · exact hχ.2.2.1 q0 q_bridge rfl rfl hu K.one_ne_zero
    · exact hχ.2.2.2 q0 q_bridge rfl rfl hv K.one_ne_zero
  rw [hto_bridge q1 h1, hto_bridge q2 h2]

theorem part1d_char (hunit : HasNonTrivialUnit K) (q : Y2Pt K) :
    isFixedY2 K q ↔ isF2Comp0 K q ∨ isF2Comp1 K q := by
  constructor
  · intro hfix
    rcases hunit with ⟨lam, hlam0, hlam1⟩
    rcases hfix lam hlam0 with ⟨hpt, c, hc0, hs, ht⟩
    have hx : q.pt.x = K.zero := k_eq_zero_of_mul_eq_self K hlam1 (congrArg ConifoldPt.x hpt)
    have hz : q.pt.z = K.zero := k_eq_zero_of_mul_eq_self K hlam1 (congrArg ConifoldPt.z hpt)
    by_cases ht0 : q.t = K.zero
    · left
      have hs0 : q.s ≠ K.zero := by
        rcases q.st_ne with h | h
        · exact h
        · exact absurd ht0 h
      have hw : q.pt.w = K.zero := by
        have h := q.eq1
        rw [ht0, k_mul_zero] at h
        rcases (k_mul_eq_zero_iff K q.pt.w q.s).mp h.symm with hw0 | hs0'
        · exact hw0
        · exact absurd hs0' hs0
      have hy : q.pt.y = K.zero := by
        have h := q.eq2
        rw [ht0, k_mul_zero] at h
        rcases (k_mul_eq_zero_iff K q.pt.y q.s).mp h.symm with hy0 | hs0'
        · exact hy0
        · exact absurd hs0' hs0
      refine ⟨?_, ht0⟩
      rcases q with ⟨⟨x, y, z, w, _⟩, _, _, _, _, _⟩
      dsimp only at hx hy hz hw
      subst hx; subst hy; subst hz; subst hw
      rfl
    · right
      have hc1 : c = K.one := by
        apply k_mul_cancel_right K ht0
        rw [K.one_mul]
        exact ht.symm
      rw [hc1, K.one_mul] at hs
      have hs0 : q.s = K.zero := k_eq_zero_of_mul_eq_self K hlam1 hs.symm
      exact ⟨hx, hz, hs0⟩
  · rintro (⟨hpt, ht0⟩ | ⟨hx, hz, hs0⟩) lam hlam0
    · refine ⟨?_, K.inv lam, k_inv_ne_zero K hlam0, ?_, ?_⟩
      · rcases q with ⟨pt, _, _, _, _, _⟩
        dsimp only at hpt; subst hpt
        unfold actY2 actX conifoldOrigin; simp only [k_mul_zero]
      · simp only [actY2]
        rw [← K.mul_assoc, k_inv_mul_cancel K lam hlam0, K.one_mul]
      · simp only [actY2, ht0, k_mul_zero]
    · refine ⟨?_, K.one, K.one_ne_zero, ?_, ?_⟩
      · rcases q with ⟨⟨x, y, z, w, _⟩, _, _, _, _, _⟩
        dsimp only at hx hz
        subst hx; subst hz
        simp only [actY2, actX, k_mul_zero]
      · simp only [actY2, hs0, k_mul_zero]
      · simp only [actY2, K.one_mul]

theorem part1d_disjoint (q : Y2Pt K) : ¬ (isF2Comp0 K q ∧ isF2Comp1 K q) := by
  rintro ⟨⟨_, ht0⟩, ⟨_, _, hs0⟩⟩
  rcases q.st_ne with hs | ht
  · exact hs hs0
  · exact ht ht0

theorem part1d_comp0 :
    ∃ q0 : Y2Pt K, isF2Comp0 K q0 ∧ ∀ q' : Y2Pt K, isF2Comp0 K q' → Y2Eq K q0 q' := by
  let q0 : Y2Pt K :=
    ⟨conifoldOrigin K, K.one, K.zero, Or.inl K.one_ne_zero,
      by simp [conifoldOrigin, k_zero_mul], by simp [conifoldOrigin, k_zero_mul]⟩
  refine ⟨q0, ⟨rfl, rfl⟩, ?_⟩
  intro q' ⟨hpt, ht0⟩
  refine ⟨hpt.symm, q'.s, ?_, (k_mul_one K q'.s).symm, ?_⟩
  · rcases q'.st_ne with hs | ht
    · exact hs
    · exact absurd ht0 ht
  · rw [ht0, k_mul_zero]

theorem part1d_comp1 (y w : K.α) :
    ∃ q1 : Y2Pt K, isF2Comp1 K q1 ∧ q1.pt.y = y ∧ q1.pt.w = w := by
  let pt : ConifoldPt K := ⟨K.zero, y, K.zero, w, by rw [k_zero_mul, k_zero_mul]⟩
  let q1 : Y2Pt K :=
    ⟨pt, K.zero, K.one, Or.inr K.one_ne_zero,
      by simp [pt, k_zero_mul, k_mul_zero], by simp [pt, k_zero_mul, k_mul_zero]⟩
  exact ⟨q1, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩

theorem part1d_inv (q1 q2 : Y2Pt K) (heq : Y2Eq K q1 q2) :
    (isF2Comp0 K q1 ↔ isF2Comp0 K q2) ∧ (isF2Comp1 K q1 ↔ isF2Comp1 K q2) := by
  rcases heq with ⟨hpt, c, hc0, hs, ht⟩
  constructor
  · constructor
    · rintro ⟨h1, ht1⟩
      exact ⟨hpt.symm.trans h1, by rw [ht, ht1, k_mul_zero]⟩
    · rintro ⟨h2, ht2⟩
      refine ⟨hpt.trans h2, ?_⟩
      rw [ht] at ht2
      rcases (k_mul_eq_zero_iff K c q1.t).mp ht2 with hc | ht1
      · exact absurd hc hc0
      · exact ht1
  · constructor
    · rintro ⟨hx1, hz1, hs1⟩
      exact ⟨by rw [← hpt]; exact hx1, by rw [← hpt]; exact hz1, by rw [hs, hs1, k_mul_zero]⟩
    · rintro ⟨hx2, hz2, hs2⟩
      refine ⟨by rw [hpt]; exact hx2, by rw [hpt]; exact hz2, ?_⟩
      rw [hs] at hs2
      rcases (k_mul_eq_zero_iff K c q1.s).mp hs2 with hc | hs1
      · exact absurd hc hc0
      · exact hs1

end Part1

/-! ## Part 2 & Part 3: Bialynicki-Birula polynomials -/

theorem part2 :
    polyEq (bbPoincare bbY1) (bbPoincare bbY2) ∧
    fixedEuler bbY1 = fixedEuler bbY2 ∧
    polyCoeff (fixedBetti bbY1) 0 ≠ polyCoeff (fixedBetti bbY2) 0 ∧
    polyCoeff (fixedBetti bbY1) 2 ≠ polyCoeff (fixedBetti bbY2) 2 := by
  refine ⟨fun k => rfl, by decide, by decide, by decide⟩

theorem polyEvalNegOne_add (p q : Poly) :
    polyEvalNegOne (polyAdd p q) = polyEvalNegOne p + polyEvalNegOne q := by
  induction p generalizing q with
  | nil => simp [polyAdd, polyEvalNegOne]
  | cons a p ih =>
    cases q with
    | nil => simp [polyAdd, polyEvalNegOne]
    | cons b q =>
      simp only [polyAdd, polyEvalNegOne]
      rw [ih q]
      omega

theorem polyEvalNegOne_shift_even (k : Nat) (p : Poly) :
    polyEvalNegOne (polyShift (2 * k) p) = polyEvalNegOne p := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h]
    simp only [polyShift, polyEvalNegOne]
    rw [ih]
    omega

theorem polyEvalNegOne_of_polyEq {p q : Poly} (h : polyEq p q) :
    polyEvalNegOne p = polyEvalNegOne q := by
  induction p generalizing q with
  | nil =>
    induction q with
    | nil => rfl
    | cons b q ihq =>
      have hb : 0 = b := h 0
      have htail : polyEq [] q := fun k => h (k + 1)
      simp only [polyEvalNegOne]
      rw [← ihq htail, ← hb]
      rfl
  | cons a p ihp =>
    cases q with
    | nil =>
      have ha : a = 0 := h 0
      have htail : polyEq p [] := fun k => h (k + 1)
      simp only [polyEvalNegOne]
      rw [ihp htail, ha]
      rfl
    | cons b q =>
      have hab : a = b := h 0
      have htail : polyEq p q := fun k => h (k + 1)
      simp only [polyEvalNegOne]
      rw [hab, ihp htail]

theorem polyEvalNegOne_bbPoincare (D : List BBComponent) :
    polyEvalNegOne (bbPoincare D) = fixedEuler D := by
  unfold fixedEuler
  induction D with
  | nil => rfl
  | cons c cs ih =>
    simp only [bbPoincare, fixedBetti]
    rw [polyEvalNegOne_add, polyEvalNegOne_add, polyEvalNegOne_shift_even, ih]

theorem polyCoeff_add (p q : Poly) (k : Nat) :
    polyCoeff (polyAdd p q) k = polyCoeff p k + polyCoeff q k := by
  induction p generalizing q k with
  | nil => simp [polyAdd, polyCoeff]
  | cons a p ih =>
    cases q with
    | nil => simp [polyAdd, polyCoeff]
    | cons b q =>
      cases k with
      | zero => rfl
      | succ k => exact ih q k

theorem fixedBetti_allIsolated (D : List BBComponent) (h : AllIsolated D) :
    polyEq (fixedBetti D) [(D.length : Int)] := by
  induction D with
  | nil =>
    intro k; cases k <;> rfl
  | cons c cs ih =>
    have hc : c.betti = [1] := h c (List.mem_cons_self ..)
    have hcs : AllIsolated cs := fun x hx => h x (List.mem_cons_of_mem c hx)
    have ih' := ih hcs
    intro k
    simp only [fixedBetti, hc, polyCoeff_add]
    rw [ih' k]
    cases k with
    | zero =>
      simp only [polyCoeff, List.length_cons]
      omega
    | succ k =>
      simp only [polyCoeff]
      omega

theorem fixedEuler_allIsolated (D : List BBComponent) (h : AllIsolated D) :
    fixedEuler D = (D.length : Int) := by
  unfold fixedEuler
  rw [polyEvalNegOne_of_polyEq (fixedBetti_allIsolated D h)]
  simp [polyEvalNegOne]

theorem part3 (D1 D2 : List BBComponent) (h : polyEq (bbPoincare D1) (bbPoincare D2)) :
    fixedEuler D1 = fixedEuler D2 ∧
    (AllIsolated D1 → AllIsolated D2 →
      D1.length = D2.length ∧ polyEq (fixedBetti D1) (fixedBetti D2)) := by
  have heuler : fixedEuler D1 = fixedEuler D2 := by
    rw [← polyEvalNegOne_bbPoincare D1, ← polyEvalNegOne_bbPoincare D2]
    exact polyEvalNegOne_of_polyEq h
  refine ⟨heuler, fun h1 h2 => ?_⟩
  have hlen_int : (D1.length : Int) = (D2.length : Int) := by
    rw [← fixedEuler_allIsolated D1 h1, ← fixedEuler_allIsolated D2 h2, heuler]
  have hlen : D1.length = D2.length := by omega
  refine ⟨hlen, fun k => ?_⟩
  rw [fixedBetti_allIsolated D1 h1 k, fixedBetti_allIsolated D2 h2 k, hlen]

end Mo97058Proof

theorem OMA.solution : type_of% @OMA.S_mo_97058.main :=
  ⟨Mo97058Proof.part0,
   fun K hunit =>
     ⟨Mo97058Proof.part1a K,
      Mo97058Proof.part1b K,
      Mo97058Proof.part1c_char K hunit,
      Mo97058Proof.part1c_conn K,
      Mo97058Proof.part1d_char K hunit,
      Mo97058Proof.part1d_disjoint K,
      Mo97058Proof.part1d_comp0 K,
      Mo97058Proof.part1d_comp1 K,
      Mo97058Proof.part1d_inv K⟩,
   Mo97058Proof.part2,
   Mo97058Proof.part3⟩
