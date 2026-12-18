import OMAStatements.S_mo_244709

namespace OMA.S_mo_244709

-- ============================================================================
-- Section 0: CRingHom / Witt2Hom basic helpers (no `ring` tactic imported)
-- ============================================================================

private lemma add_left_comm {A : Type} [CommRing A] (a b c : A) : a + (b + c) = b + (a + c) := by
  rw [← add_assoc, add_comm a b, add_assoc]

private lemma mul_left_comm {A : Type} [CommRing A] (a b c : A) : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc, mul_comm a b, mul_assoc]

private lemma my_sub_zero {A : Type} [CommRing A] (a : A) : a - 0 = a := by
  rw [sub_eq_add_neg, neg_zero, add_zero]

private lemma my_add_sub_cancel {A : Type} [CommRing A] (a b : A) : a + (b - a) = b := by
  rw [sub_eq_add_neg, add_comm b (-a), ← add_assoc, add_neg_cancel, zero_add]

private lemma my_add_sub_cancel_left {A : Type} [CommRing A] (a b : A) : (a + b) - a = b := by
  rw [sub_eq_add_neg, add_comm a b, add_assoc, add_neg_cancel, add_zero]

private lemma my_neg_add {A : Type} [CommRing A] (a b : A) : -(a + b) = -a + -b := by
  rw [neg_add_rev, add_comm]

private lemma my_eq_of_sub_eq_zero {A : Type} [CommRing A] {a b : A} (h : a - b = 0) : a = b := by
  rw [← zero_add b, ← h, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]

private lemma cringHom_map_zero {A B : Type} [CommRing A] [CommRing B] (f : CRingHom A B) :
    f.toFun 0 = 0 := by
  have h : f.toFun 0 + f.toFun 0 = f.toFun 0 + 0 := by
    rw [← f.map_add, add_zero, add_zero]
  exact add_left_cancel h

private lemma cringHom_map_neg {A B : Type} [CommRing A] [CommRing B] (f : CRingHom A B) (a : A) :
    f.toFun (-a) = -f.toFun a := by
  apply eq_neg_of_add_eq_zero_left
  rw [← f.map_add, neg_add_cancel, cringHom_map_zero]

private lemma cringHom_map_sub {A B : Type} [CommRing A] [CommRing B] (f : CRingHom A B) (a b : A) :
    f.toFun (a - b) = f.toFun a - f.toFun b := by
  rw [sub_eq_add_neg, f.map_add, cringHom_map_neg, ← sub_eq_add_neg]

private lemma cringHom_map_two {A B : Type} [CommRing A] [CommRing B] (f : CRingHom A B) :
    f.toFun 2 = 2 := by
  rw [← one_add_one_eq_two, f.map_add, f.map_one, one_add_one_eq_two]

private lemma witt2Hom_map_zero {A C : Type} [CommRing A] [CommRing C] (f : Witt2Hom A C) :
    f.toFun (witt2Zero A) = 0 := by
  have hz : witt2Add (witt2Zero A) (witt2Zero A) = witt2Zero A := by
    simp [witt2Add, witt2Zero]
  have h : f.toFun (witt2Zero A) + f.toFun (witt2Zero A) = f.toFun (witt2Zero A) + 0 := by
    rw [← f.map_add, hz, add_zero]
  exact add_left_cancel h

private lemma witt2Hom_map_neg {A C : Type} [CommRing A] [CommRing C] (f : Witt2Hom A C) (x : Witt2 A) :
    f.toFun (witt2Neg x) = -f.toFun x := by
  have hn : witt2Add (witt2Neg x) x = witt2Zero A := by
    cases x with | mk a b =>
      simp only [witt2Add, witt2Neg, witt2Zero, neg_add_cancel]
      congr 1
      rw [sub_eq_add_neg, sub_eq_add_neg, neg_mul, neg_neg, add_assoc (-b),
        add_comm (-(a * a)) b, ← add_assoc (-b) b, neg_add_cancel, zero_add, neg_add_cancel]
  apply eq_neg_of_add_eq_zero_left
  rw [← f.map_add, hn, witt2Hom_map_zero]

private lemma cringHom_ext {A B : Type} [CommRing A] [CommRing B] {f g : CRingHom A B}
    (h : ∀ a, f.toFun a = g.toFun a) : f = g := by
  cases f; cases g; congr; exact funext h

private lemma algHom_ext {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    {sB : CRingHom A B} {sC : CRingHom A C} {f g : AlgHom sB sC}
    (h : ∀ b, f.hom.toFun b = g.hom.toFun b) : f = g := by
  cases f; cases g; congr; exact cringHom_ext h

private lemma witt2Hom_ext {A C : Type} [CommRing A] [CommRing C] {f g : Witt2Hom A C}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr; exact funext h

private lemma witt2AlgHom_ext {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    {sB : CRingHom A B} {α : Witt2Hom A C} {f g : Witt2AlgHom sB α}
    (h : ∀ x, f.hom.toFun x = g.hom.toFun x) : f = g := by
  cases f; cases g; congr; exact witt2Hom_ext h

-- ============================================================================
-- Section 1: Part (1) — First-principles construction of W_2
-- ============================================================================

private lemma isWitt2CommRing (A : Type) [CommRing A] : IsWitt2CommRing A := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- add_assoc
    rintro ⟨a0, a1⟩ ⟨b0, b1⟩ ⟨c0, c1⟩
    simp only [witt2Add]
    congr 1
    · exact add_assoc a0 b0 c0
    · rw [add_mul, mul_add]
      simp only [sub_eq_add_neg, my_neg_add, add_assoc]
      rw [add_comm (-(a0 * c0)) (-(b0 * c0)), add_left_comm (-(a0 * b0)) c1,
        add_left_comm (-(a0 * b0)) (-(b0 * c0))]
  · -- add_comm
    rintro ⟨a0, a1⟩ ⟨b0, b1⟩
    simp only [witt2Add, add_comm a0 b0, add_comm a1 b1, mul_comm a0 b0]
  · -- zero_add
    rintro ⟨a0, a1⟩
    simp [witt2Add, witt2Zero, my_sub_zero]
  · -- neg_add
    rintro ⟨a0, a1⟩
    simp only [witt2Add, witt2Neg, witt2Zero, neg_add_cancel]
    congr 1
    rw [sub_eq_add_neg, sub_eq_add_neg, neg_mul, neg_neg, add_assoc (-a1),
      add_comm (-(a0 * a0)) a1, ← add_assoc (-a1) a1, neg_add_cancel, zero_add, neg_add_cancel]
  · -- mul_assoc
    rintro ⟨a0, a1⟩ ⟨b0, b1⟩ ⟨c0, c1⟩
    simp only [witt2Mul]
    congr 1
    · exact mul_assoc a0 b0 c0
    · simp only [mul_add, add_mul, mul_assoc]
      have h2 : ∀ u v : A, 2 * u * v = 2 * (u * v) := fun u v => mul_assoc 2 u v
      have h1 : a0 * (b0 * (a0 * (b0 * c1))) = a0 * (a0 * (b0 * (b0 * c1))) := by
        rw [mul_left_comm b0 a0]
      have h3 : c0 * (c0 * (a0 * (a0 * b1))) = a0 * (a0 * (c0 * (c0 * b1))) := by
        rw [mul_left_comm c0 a0, mul_left_comm c0 a0, mul_left_comm c0 a0, mul_left_comm c0 a0]
      have h4 : c0 * (c0 * (b0 * (b0 * a1))) = b0 * (b0 * (c0 * (c0 * a1))) := by
        rw [mul_left_comm c0 b0, mul_left_comm c0 b0, mul_left_comm c0 b0, mul_left_comm c0 b0]
      have h5 : c0 * (c0 * (2 * (a1 * b1))) = 2 * (a1 * (c0 * (c0 * b1))) := by
        rw [mul_left_comm c0 2, mul_left_comm c0 2, mul_left_comm c0 a1, mul_left_comm c0 a1]
      have h6 : 2 * (a0 * (a0 * (b1 * c1))) = a0 * (a0 * (2 * (b1 * c1))) := by
        rw [mul_left_comm 2 a0, mul_left_comm 2 a0]
      have h7 : 2 * (b0 * (b0 * (a1 * c1))) = 2 * (a1 * (b0 * (b0 * c1))) := by
        rw [mul_left_comm b0 a1, mul_left_comm b0 a1]
      have h8 : 2 * (2 * (a1 * (b1 * c1))) = 2 * (a1 * (2 * (b1 * c1))) := by
        rw [mul_left_comm 2 a1]
      have h4r : b0 * (c0 * (b0 * (c0 * a1))) = b0 * (b0 * (c0 * (c0 * a1))) := by
        rw [mul_left_comm c0 b0]
      rw [h1, h3, h4, h4r, h5, h6, h7, h8]
      simp only [add_assoc]
      rw [add_left_comm (2 * (a1 * (c0 * (c0 * b1)))) (a0 * (a0 * (2 * (b1 * c1))))]
      rw [add_left_comm (b0 * (b0 * (c0 * (c0 * a1)))) (a0 * (a0 * (2 * (b1 * c1))))]
      rw [add_left_comm (2 * (a1 * (c0 * (c0 * b1)))) (2 * (a1 * (b0 * (b0 * c1))))]
  · -- mul_comm
    rintro ⟨a0, a1⟩ ⟨b0, b1⟩
    simp only [witt2Mul, mul_comm a0 b0, mul_comm a1 b1, add_comm (a0 * a0 * b1)]
  · -- one_mul
    rintro ⟨a0, a1⟩
    simp [witt2Mul, witt2One]
  · -- left_distrib
    rintro ⟨a0, a1⟩ ⟨b0, b1⟩ ⟨c0, c1⟩
    simp only [witt2Mul, witt2Add]
    congr 1
    · exact mul_add a0 b0 c0
    · simp only [mul_add, add_mul, mul_sub, two_mul, mul_assoc]
      have hbc : b0 * (c0 * a1) = c0 * (b0 * a1) := mul_left_comm b0 c0 a1
      have h1 : a0 * (b0 * (a0 * c0)) = a0 * (a0 * (b0 * c0)) := by rw [mul_left_comm b0 a0]
      rw [hbc, h1]
      simp only [sub_eq_add_neg, my_neg_add, add_assoc]
      -- Both sides are sums of the exact same 9 terms in A:
      -- a0*(a0*b1), a0*(a0*c1), -(a0*(a0*(b0*c0))), b0*(b0*a1), c0*(b0*a1), c0*(b0*a1), c0*(c0*a1),
      -- a1*b1, a1*c1, -(a1*(b0*c0)), a1*b1, a1*c1, -(a1*(b0*c0))
      -- Cancel -(a1*(b0*c0)) with c0*(b0*a1) on LHS!
      have hcancel : c0 * (b0 * a1) + -(a1 * (b0 * c0)) = 0 := by
        rw [mul_comm a1 (b0 * c0), mul_assoc, hbc, add_neg_cancel]
      have hmid : c0 * (b0 * a1) + (c0 * (b0 * a1) + (c0 * (c0 * a1) +
          (a1 * b1 + (a1 * b1 + (a1 * c1 + (a1 * c1 + (-(a1 * (b0 * c0)) + -(a1 * (b0 * c0))))))))) =
          c0 * (c0 * a1) + (a1 * b1 + (a1 * b1 + (a1 * c1 + a1 * c1))) := by
        have hstep : ∀ x y : A, c0 * (b0 * a1) + (x + (-(a1 * (b0 * c0)) + y)) = x + y := fun x y => by
          rw [add_left_comm (c0 * (b0 * a1)) x, ← add_assoc (c0 * (b0 * a1)), hcancel, zero_add]
        have hstep2 : ∀ x : A, c0 * (b0 * a1) + (x + -(a1 * (b0 * c0))) = x := fun x => by
          rw [add_left_comm (c0 * (b0 * a1)) x, hcancel, add_zero]
        rw [add_left_comm (c0 * (b0 * a1)) (c0 * (c0 * a1)),
            add_left_comm (c0 * (b0 * a1)) (a1 * b1),
            add_left_comm (c0 * (b0 * a1)) (a1 * b1),
            add_left_comm (c0 * (b0 * a1)) (a1 * c1),
            add_left_comm (c0 * (b0 * a1)) (a1 * c1),
            ← add_assoc (c0 * (b0 * a1)) (-(a1 * (b0 * c0))), hcancel, zero_add]
        rw [add_left_comm (c0 * (b0 * a1)) (c0 * (c0 * a1)),
            add_left_comm (c0 * (b0 * a1)) (a1 * b1),
            add_left_comm (c0 * (b0 * a1)) (a1 * b1),
            add_left_comm (c0 * (b0 * a1)) (a1 * c1),
            add_left_comm (c0 * (b0 * a1)) (a1 * c1),
            hcancel, add_zero]
      rw [hmid]
      rw [add_left_comm (-(a0 * (a0 * (b0 * c0)))) (b0 * (b0 * a1))]
      rw [add_left_comm (a0 * (a0 * c1)) (b0 * (b0 * a1))]
      rw [add_left_comm (c0 * (c0 * a1)) (a1 * b1)]
      rw [add_left_comm (-(a0 * (a0 * (b0 * c0)))) (a1 * b1)]
      rw [add_left_comm (a0 * (a0 * c1)) (a1 * b1)]
      rw [add_left_comm (c0 * (c0 * a1)) (a1 * b1)]
      rw [add_left_comm (-(a0 * (a0 * (b0 * c0)))) (a1 * b1)]
      rw [add_left_comm (a0 * (a0 * c1)) (a1 * b1)]
      rw [add_left_comm (-(a0 * (a0 * (b0 * c0)))) (c0 * (c0 * a1))]
      rw [add_left_comm (-(a0 * (a0 * (b0 * c0)))) (a1 * c1)]
      rw [add_comm (-(a0 * (a0 * (b0 * c0)))) (a1 * c1)]

private lemma part1 (A : Type) [CommRing A] :
    IsWitt2CommRing A ∧
    (∀ (B : Type) [CommRing B] (f : CRingHom A B),
      witt2Map f (witt2One A) = witt2One B ∧
      (∀ x y, witt2Map f (witt2Add x y) = witt2Add (witt2Map f x) (witt2Map f y)) ∧
      (∀ x y, witt2Map f (witt2Mul x y) = witt2Mul (witt2Map f x) (witt2Map f y))) ∧
    (∀ x y : Witt2 A,
      witt2Trunc (witt2Add x y) = witt2Trunc x + witt2Trunc y ∧
      witt2Trunc (witt2Mul x y) = witt2Trunc x * witt2Trunc y ∧
      witt2Ghost1 (witt2Add x y) = witt2Ghost1 x + witt2Ghost1 y ∧
      witt2Ghost1 (witt2Mul x y) = witt2Ghost1 x * witt2Ghost1 y) ∧
    (∀ x : Witt2 A, witt2Trunc x = 0 ↔ ∃ a : A, witt2Versch a = x) ∧
    ((2 : A) = 0 → ∀ a b : A, witt2Mul (witt2Versch a) (witt2Versch b) = witt2Zero A) := by
  refine ⟨isWitt2CommRing A, ?_, ?_, ?_, ?_⟩
  · intro B _ f
    refine ⟨?_, ?_, ?_⟩
    · simp [witt2Map, witt2One, f.map_one, cringHom_map_zero]
    · rintro ⟨a0, a1⟩ ⟨b0, b1⟩
      simp [witt2Map, witt2Add, f.map_add, cringHom_map_sub, f.map_mul]
    · rintro ⟨a0, a1⟩ ⟨b0, b1⟩
      simp [witt2Map, witt2Mul, f.map_add, f.map_mul, cringHom_map_two]
  · rintro ⟨a0, a1⟩ ⟨b0, b1⟩
    refine ⟨rfl, rfl, ?_, ?_⟩
    · simp only [witt2Ghost1, witt2Add, mul_add, add_mul, mul_sub, two_mul]
      rw [mul_comm b0 a0]
      simp only [sub_eq_add_neg, my_neg_add, add_assoc]
      have hc : a0 * b0 + -(a0 * b0) = 0 := add_neg_cancel _
      rw [add_left_comm (a0 * b0) (b0 * b0), add_left_comm (a0 * b0) a1, add_left_comm (a0 * b0) a1,
          add_left_comm (a0 * b0) b1, add_left_comm (a0 * b0) b1,
          ← add_assoc (a0 * b0) (-(a0 * b0)), hc, zero_add]
      rw [add_left_comm (a0 * b0) (b0 * b0), add_left_comm (a0 * b0) a1, add_left_comm (a0 * b0) a1,
          add_left_comm (a0 * b0) b1, add_left_comm (a0 * b0) b1,
          hc, add_zero]
      rw [add_left_comm (b0 * b0) a1, add_left_comm (b0 * b0) a1]
    · simp only [witt2Ghost1, witt2Mul, mul_add, add_mul, mul_assoc]
      have h1 : a0 * (b0 * (a0 * b0)) = a0 * (a0 * (b0 * b0)) := by rw [mul_left_comm b0 a0]
      have h2 : 2 * (a0 * (a0 * b1)) = a0 * (a0 * (2 * b1)) := by
        rw [mul_left_comm 2 a0, mul_left_comm 2 a0]
      have h3 : 2 * (b0 * (b0 * a1)) = 2 * (a1 * (b0 * b0)) := by
        rw [← mul_assoc b0 b0 a1, mul_comm (b0 * b0) a1]
      have h4 : 2 * (2 * (a1 * b1)) = 2 * (a1 * (2 * b1)) := by
        rw [mul_left_comm 2 a1]
      rw [h1, h2, h3, h4]
      simp only [add_assoc]
      rw [add_left_comm (a0 * (a0 * (2 * b1))) (2 * (a1 * (b0 * b0)))]
  · intro x
    constructor
    · intro h
      refine ⟨x.c1, ?_⟩
      cases x; simp_all [witt2Versch, witt2Trunc]
    · rintro ⟨a, rfl⟩
      rfl
  · intro h2 a b
    simp [witt2Mul, witt2Versch, witt2Zero, h2]

-- ============================================================================
-- Section 2: Part (2) — Characteristic-2 formally étale regime
-- ============================================================================

-- Idempotent lifting & uniqueness modulo a square-zero ideal
private lemma idem_lift {C Cbar : Type} [CommRing C] [CommRing Cbar]
    (q : CRingHom C Cbar) (q_surj : ∀ y : Cbar, ∃ c : C, q.toFun c = y)
    (sq_zero : ∀ c d : C, q.toFun c = 0 → q.toFun d = 0 → c * d = 0)
    (e : Cbar) (he : e * e = e) :
    (∃ f : C, f * f = f ∧ q.toFun f = e) ∧
    (∀ f₁ f₂ : C, f₁ * f₁ = f₁ → f₂ * f₂ = f₂ → q.toFun f₁ = e → q.toFun f₂ = e → f₁ = f₂) := by
  constructor
  · obtain ⟨c, hc⟩ := q_surj e
    let δ : C := c * c - c
    have hqδ : q.toFun δ = 0 := by
      simp only [δ, cringHom_map_sub, q.map_mul, hc, he, sub_self]
    have hδ2 : δ * δ = 0 := sq_zero δ δ hqδ hqδ
    -- f = c + (1 - 2*c) * δ
    let f : C := c + (1 - 2 * c) * δ
    refine ⟨f, ?_, ?_⟩
    · have hf2 : f * f - f = 0 := by
        -- Easier: compute f * f directly!
        have h1 : f * f = c * c + 2 * c * ((1 - 2 * c) * δ) + (1 - 2 * c) * (1 - 2 * c) * (δ * δ) := by
          have hcomm : (1 - 2 * c) * δ * c = c * ((1 - 2 * c) * δ) := mul_comm _ _
          have hsqd : (1 - 2 * c) * δ * ((1 - 2 * c) * δ) = (1 - 2 * c) * (1 - 2 * c) * (δ * δ) := by
            rw [mul_assoc, mul_left_comm δ (1 - 2 * c), ← mul_assoc]
          calc f * f = (c + (1 - 2 * c) * δ) * (c + (1 - 2 * c) * δ) := rfl
            _ = c * c + c * ((1 - 2 * c) * δ) + ((1 - 2 * c) * δ * c + (1 - 2 * c) * δ * ((1 - 2 * c) * δ)) := by
              rw [add_mul, mul_add, mul_add]
            _ = c * c + (c * ((1 - 2 * c) * δ) + c * ((1 - 2 * c) * δ)) + (1 - 2 * c) * (1 - 2 * c) * (δ * δ) := by
              rw [hcomm, hsqd, add_assoc, ← add_assoc (c * ((1 - 2 * c) * δ)), ← add_assoc]
            _ = c * c + 2 * c * ((1 - 2 * c) * δ) + (1 - 2 * c) * (1 - 2 * c) * (δ * δ) := by
              rw [← add_mul c c, ← two_mul c]
        -- Even simpler: (c * c - c) = δ, so f * f - f = δ + (2*c - 1)*(1 - 2*c)*δ + (1 - 2*c)^2 * δ^2
        -- Wait: 2*c*(1-2*c) = (2*c - 1)*(1-2*c) + (1-2*c)
        -- And (2*c - 1)*(1-2*c)*δ = (4*c - 4*c^2 - 1)*δ = (-4*δ - 1)*δ = -δ!
        -- So δ + (-δ) + 0 = 0!
        have h4 : (2 * c - 1) * (1 - 2 * c) * δ = -δ := by
          have hexp : (2 * c - 1) * (1 - 2 * c) = -((2 + 2) * δ) - 1 := by
            simp only [δ, sub_mul, mul_sub, mul_one, one_mul]
            have h22 : (2 : C) * c * (2 * c) = (2 + 2) * (c * c) := by
              rw [mul_assoc 2 c (2 * c), mul_left_comm c 2 c, ← mul_assoc 2 2, two_mul (2 : C)]
            have h4c : ((2 : C) + 2) * c = 2 * c + 2 * c := add_mul 2 2 c
            rw [h22, h4c]
            simp only [sub_eq_add_neg, my_neg_add, neg_neg, add_assoc]
            rw [add_left_comm (-1) (-((2 + 2) * (c * c))), add_comm (-1) (2 * c),
                add_left_comm (2 * c) (-((2 + 2) * (c * c)))]
          rw [hexp, sub_mul, neg_mul, one_mul, mul_assoc, hδ2, mul_zero, neg_zero, zero_sub]
        have hdiff : f * f - f = δ + (2 * c - 1) * (1 - 2 * c) * δ + (1 - 2 * c) * (1 - 2 * c) * (δ * δ) := by
          rw [h1]
          have hsub : (2 * c - 1) * (1 - 2 * c) * δ = 2 * c * ((1 - 2 * c) * δ) + -((1 - 2 * c) * δ) := by
            rw [sub_mul, one_mul, sub_mul, sub_eq_add_neg, mul_assoc]
          rw [hsub, sub_eq_add_neg (c * c + _ + _)]
          change c * c + 2 * c * ((1 - 2 * c) * δ) + (1 - 2 * c) * (1 - 2 * c) * (δ * δ) + -(c + (1 - 2 * c) * δ) =
            (c * c - c) + (2 * c * ((1 - 2 * c) * δ) + -((1 - 2 * c) * δ)) + (1 - 2 * c) * (1 - 2 * c) * (δ * δ)
          rw [sub_eq_add_neg (c * c) c, my_neg_add]
          simp only [add_assoc]
          rw [add_left_comm ((1 - 2 * c) * (1 - 2 * c) * (δ * δ)) (-c)]
          rw [add_left_comm (2 * c * ((1 - 2 * c) * δ)) (-c)]
          rw [add_comm ((1 - 2 * c) * (1 - 2 * c) * (δ * δ)) (-((1 - 2 * c) * δ))]
        rw [hdiff, h4, hδ2, mul_zero, add_zero, add_neg_cancel]
      exact my_eq_of_sub_eq_zero hf2
    · simp only [f, q.map_add, q.map_mul, hqδ, mul_zero, add_zero, hc]
  · intro f₁ f₂ hf₁ hf₂ hq₁ hq₂
    let d : C := f₁ - f₂
    have hqd : q.toFun d = 0 := by
      simp [d, cringHom_map_sub, hq₁, hq₂]
    have hd2 : d * d = 0 := sq_zero d d hqd hqd
    have h1 : (1 - 2 * f₂) * d = 0 := by
      have hexp : (1 - 2 * f₂) * d = d - (f₁ + f₂) * d + d * d := by
        simp only [d, sub_mul, mul_sub, add_mul, one_mul, two_mul]
        simp only [sub_eq_add_neg, my_neg_add, neg_neg, add_assoc]
        have hc1 : -(f₁ * f₁) + f₁ * f₁ = 0 := neg_add_cancel _
        have hc2 : f₁ * f₂ + -(f₁ * f₂) = 0 := add_neg_cancel _
        rw [add_left_comm (f₁ * f₂) (f₂ * f₂), add_left_comm (f₁ * f₂) (f₁ * f₁),
          add_left_comm (f₁ * f₂) (-(f₂ * f₁)), ← add_assoc (f₁ * f₂) (-(f₁ * f₂)), hc2, zero_add]
        rw [add_left_comm (-(f₁ * f₁)) (-(f₂ * f₁)), add_left_comm (-(f₁ * f₁)) (f₂ * f₂),
          ← add_assoc (-(f₁ * f₁)) (f₁ * f₁), hc1, zero_add]
        rw [add_left_comm (f₂ * f₂) (-(f₂ * f₁))]
        rw [add_left_comm (-(f₂ * f₁)) (-f₂), add_left_comm (-(f₂ * f₁)) (-f₂)]
      have hfd : (f₁ + f₂) * d = d := by
        simp only [d, add_mul, mul_sub, hf₁, hf₂, mul_comm f₂ f₁]
        simp only [sub_eq_add_neg, my_neg_add, add_assoc]
        rw [← add_assoc (f₁ * f₂) (-(f₁ * f₂)), add_neg_cancel, zero_add]
      rw [hexp, hfd, sub_self, zero_add, hd2]
    have hsq : (1 - 2 * f₂) * (1 - 2 * f₂) = 1 := by
      simp only [sub_mul, mul_sub, one_mul, mul_one, two_mul, mul_add, add_mul, hf₂]
      simp only [sub_eq_add_neg, my_neg_add, neg_neg, add_assoc]
      rw [← add_assoc (-f₂) f₂, neg_add_cancel, zero_add]
      rw [← add_assoc (-f₂) f₂, neg_add_cancel, zero_add]
      rw [← add_assoc (-f₂) f₂, neg_add_cancel, zero_add]
      rw [neg_add_cancel, add_zero]
    have hd0 : d = 0 := by
      calc d = 1 * d := (one_mul d).symm
        _ = (1 - 2 * f₂) * (1 - 2 * f₂) * d := by rw [hsq]
        _ = (1 - 2 * f₂) * ((1 - 2 * f₂) * d) := mul_assoc _ _ _
        _ = 0 := by rw [h1, mul_zero]
    exact my_eq_of_sub_eq_zero hd0

private lemma prod2Diag_formallyEtale (A : Type) [CommRing A] :
    IsWitt2FormallyEtale (prod2Diag A) := by
  intro C Cbar _ _ α sCbar red ψ
  let e : Prod2 A := ⟨1, 0⟩
  have he : e * e = e := by change Prod2.mk (1 * 1) (0 * 0) = ⟨1, 0⟩; simp
  have hψe : ψ.hom.toFun e * ψ.hom.toFun e = ψ.hom.toFun e := by rw [← ψ.hom.map_mul, he]
  obtain ⟨⟨f, hf2, hqf⟩, huniq⟩ := idem_lift red.q red.q_surj red.sq_zero (ψ.hom.toFun e) hψe
  have hf_orth : f * (1 - f) = 0 := by rw [mul_sub, mul_one, hf2, sub_self]
  have hf_compl : (1 - f) * (1 - f) = 1 - f := by
    rw [sub_mul, one_mul, mul_sub, mul_one, hf2, sub_self, my_sub_zero]
  have hdecomp : ∀ x : Witt2 (Prod2 A),
      x = witt2Add (witt2Mul (witt2Map (prod2Diag A) ⟨x.c0.fst, x.c1.fst⟩) ⟨e, 0⟩)
        (witt2Mul (witt2Map (prod2Diag A) ⟨x.c0.snd, x.c1.snd⟩) ⟨⟨0, 1⟩, 0⟩) := by
    rintro ⟨⟨a0, b0⟩, ⟨a1, b1⟩⟩
    simp only [witt2Add, witt2Mul, witt2Map, prod2Diag, e, mul_zero, add_zero, zero_add]
    change Witt2.mk (Prod2.mk a0 b0) (Prod2.mk a1 b1) =
      Witt2.mk (Prod2.mk (a0 * 1 + b0 * 0) (a0 * 0 + b0 * 1))
        (Prod2.mk (1 * 1 * a1 + 0 * 0 * b1 + -(a0 * 1 * (b0 * 0)))
          (0 * 0 * a1 + 1 * 1 * b1 + -(a0 * 0 * (b0 * 1))))
    simp
  -- Existence: φ(⟨⟨a0, b0⟩, ⟨a1, b1⟩⟩) = α(⟨a0, a1⟩) * f + α(⟨b0, b1⟩) * (1 - f)
  let φHom : Witt2Hom (Prod2 A) C :=
    { toFun := fun x => α.toFun ⟨x.c0.fst, x.c1.fst⟩ * f + α.toFun ⟨x.c0.snd, x.c1.snd⟩ * (1 - f)
      map_one := by
        change α.toFun (witt2One A) * f + α.toFun (witt2One A) * (1 - f) = 1
        rw [α.map_one, one_mul, one_mul, my_add_sub_cancel]
      map_add := fun x y => by
        have h1 : (⟨(witt2Add x y).c0.fst, (witt2Add x y).c1.fst⟩ : Witt2 A) =
            witt2Add ⟨x.c0.fst, x.c1.fst⟩ ⟨y.c0.fst, y.c1.fst⟩ := by
          simp [witt2Add, sub_eq_add_neg]; exact ⟨rfl, rfl⟩
        have h2 : (⟨(witt2Add x y).c0.snd, (witt2Add x y).c1.snd⟩ : Witt2 A) =
            witt2Add ⟨x.c0.snd, x.c1.snd⟩ ⟨y.c0.snd, y.c1.snd⟩ := by
          simp [witt2Add, sub_eq_add_neg]; exact ⟨rfl, rfl⟩
        rw [h1, h2, α.map_add, α.map_add, add_mul, add_mul]
        simp only [add_assoc]
        rw [add_left_comm (α.toFun ⟨y.c0.fst, y.c1.fst⟩ * f)]
      map_mul := fun x y => by
        have h1 : (⟨(witt2Mul x y).c0.fst, (witt2Mul x y).c1.fst⟩ : Witt2 A) =
            witt2Mul ⟨x.c0.fst, x.c1.fst⟩ ⟨y.c0.fst, y.c1.fst⟩ := by
          simp [witt2Mul, two_mul]; exact ⟨rfl, rfl⟩
        have h2 : (⟨(witt2Mul x y).c0.snd, (witt2Mul x y).c1.snd⟩ : Witt2 A) =
            witt2Mul ⟨x.c0.snd, x.c1.snd⟩ ⟨y.c0.snd, y.c1.snd⟩ := by
          simp [witt2Mul, two_mul]; exact ⟨rfl, rfl⟩
        rw [h1, h2, α.map_mul, α.map_mul]
        let a1 := α.toFun ⟨x.c0.fst, x.c1.fst⟩
        let a2 := α.toFun ⟨y.c0.fst, y.c1.fst⟩
        let b1 := α.toFun ⟨x.c0.snd, x.c1.snd⟩
        let b2 := α.toFun ⟨y.c0.snd, y.c1.snd⟩
        change a1 * a2 * f + b1 * b2 * (1 - f) = (a1 * f + b1 * (1 - f)) * (a2 * f + b2 * (1 - f))
        rw [add_mul, mul_add, mul_add]
        have ht1 : a1 * f * (a2 * f) = a1 * a2 * f := by
          rw [mul_assoc, mul_left_comm f a2, hf2, ← mul_assoc]
        have ht2 : a1 * f * (b2 * (1 - f)) = 0 := by
          rw [mul_assoc, mul_left_comm f b2, hf_orth, mul_zero, mul_zero]
        have ht3 : b1 * (1 - f) * (a2 * f) = 0 := by
          rw [mul_assoc, mul_left_comm (1 - f) a2, mul_comm (1 - f) f, hf_orth, mul_zero, mul_zero]
        have ht4 : b1 * (1 - f) * (b2 * (1 - f)) = b1 * b2 * (1 - f) := by
          rw [mul_assoc, mul_left_comm (1 - f) b2, hf_compl, ← mul_assoc]
        rw [ht1, ht2, ht3, ht4, add_zero, zero_add] }
  let φ : Witt2AlgHom (prod2Diag A) α :=
    { hom := φHom
      commutes := fun x => by
        change α.toFun x * f + α.toFun x * (1 - f) = α.toFun x
        rw [← mul_add, my_add_sub_cancel, mul_one] }
  refine ⟨⟨φ, ?_⟩, ?_⟩
  · intro x
    change red.q.toFun (α.toFun ⟨x.c0.fst, x.c1.fst⟩ * f + α.toFun ⟨x.c0.snd, x.c1.snd⟩ * (1 - f)) =
      ψ.hom.toFun x.c0
    rw [red.q.map_add, red.q.map_mul, red.q.map_mul, red.q_compat, red.q_compat,
      cringHom_map_sub, red.q.map_one, hqf]
    have hx0 : x.c0 = (prod2Diag A).toFun x.c0.fst * e + (prod2Diag A).toFun x.c0.snd * (1 - e) := by
      rw [sub_eq_add_neg]
      change Prod2.mk x.c0.fst x.c0.snd =
        Prod2.mk (x.c0.fst * 1 + x.c0.snd * (1 + -1)) (x.c0.fst * 0 + x.c0.snd * (1 + -0))
      simp
    have hψx : ψ.hom.toFun x.c0 =
        sCbar.toFun x.c0.fst * ψ.hom.toFun e + sCbar.toFun x.c0.snd * (1 - ψ.hom.toFun e) := by
      calc ψ.hom.toFun x.c0
          = ψ.hom.toFun ((prod2Diag A).toFun x.c0.fst * e + (prod2Diag A).toFun x.c0.snd * (1 - e)) :=
            congrArg ψ.hom.toFun hx0
        _ = sCbar.toFun x.c0.fst * ψ.hom.toFun e + sCbar.toFun x.c0.snd * (1 - ψ.hom.toFun e) := by
            rw [ψ.hom.map_add, ψ.hom.map_mul, ψ.hom.map_mul, ψ.commutes, ψ.commutes,
              cringHom_map_sub, ψ.hom.map_one]
    exact hψx.symm
  · intro φ₁ φ₂ h₁ h₂
    have hE_idem : witt2Mul (⟨e, 0⟩ : Witt2 (Prod2 A)) ⟨e, 0⟩ = ⟨e, 0⟩ := by
      simp [witt2Mul, he]
    have hE_compl : witt2Add (witt2One (Prod2 A)) (witt2Neg ⟨e, 0⟩) = ⟨⟨0, 1⟩, 0⟩ := by
      simp only [witt2Add, witt2One, witt2Neg, e, sub_eq_add_neg]
      change Witt2.mk (Prod2.mk (1 + -1) (1 + -0))
        (Prod2.mk (0 + (-0 + -(1 * 1)) + -(1 * -1)) (0 + (-0 + -(0 * 0)) + -(1 * -0))) =
        Witt2.mk (Prod2.mk 0 1) (Prod2.mk 0 0)
      simp
    have hf1_eq : φ₁.hom.toFun ⟨e, 0⟩ = φ₂.hom.toFun ⟨e, 0⟩ := by
      apply huniq
      · rw [← φ₁.hom.map_mul, hE_idem]
      · rw [← φ₂.hom.map_mul, hE_idem]
      · exact h₁ ⟨e, 0⟩
      · exact h₂ ⟨e, 0⟩
    apply witt2AlgHom_ext
    intro x
    rw [hdecomp x, φ₁.hom.map_add, φ₁.hom.map_mul, φ₁.hom.map_mul,
      φ₂.hom.map_add, φ₂.hom.map_mul, φ₂.hom.map_mul,
      φ₁.commutes, φ₁.commutes, φ₂.commutes, φ₂.commutes, hf1_eq]
    have h12 : φ₁.hom.toFun ⟨⟨0, 1⟩, 0⟩ = φ₂.hom.toFun ⟨⟨0, 1⟩, 0⟩ := by
      rw [← hE_compl, φ₁.hom.map_add, φ₁.hom.map_one, witt2Hom_map_neg,
        φ₂.hom.map_add, φ₂.hom.map_one, witt2Hom_map_neg, hf1_eq]
    rw [h12]

private lemma part2_adj (A : Type) [CommRing A]
    (B C Cbar : Type) [CommRing B] [CommRing C] [CommRing Cbar]
    (sB : CRingHom A B) (α : Witt2Hom A C) (sCbar : CRingHom A Cbar)
    (red : SqZeroReduction α sCbar)
    (het : IsWitt2FormallyEtale sB)
    (hV : ∀ (φ : Witt2AlgHom sB α) (b : B), red.q.toFun (φ.hom.toFun (witt2Versch b)) = 0) :
    ∃ (toR : Witt2AlgHom sB α → AlgHom sB sCbar),
      (∀ φ b, (toR φ).hom.toFun b = red.q.toFun (φ.hom.toFun ⟨b, 0⟩)) ∧
      (∀ ψ : AlgHom sB sCbar, ∃ φ : Witt2AlgHom sB α, toR φ = ψ) ∧
      (∀ φ₁ φ₂ : Witt2AlgHom sB α, toR φ₁ = toR φ₂ → φ₁ = φ₂) := by
  have hq_trunc : ∀ (φ : Witt2AlgHom sB α) (x : Witt2 B),
      red.q.toFun (φ.hom.toFun x) = red.q.toFun (φ.hom.toFun ⟨witt2Trunc x, 0⟩) := by
    intro φ x
    have hx : x = witt2Add ⟨x.c0, 0⟩ (witt2Versch x.c1) := by
      cases x; simp [witt2Add, witt2Versch, my_sub_zero]
    calc red.q.toFun (φ.hom.toFun x)
        = red.q.toFun (φ.hom.toFun (witt2Add ⟨x.c0, 0⟩ (witt2Versch x.c1))) :=
          congrArg (fun t => red.q.toFun (φ.hom.toFun t)) hx
      _ = red.q.toFun (φ.hom.toFun ⟨witt2Trunc x, 0⟩) := by
          rw [φ.hom.map_add, red.q.map_add, hV φ x.c1, add_zero]; rfl
  let toR : Witt2AlgHom sB α → AlgHom sB sCbar := fun φ =>
    { hom :=
        { toFun := fun b => red.q.toFun (φ.hom.toFun ⟨b, 0⟩)
          map_one := by
            change red.q.toFun (φ.hom.toFun (witt2One B)) = 1
            rw [φ.hom.map_one, red.q.map_one]
          map_add := fun b₁ b₂ => by
            have hadd : witt2Add ⟨b₁, 0⟩ ⟨b₂, 0⟩ = witt2Add ⟨b₁ + b₂, 0⟩ (witt2Versch (-(b₁ * b₂))) := by
              simp [witt2Add, witt2Versch, sub_eq_add_neg]
            rw [← red.q.map_add, ← φ.hom.map_add, hadd, φ.hom.map_add, red.q.map_add,
              hV φ (-(b₁ * b₂)), add_zero]
          map_mul := fun b₁ b₂ => by
            have hmul : witt2Mul ⟨b₁, 0⟩ ⟨b₂, 0⟩ = ⟨b₁ * b₂, 0⟩ := by simp [witt2Mul]
            rw [← red.q.map_mul, ← φ.hom.map_mul, hmul] }
      commutes := fun a => by
        dsimp only
        have hm : (⟨sB.toFun a, 0⟩ : Witt2 B) = witt2Map sB ⟨a, 0⟩ := by
          simp [witt2Map, cringHom_map_zero]
        rw [hm, φ.commutes, red.q_compat]
        rfl }
  refine ⟨toR, fun _ _ => rfl, ?_, ?_⟩
  · intro ψ
    obtain ⟨⟨φ, hφ⟩, _⟩ := het C Cbar α sCbar red ψ
    refine ⟨φ, algHom_ext fun b => ?_⟩
    exact hφ ⟨b, 0⟩
  · intro φ₁ φ₂ h12
    obtain ⟨_, huniq⟩ := het C Cbar α sCbar red (toR φ₁)
    apply huniq φ₁ φ₂
    · intro x; exact hq_trunc φ₁ x
    · intro x
      rw [hq_trunc φ₂ x]
      have hb : (toR φ₂).hom.toFun (witt2Trunc x) = (toR φ₁).hom.toFun (witt2Trunc x) := by
        rw [h12]
      exact hb

-- ============================================================================
-- Section 3: Part (3) — 2-invertible regime (W_2 ⊣ Δ_A^*)
-- ============================================================================

private lemma witt2_ext_ghost {A : Type} [CommRing A] (u : A) (hu : (2 : A) * u = 1)
    {x y : Witt2 A} (h0 : witt2Trunc x = witt2Trunc y) (h1 : witt2Ghost1 x = witt2Ghost1 y) :
    x = y := by
  cases x with | mk x0 x1 =>
  cases y with | mk y0 y1 =>
  simp only [witt2Trunc, witt2Ghost1] at h0 h1
  subst h0
  congr 1
  have h2 : 2 * x1 = 2 * y1 := add_left_cancel h1
  calc x1 = 1 * x1 := (one_mul x1).symm
    _ = u * (2 * x1) := by rw [← mul_assoc, mul_comm u 2, hu]
    _ = u * (2 * y1) := by rw [h2]
    _ = y1 := by rw [← mul_assoc, mul_comm u 2, hu, one_mul]

private lemma part3 (A : Type) [CommRing A] (u : A) (hu : (2 : A) * u = 1) :
    (∀ x : Witt2 A, witt2GhostInv u (witt2Trunc x) (witt2Ghost1 x) = x) ∧
    (∀ x y : A,
      witt2Trunc (witt2GhostInv u x y) = x ∧
      witt2Ghost1 (witt2GhostInv u x y) = y) ∧
    (∀ (B C : Type) [CommRing B] [CommRing C] (sB : CRingHom A B) (α : Witt2Hom A C),
      ∃ (Δs : CRingHom A C)
        (adjTo : Witt2AlgHom sB α → AlgHom sB Δs)
        (adjFrom : AlgHom sB Δs → Witt2AlgHom sB α),
        (∀ a, Δs.toFun a = α.toFun (witt2Diag u a)) ∧
        (∀ φ b, (adjTo φ).hom.toFun b = φ.hom.toFun (witt2Diag (sB.toFun u) b)) ∧
        (∀ ψ x, (adjFrom ψ).hom.toFun x =
          α.toFun (witt2Idem0 u) * ψ.hom.toFun (witt2Trunc x) +
          α.toFun (witt2Idem1 u) * ψ.hom.toFun (witt2Ghost1 x)) ∧
        (∀ φ, adjFrom (adjTo φ) = φ) ∧
        (∀ ψ, adjTo (adjFrom ψ) = ψ)) := by
  have hinv_l : ∀ x : Witt2 A, witt2GhostInv u (witt2Trunc x) (witt2Ghost1 x) = x := by
    rintro ⟨x0, x1⟩
    simp only [witt2GhostInv, witt2Trunc, witt2Ghost1]
    congr 1
    rw [my_add_sub_cancel_left, ← mul_assoc, mul_comm u 2, hu, one_mul]
  have hinv_r : ∀ x y : A,
      witt2Trunc (witt2GhostInv u x y) = x ∧ witt2Ghost1 (witt2GhostInv u x y) = y := by
    intro x y
    refine ⟨rfl, ?_⟩
    simp only [witt2Ghost1, witt2GhostInv]
    rw [← mul_assoc, hu, one_mul, my_add_sub_cancel]
  refine ⟨hinv_l, hinv_r, ?_⟩
  intro B C _ _ sB α
  have huB : (2 : B) * sB.toFun u = 1 := by
    rw [← cringHom_map_two sB, ← sB.map_mul, hu, sB.map_one]
  -- witt2Diag is a ring hom for any ring with 2 * v = 1
  have hdiag_one : ∀ (R : Type) [CommRing R] (v : R), witt2Diag v 1 = witt2One R := by
    intro R _ v; simp [witt2Diag, witt2One]
  have hdiag_add : ∀ (R : Type) [CommRing R] (v : R), (2 : R) * v = 1 →
      ∀ a b : R, witt2Diag v (a + b) = witt2Add (witt2Diag v a) (witt2Diag v b) := by
    intro R _ v hv a b
    apply witt2_ext_ghost v hv
    · rfl
    · rw [(part1 R).2.2.1 _ _ |>.2.2.1]
      simp only [witt2Ghost1, witt2Diag]
      rw [← mul_assoc 2 v, hv, one_mul, ← mul_assoc 2 v, hv, one_mul, ← mul_assoc 2 v, hv, one_mul,
        my_add_sub_cancel, my_add_sub_cancel, my_add_sub_cancel]
  have hdiag_mul : ∀ (R : Type) [CommRing R] (v : R), (2 : R) * v = 1 →
      ∀ a b : R, witt2Diag v (a * b) = witt2Mul (witt2Diag v a) (witt2Diag v b) := by
    intro R _ v hv a b
    apply witt2_ext_ghost v hv
    · rfl
    · rw [(part1 R).2.2.1 _ _ |>.2.2.2]
      simp only [witt2Ghost1, witt2Diag]
      rw [← mul_assoc 2 v, hv, one_mul, ← mul_assoc 2 v, hv, one_mul, ← mul_assoc 2 v, hv, one_mul,
        my_add_sub_cancel, my_add_sub_cancel, my_add_sub_cancel]
  -- Orthogonal idempotents e0 = witt2Idem0 u, e1 = witt2Idem1 u in W_2(A)
  have he0_gh : witt2Trunc (witt2Idem0 u) = 1 ∧ witt2Ghost1 (witt2Idem0 u) = 0 := by
    refine ⟨rfl, ?_⟩
    simp only [witt2Ghost1, witt2Idem0, one_mul, mul_neg, hu, add_neg_cancel]
  have he1_gh : witt2Trunc (witt2Idem1 u) = 0 ∧ witt2Ghost1 (witt2Idem1 u) = 1 := by
    refine ⟨rfl, ?_⟩
    simp only [witt2Ghost1, witt2Idem1, zero_mul, zero_add, hu]
  have he_sum : witt2Add (witt2Idem0 u) (witt2Idem1 u) = witt2One A := by
    apply witt2_ext_ghost u hu
    · rw [(part1 A).2.2.1 _ _ |>.1, he0_gh.1, he1_gh.1, add_zero]; rfl
    · rw [(part1 A).2.2.1 _ _ |>.2.2.1, he0_gh.2, he1_gh.2, zero_add]; simp [witt2Ghost1, witt2One]
  have he0_idem : witt2Mul (witt2Idem0 u) (witt2Idem0 u) = witt2Idem0 u := by
    apply witt2_ext_ghost u hu
    · rw [(part1 A).2.2.1 _ _ |>.2.1, he0_gh.1, one_mul]
    · rw [(part1 A).2.2.1 _ _ |>.2.2.2, he0_gh.2, mul_zero]
  have he1_idem : witt2Mul (witt2Idem1 u) (witt2Idem1 u) = witt2Idem1 u := by
    apply witt2_ext_ghost u hu
    · rw [(part1 A).2.2.1 _ _ |>.2.1, he1_gh.1, mul_zero]
    · rw [(part1 A).2.2.1 _ _ |>.2.2.2, he1_gh.2, one_mul]
  have he_orth : witt2Mul (witt2Idem0 u) (witt2Idem1 u) = witt2Zero A := by
    apply witt2_ext_ghost u hu
    · rw [(part1 A).2.2.1 _ _ |>.2.1, he0_gh.1, he1_gh.1, mul_zero]; rfl
    · rw [(part1 A).2.2.1 _ _ |>.2.2.2, he0_gh.2, he1_gh.2, zero_mul]; simp [witt2Ghost1, witt2Zero]
  let f0 : C := α.toFun (witt2Idem0 u)
  let f1 : C := α.toFun (witt2Idem1 u)
  have hf_sum : f0 + f1 = 1 := by change α.toFun (witt2Idem0 u) + α.toFun (witt2Idem1 u) = 1; rw [← α.map_add, he_sum, α.map_one]
  have hf0_idem : f0 * f0 = f0 := by change α.toFun (witt2Idem0 u) * α.toFun (witt2Idem0 u) = _; rw [← α.map_mul, he0_idem]
  have hf1_idem : f1 * f1 = f1 := by change α.toFun (witt2Idem1 u) * α.toFun (witt2Idem1 u) = _; rw [← α.map_mul, he1_idem]
  have hf_orth : f0 * f1 = 0 := by change α.toFun (witt2Idem0 u) * α.toFun (witt2Idem1 u) = 0; rw [← α.map_mul, he_orth, witt2Hom_map_zero]
  -- Define Δs, adjTo, adjFrom
  let Δs : CRingHom A C :=
    { toFun := fun a => α.toFun (witt2Diag u a)
      map_one := by rw [hdiag_one A u, α.map_one]
      map_add := fun a b => by rw [hdiag_add A u hu a b, α.map_add]
      map_mul := fun a b => by rw [hdiag_mul A u hu a b, α.map_mul] }
  let adjTo : Witt2AlgHom sB α → AlgHom sB Δs := fun φ =>
    { hom :=
        { toFun := fun b => φ.hom.toFun (witt2Diag (sB.toFun u) b)
          map_one := by rw [hdiag_one B (sB.toFun u), φ.hom.map_one]
          map_add := fun b₁ b₂ => by rw [hdiag_add B (sB.toFun u) huB b₁ b₂, φ.hom.map_add]
          map_mul := fun b₁ b₂ => by rw [hdiag_mul B (sB.toFun u) huB b₁ b₂, φ.hom.map_mul] }
      commutes := fun a => by
        dsimp only [Δs]
        have hm : witt2Diag (sB.toFun u) (sB.toFun a) = witt2Map sB (witt2Diag u a) := by
          simp [witt2Diag, witt2Map, sB.map_mul, cringHom_map_sub]
        rw [hm, φ.commutes] }
  let adjFrom : AlgHom sB Δs → Witt2AlgHom sB α := fun ψ =>
    { hom :=
        { toFun := fun x => f0 * ψ.hom.toFun (witt2Trunc x) + f1 * ψ.hom.toFun (witt2Ghost1 x)
          map_one := by
            have h0 : witt2Trunc (witt2One B) = 1 := rfl
            have h1 : witt2Ghost1 (witt2One B) = 1 := by simp [witt2Ghost1, witt2One]
            rw [h0, h1, ψ.hom.map_one, mul_one, mul_one, hf_sum]
          map_add := fun x y => by
            rw [(part1 B).2.2.1 x y |>.1, (part1 B).2.2.1 x y |>.2.2.1,
              ψ.hom.map_add, ψ.hom.map_add, mul_add, mul_add]
            simp only [add_assoc]
            rw [add_left_comm (f0 * ψ.hom.toFun (witt2Trunc y))]
          map_mul := fun x y => by
            rw [(part1 B).2.2.1 x y |>.2.1, (part1 B).2.2.1 x y |>.2.2.2,
              ψ.hom.map_mul, ψ.hom.map_mul]
            let a1 := ψ.hom.toFun (witt2Trunc x)
            let a2 := ψ.hom.toFun (witt2Trunc y)
            let b1 := ψ.hom.toFun (witt2Ghost1 x)
            let b2 := ψ.hom.toFun (witt2Ghost1 y)
            change f0 * (a1 * a2) + f1 * (b1 * b2) = (f0 * a1 + f1 * b1) * (f0 * a2 + f1 * b2)
            rw [add_mul, mul_add, mul_add]
            have ht1 : f0 * a1 * (f0 * a2) = f0 * (a1 * a2) := by
              rw [mul_assoc, mul_left_comm a1 f0, ← mul_assoc f0 f0, hf0_idem]
            have ht2 : f0 * a1 * (f1 * b2) = 0 := by
              rw [mul_assoc, mul_left_comm a1 f1, ← mul_assoc f0 f1, hf_orth, zero_mul]
            have ht3 : f1 * b1 * (f0 * a2) = 0 := by
              rw [mul_assoc, mul_left_comm b1 f0, ← mul_assoc f1 f0, mul_comm f1 f0, hf_orth, zero_mul]
            have ht4 : f1 * b1 * (f1 * b2) = f1 * (b1 * b2) := by
              rw [mul_assoc, mul_left_comm b1 f1, ← mul_assoc f1 f1, hf1_idem]
            rw [ht1, ht2, ht3, ht4, add_zero, zero_add] }
      commutes := fun x => by
        dsimp only
        have ht : witt2Trunc (witt2Map sB x) = sB.toFun (witt2Trunc x) := rfl
        have hg : witt2Ghost1 (witt2Map sB x) = sB.toFun (witt2Ghost1 x) := by
          simp [witt2Ghost1, witt2Map, sB.map_add, sB.map_mul, cringHom_map_two]
        rw [ht, hg, ψ.commutes, ψ.commutes]
        change α.toFun (witt2Idem0 u) * α.toFun (witt2Diag u (witt2Trunc x)) +
          α.toFun (witt2Idem1 u) * α.toFun (witt2Diag u (witt2Ghost1 x)) = α.toFun x
        rw [← α.map_mul, ← α.map_mul, ← α.map_add]
        congr 1
        apply witt2_ext_ghost u hu
        · rw [(part1 A).2.2.1 _ _ |>.1, (part1 A).2.2.1 _ _ |>.2.1, (part1 A).2.2.1 _ _ |>.2.1,
            he0_gh.1, he1_gh.1, one_mul, zero_mul, add_zero]; rfl
        · rw [(part1 A).2.2.1 _ _ |>.2.2.1, (part1 A).2.2.1 _ _ |>.2.2.2, (part1 A).2.2.1 _ _ |>.2.2.2,
            he0_gh.2, he1_gh.2, zero_mul, one_mul, zero_add]
          simp only [witt2Ghost1, witt2Diag]
          rw [← mul_assoc 2 u, hu, one_mul, my_add_sub_cancel] }
  refine ⟨Δs, adjTo, adjFrom, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_⟩
  · intro φ
    apply witt2AlgHom_ext
    intro x
    change α.toFun (witt2Idem0 u) * φ.hom.toFun (witt2Diag (sB.toFun u) (witt2Trunc x)) +
      α.toFun (witt2Idem1 u) * φ.hom.toFun (witt2Diag (sB.toFun u) (witt2Ghost1 x)) = φ.hom.toFun x
    rw [← φ.commutes (witt2Idem0 u), ← φ.commutes (witt2Idem1 u),
      ← φ.hom.map_mul, ← φ.hom.map_mul, ← φ.hom.map_add]
    congr 1
    apply witt2_ext_ghost (sB.toFun u) huB
    · have ht0 : witt2Trunc (witt2Map sB (witt2Idem0 u)) = 1 := by
        simp [witt2Trunc, witt2Map, witt2Idem0, sB.map_one]
      have ht1 : witt2Trunc (witt2Map sB (witt2Idem1 u)) = 0 := by
        simp [witt2Trunc, witt2Map, witt2Idem1, cringHom_map_zero]
      rw [(part1 B).2.2.1 _ _ |>.1, (part1 B).2.2.1 _ _ |>.2.1, (part1 B).2.2.1 _ _ |>.2.1,
        ht0, ht1, one_mul, zero_mul, add_zero]; rfl
    · have hg0 : witt2Ghost1 (witt2Map sB (witt2Idem0 u)) = 0 := by
        simp [witt2Ghost1, witt2Map, witt2Idem0, sB.map_one, cringHom_map_neg, mul_neg, huB]
      have hg1 : witt2Ghost1 (witt2Map sB (witt2Idem1 u)) = 1 := by
        simp [witt2Ghost1, witt2Map, witt2Idem1, cringHom_map_zero, huB]
      rw [(part1 B).2.2.1 _ _ |>.2.2.1, (part1 B).2.2.1 _ _ |>.2.2.2, (part1 B).2.2.1 _ _ |>.2.2.2,
        hg0, hg1, zero_mul, one_mul, zero_add]
      simp only [witt2Ghost1, witt2Diag]
      rw [← mul_assoc 2 (sB.toFun u), huB, one_mul, my_add_sub_cancel]
  · intro ψ
    apply algHom_ext
    intro b
    change f0 * ψ.hom.toFun (witt2Trunc (witt2Diag (sB.toFun u) b)) +
      f1 * ψ.hom.toFun (witt2Ghost1 (witt2Diag (sB.toFun u) b)) = ψ.hom.toFun b
    have ht : witt2Trunc (witt2Diag (sB.toFun u) b) = b := rfl
    have hg : witt2Ghost1 (witt2Diag (sB.toFun u) b) = b := by
      simp only [witt2Ghost1, witt2Diag]
      rw [← mul_assoc 2 (sB.toFun u), huB, one_mul, my_add_sub_cancel]
    rw [ht, hg, ← add_mul, hf_sum, one_mul]

end OMA.S_mo_244709

open OMA.S_mo_244709

theorem OMA.solution : type_of% @OMA.S_mo_244709.main := by
  refine ⟨part1, ?_, part3⟩
  intro A _ _
  exact ⟨prod2Diag_formallyEtale A, fun B C Cbar _ _ _ sB α sCbar red het hV =>
    part2_adj A B C Cbar sB α sCbar red het hV⟩
