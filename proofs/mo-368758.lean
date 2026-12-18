import OMAStatements.S_mo_368758

namespace OMA.S_mo_368758_Proof

open OMA.S_mo_368758

/-! ### Part 1: Eckmann-Hilton -/

private lemma part1 {α : Type} (E : EckmannHiltonData α) :
    (∀ x y, E.op1 x y = E.op2 x y) ∧
    (∀ x y, E.op1 x y = E.op1 y x) ∧
    (∀ x y z, E.op1 (E.op1 x y) z = E.op1 x (E.op1 y z)) := by
  have heq : ∀ x y, E.op1 x y = E.op2 x y := by
    intro x y
    calc E.op1 x y = E.op1 (E.op2 x E.e) (E.op2 E.e y) := by rw [E.op2_right_id, E.op2_left_id]
      _ = E.op2 (E.op1 x E.e) (E.op1 E.e y) := E.interchange x E.e E.e y
      _ = E.op2 x y := by rw [E.op1_right_id, E.op1_left_id]
  have hcomm : ∀ x y, E.op1 x y = E.op1 y x := by
    intro x y
    calc E.op1 x y = E.op1 (E.op2 E.e x) (E.op2 y E.e) := by rw [E.op2_left_id, E.op2_right_id]
      _ = E.op2 (E.op1 E.e y) (E.op1 x E.e) := E.interchange E.e x y E.e
      _ = E.op2 y x := by rw [E.op1_left_id, E.op1_right_id]
      _ = E.op1 y x := (heq y x).symm
  have hassoc : ∀ x y z, E.op1 (E.op1 x y) z = E.op1 x (E.op1 y z) := by
    intro x y z
    calc E.op1 (E.op1 x y) z = E.op1 (E.op2 x y) (E.op2 E.e z) := by rw [heq x y, E.op2_left_id]
      _ = E.op2 (E.op1 x E.e) (E.op1 y z) := E.interchange x y E.e z
      _ = E.op2 x (E.op1 y z) := by rw [E.op1_right_id]
      _ = E.op1 x (E.op1 y z) := (heq x (E.op1 y z)).symm
  exact ⟨heq, hcomm, hassoc⟩

/-! ### Part 2: Universal Omega-spectrum construction -/

private lemma part2 (C : LoopCategory) (Y : OmegaSpectrum C) :
    Nonempty (C.Equiv (C.loop (C.prodObj Int Y.space)) (C.prodObj Int Y.space)) := by
  let shift : Bijection Int Int :=
    { toFun := fun n => n - 1
      invFun := fun n => n + 1
      left_inv := fun n => by omega
      right_inv := fun n => by omega }
  have h1 : C.Equiv (C.loop (C.prodObj Int Y.space))
      (C.prodObj Int (fun n => C.loop (Y.space n))) := C.loop_prod Int Y.space
  have h2 : C.Equiv (C.prodObj Int (fun n => C.loop (Y.space n)))
      (C.prodObj Int (fun n => Y.space (n - 1))) :=
    C.prod_map fun n =>
      cast (congrArg (fun m => C.Equiv (C.loop (Y.space m)) (Y.space (n - 1)))
        (by omega : (n - 1) + 1 = n)) (Y.bond (n - 1))
  have h3 : C.Equiv (C.prodObj Int (fun n => Y.space (shift.toFun n)))
      (C.prodObj Int Y.space) := C.prod_reindex shift Y.space
  exact ⟨C.equiv_trans h1 (C.equiv_trans h2 h3)⟩

/-! ### Part 3: Cyclic `d`-periodic construction -/

private lemma part3 (C : LoopCategory) (d : Nat) (Y : PeriodicLoopObj C d) :
    Nonempty (C.Equiv
      (C.loop (C.prodObj (Fin d) (fun i => iterLoop C i.val Y.base)))
      (C.prodObj (Fin d) (fun i => iterLoop C i.val Y.base))) := by
  have hd : 0 < d := Y.hd
  let cyc : Bijection (Fin d) (Fin d) :=
    { toFun := fun i => ⟨(i.val + 1) % d, Nat.mod_lt _ hd⟩
      invFun := fun j => ⟨(j.val + d - 1) % d, Nat.mod_lt _ hd⟩
      left_inv := fun i => Fin.ext (by
        dsimp only
        have hi := i.isLt
        by_cases h : i.val + 1 < d
        · rw [Nat.mod_eq_of_lt h]
          have : i.val + 1 + d - 1 = i.val + d := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        · have heq : i.val + 1 = d := by omega
          rw [heq, Nat.mod_self]
          have : 0 + d - 1 = i.val := by omega
          rw [this, Nat.mod_eq_of_lt hi])
      right_inv := fun j => Fin.ext (by
        dsimp only
        have hj := j.isLt
        by_cases h : j.val = 0
        · rw [h]
          have h1 : (0 + d - 1) % d = d - 1 := by
            have : 0 + d - 1 = d - 1 := by omega
            rw [this, Nat.mod_eq_of_lt (by omega)]
          rw [h1]
          have h2 : d - 1 + 1 = d := by omega
          rw [h2, Nat.mod_self]
        · have h1 : (j.val + d - 1) % d = j.val - 1 := by
            have : j.val + d - 1 = (j.val - 1) + d := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1]
          have h2 : j.val - 1 + 1 = j.val := by omega
          rw [h2, Nat.mod_eq_of_lt hj]) }
  have h1 : C.Equiv (C.loop (C.prodObj (Fin d) (fun i => iterLoop C i.val Y.base)))
      (C.prodObj (Fin d) (fun i => C.loop (iterLoop C i.val Y.base))) :=
    C.loop_prod (Fin d) (fun i => iterLoop C i.val Y.base)
  have h2 : C.Equiv (C.prodObj (Fin d) (fun i => C.loop (iterLoop C i.val Y.base)))
      (C.prodObj (Fin d) (fun i => iterLoop C (cyc.toFun i).val Y.base)) :=
    C.prod_map fun i => by
      dsimp only [cyc]
      have hi := i.isLt
      by_cases h : i.val + 1 < d
      · rw [Nat.mod_eq_of_lt h]
        exact C.equiv_refl _
      · have heq : i.val + 1 = d := by omega
        rw [heq, Nat.mod_self]
        change C.Equiv (iterLoop C (i.val + 1) Y.base) Y.base
        rw [heq]
        exact Y.period
  have h3 : C.Equiv (C.prodObj (Fin d) (fun i => iterLoop C (cyc.toFun i).val Y.base))
      (C.prodObj (Fin d) (fun i => iterLoop C i.val Y.base)) :=
    C.prod_reindex cyc (fun i => iterLoop C i.val Y.base)
  exact ⟨C.equiv_trans h1 (C.equiv_trans h2 h3)⟩

/-! ### Part 4: Classification of 1-periodic graded-commutative rings -/

section GradedRingHelpers

private lemma add_zero_eq (A : GradedCommRing) {k : Int} (a : A.R k) :
    A.add a (A.zero k) = a := by
  rw [A.add_comm, A.zero_add]

private lemma add_right_neg_eq (A : GradedCommRing) {k : Int} (a : A.R k) :
    A.add a (A.neg a) = A.zero k := by
  rw [A.add_comm, A.add_left_neg]

private lemma add_left_cancel_eq (A : GradedCommRing) {k : Int} {a b c : A.R k}
    (h : A.add a b = A.add a c) : b = c := by
  have h1 := congrArg (A.add (A.neg a)) h
  rw [← A.add_assoc, ← A.add_assoc, A.add_left_neg, A.zero_add, A.zero_add] at h1
  exact h1

private lemma eq_neg_of_add_eq_zero (A : GradedCommRing) {k : Int} {a b : A.R k}
    (h : A.add a b = A.zero k) : a = A.neg b := by
  apply add_left_cancel_eq A (a := b)
  rw [A.add_comm, h, add_right_neg_eq]

private lemma mul_zero_eq (A : GradedCommRing) {p q : Int} (a : A.R p) :
    A.mul a (A.zero q) = A.zero (p + q) := by
  have h : A.add (A.mul a (A.zero q)) (A.mul a (A.zero q)) =
      A.add (A.mul a (A.zero q)) (A.zero (p + q)) := by
    rw [← A.left_distrib, A.zero_add, add_zero_eq]
  exact add_left_cancel_eq A h

private lemma cast_add (A : GradedCommRing) {p q : Int} (h : p = q) (a b : A.R p) :
    cast (congrArg A.R h) (A.add a b) = A.add (cast (congrArg A.R h) a) (cast (congrArg A.R h) b) := by
  subst h; rfl

private lemma cast_neg (A : GradedCommRing) {p q : Int} (h : p = q) (a : A.R p) :
    cast (congrArg A.R h) (A.neg a) = A.neg (cast (congrArg A.R h) a) := by
  subst h; rfl

private lemma cast_zero (A : GradedCommRing) {p q : Int} (h : p = q) :
    cast (congrArg A.R h) (A.zero p) = A.zero q := by
  subst h; rfl

private lemma cast_mul_left (A : GradedCommRing) {p p' q : Int} (h : p = p')
    (a : A.R p) (b : A.R q) :
    cast (congrArg A.R (by rw [h])) (A.mul a b) = A.mul (cast (congrArg A.R h) a) b := by
  subst h; rfl

private lemma cast_mul_right (A : GradedCommRing) {p q q' : Int} (h : q = q')
    (a : A.R p) (b : A.R q) :
    cast (congrArg A.R (by rw [h])) (A.mul a b) = A.mul a (cast (congrArg A.R h) b) := by
  subst h; rfl

private lemma cast_cast (A : GradedCommRing) {p q r : Int} (h1 : p = q) (h2 : q = r) (a : A.R p) :
    cast (congrArg A.R h2) (cast (congrArg A.R h1) a) = cast (congrArg A.R (h1.trans h2)) a := by
  subst h1; subst h2; rfl

private lemma mul_one_eq (A : GradedCommRing) {p : Int} (a : A.R p) :
    cast (congrArg A.R (Int.add_zero p)) (A.mul a A.one) = a := by
  have hcomm := A.mul_comm a A.one
  have hk : koszulOdd p 0 = false := by unfold koszulOdd; simp
  rw [hk] at hcomm
  simp only [Bool.false_eq_true, ↓reduceIte] at hcomm
  have h1 := congrArg (cast (congrArg A.R (Int.zero_add p))) hcomm
  rw [cast_cast A (Int.add_comm p 0) (Int.zero_add p), A.one_mul] at h1
  exact h1

private lemma right_distrib_eq (A : GradedCommRing) {p q : Int} (a b : A.R p) (c : A.R q) :
    A.mul (A.add a b) c = A.add (A.mul a c) (A.mul b c) := by
  have h1 := A.mul_comm (A.add a b) c
  have h2 := A.mul_comm a c
  have h3 := A.mul_comm b c
  have hadd : cast (congrArg A.R (Int.add_comm p q)) (A.mul (A.add a b) c) =
      cast (congrArg A.R (Int.add_comm p q)) (A.add (A.mul a c) (A.mul b c)) := by
    rw [cast_add A (Int.add_comm p q), h1, h2, h3, A.left_distrib]
    by_cases hk : koszulOdd p q = true
    · rw [if_pos hk, if_pos hk, if_pos hk]
      symm
      apply eq_neg_of_add_eq_zero A
      rw [A.add_assoc, A.add_comm (A.neg (A.mul c b)), A.add_assoc (A.mul c a),
        add_right_neg_eq, add_zero_eq, A.add_left_neg]
    · rw [if_neg hk, if_neg hk, if_neg hk]
  exact eq_of_heq ((cast_heq _ _).symm.trans ((heq_of_eq hadd).trans (cast_heq _ _)))

private lemma char_two (A : OnePeriodicGradedCommRing) (k : Int) (x : A.R k) :
    A.add x x = A.zero k := by
  have hcomm := A.mul_comm A.u A.uInv
  have hk : koszulOdd 1 (-1) = true := by unfold koszulOdd; decide
  rw [hk] at hcomm
  simp only [↓reduceIte] at hcomm
  rw [A.u_mul_uInv, A.uInv_mul_u] at hcomm
  have hone_neg : A.one = A.neg A.one := by simpa using hcomm
  have h2one : A.add A.one A.one = A.zero 0 := by
    calc A.add A.one A.one = A.add (A.neg A.one) A.one := by rw [← hone_neg]
      _ = A.zero 0 := A.add_left_neg A.one
  have hmul : A.mul (A.add A.one A.one) x = A.zero (0 + k) := by
    rw [h2one]
    have hc := A.mul_comm (A.zero 0) x
    have hk0 : koszulOdd 0 k = false := by unfold koszulOdd; simp
    rw [hk0] at hc
    simp only [Bool.false_eq_true, ↓reduceIte] at hc
    rw [mul_zero_eq] at hc
    have h4 := congrArg (cast (congrArg A.R (Int.add_comm k 0))) hc
    rw [cast_cast A.toGradedCommRing (Int.add_comm 0 k) (Int.add_comm k 0),
      cast_zero A.toGradedCommRing (Int.add_comm k 0)] at h4
    exact h4
  rw [right_distrib_eq] at hmul
  have h5 := congrArg (cast (congrArg A.R (Int.zero_add k))) hmul
  rw [cast_add A.toGradedCommRing (Int.zero_add k), A.one_mul,
    cast_zero A.toGradedCommRing (Int.zero_add k)] at h5
  exact h5

private lemma neg_eq_self (A : OnePeriodicGradedCommRing) {k : Int} (x : A.R k) :
    A.neg x = x :=
  (eq_neg_of_add_eq_zero A.toGradedCommRing (char_two A k x)).symm

private lemma strict_mul_comm (A : OnePeriodicGradedCommRing) {p q : Int}
    (a : A.R p) (b : A.R q) :
    cast (congrArg A.R (Int.add_comm p q)) (A.mul a b) = A.mul b a := by
  have h := A.mul_comm a b
  by_cases hk : koszulOdd p q = true
  · rw [if_pos hk, neg_eq_self] at h; exact h
  · rw [if_neg hk] at h; exact h

private lemma heq_mul (A : GradedCommRing) {p p' q q' : Int} (hp : p = p') (hq : q = q')
    {a : A.R p} {a' : A.R p'} {b : A.R q} {b' : A.R q'}
    (ha : HEq a a') (hb : HEq b b') : HEq (A.mul a b) (A.mul a' b') := by
  subst hp; subst hq; cases eq_of_heq ha; cases eq_of_heq hb; exact HEq.rfl

private lemma heq_mul_assoc (A : GradedCommRing) {p q r : Int}
    (a : A.R p) (b : A.R q) (c : A.R r) :
    HEq (A.mul (A.mul a b) c) (A.mul a (A.mul b c)) :=
  (cast_heq (congrArg A.R (Int.add_assoc p q r)) (A.mul (A.mul a b) c)).symm.trans
    (heq_of_eq (A.mul_assoc a b c))

private lemma heq_one_mul (A : GradedCommRing) {q : Int} (a : A.R q) :
    HEq (A.mul A.one a) a :=
  (cast_heq (congrArg A.R (Int.zero_add q)) (A.mul A.one a)).symm.trans
    (heq_of_eq (A.one_mul a))

private lemma heq_mul_one (A : GradedCommRing) {p : Int} (a : A.R p) :
    HEq (A.mul a A.one) a :=
  (cast_heq (congrArg A.R (Int.add_zero p)) (A.mul a A.one)).symm.trans
    (heq_of_eq (mul_one_eq A a))

private lemma heq_strict_mul_comm (A : OnePeriodicGradedCommRing) {p q : Int}
    (a : A.R p) (b : A.R q) :
    HEq (A.mul a b) (A.mul b a) :=
  (cast_heq (congrArg A.R (Int.add_comm p q)) (A.mul a b)).symm.trans
    (heq_of_eq (strict_mul_comm A a b))

private lemma heq_unitPow_add_one (A : OnePeriodicGradedCommRing) (k : Int) :
    HEq (A.mul (unitPow A k) A.u) (unitPow A (k + 1)) := by
  cases k with
  | ofNat n => exact HEq.rfl
  | negSucc n =>
    cases n with
    | zero =>
      have h1 : HEq (unitPow A (Int.negSucc 0)) (A.mul A.one A.uInv) := by
        dsimp only [unitPow, unitPowNeg]
        exact (cast_heq _ _).trans (cast_heq _ _)
      have h2 : HEq (A.mul (unitPow A (Int.negSucc 0)) A.u) (A.mul (A.mul A.one A.uInv) A.u) :=
        heq_mul A.toGradedCommRing (by omega) rfl h1 HEq.rfl
      have h3 : HEq (A.mul (A.mul A.one A.uInv) A.u) (A.mul A.one (A.mul A.uInv A.u)) :=
        heq_mul_assoc A.toGradedCommRing A.one A.uInv A.u
      have h4 : HEq (A.mul A.one (A.mul A.uInv A.u)) A.one := by
        rw [A.uInv_mul_u]; exact heq_one_mul A.toGradedCommRing A.one
      exact h2.trans (h3.trans h4)
    | succ n =>
      have h1 : HEq (unitPow A (Int.negSucc (n + 1))) (A.mul (unitPowNeg A (n + 1)) A.uInv) := by
        dsimp only [unitPow, unitPowNeg]
        exact (cast_heq _ _).trans (cast_heq _ _)
      have h2 : HEq (A.mul (unitPow A (Int.negSucc (n + 1))) A.u)
          (A.mul (A.mul (unitPowNeg A (n + 1)) A.uInv) A.u) :=
        heq_mul A.toGradedCommRing (by omega) rfl h1 HEq.rfl
      have h3 : HEq (A.mul (A.mul (unitPowNeg A (n + 1)) A.uInv) A.u)
          (A.mul (unitPowNeg A (n + 1)) (A.mul A.uInv A.u)) :=
        heq_mul_assoc A.toGradedCommRing (unitPowNeg A (n + 1)) A.uInv A.u
      have h4 : HEq (A.mul (unitPowNeg A (n + 1)) (A.mul A.uInv A.u)) (unitPowNeg A (n + 1)) := by
        rw [A.uInv_mul_u]; exact heq_mul_one A.toGradedCommRing (unitPowNeg A (n + 1))
      have h5 : HEq (unitPowNeg A (n + 1)) (unitPow A (Int.negSucc n)) := by
        dsimp only [unitPow]
        exact (cast_heq _ _).symm
      have h6 : HEq (unitPow A (Int.negSucc n)) (unitPow A (Int.negSucc (n + 1) + 1)) := by
        have hk : Int.negSucc n = Int.negSucc (n + 1) + 1 := by omega
        rw [hk]
      exact h2.trans (h3.trans (h4.trans (h5.trans h6)))

private lemma heq_unitPow_add_neg_one (A : OnePeriodicGradedCommRing) (k : Int) :
    HEq (A.mul (unitPow A k) A.uInv) (unitPow A (k - 1)) := by
  have h1 : HEq (unitPow A k) (A.mul (unitPow A (k - 1)) A.u) := by
    have hk : k = (k - 1) + 1 := by omega
    have h := (heq_unitPow_add_one A (k - 1)).symm
    exact (by rw [← hk] : HEq (unitPow A k) (unitPow A (k - 1 + 1))).trans h
  have h2 : HEq (A.mul (unitPow A k) A.uInv) (A.mul (A.mul (unitPow A (k - 1)) A.u) A.uInv) :=
    heq_mul A.toGradedCommRing (by omega) rfl h1 HEq.rfl
  have h3 : HEq (A.mul (A.mul (unitPow A (k - 1)) A.u) A.uInv)
      (A.mul (unitPow A (k - 1)) (A.mul A.u A.uInv)) :=
    heq_mul_assoc A.toGradedCommRing (unitPow A (k - 1)) A.u A.uInv
  have h4 : HEq (A.mul (unitPow A (k - 1)) (A.mul A.u A.uInv)) (unitPow A (k - 1)) := by
    rw [A.u_mul_uInv]; exact heq_mul_one A.toGradedCommRing (unitPow A (k - 1))
  exact h2.trans (h3.trans h4)

private lemma unitPow_mul_unitPow (A : OnePeriodicGradedCommRing) (p q : Int) :
    A.mul (unitPow A p) (unitPow A q) = unitPow A (p + q) := by
  apply eq_of_heq
  have hpos : ∀ (n : Nat) (p : Int), HEq (A.mul (unitPow A p) (unitPow A (n : Int))) (unitPow A (p + n)) := by
    intro n
    induction n with
    | zero =>
      intro p
      have h := heq_mul_one A.toGradedCommRing (unitPow A p)
      have h0 : p + ((0 : Nat) : Int) = p := by omega
      exact h.trans (by rw [h0])
    | succ n ih =>
      intro p
      have h1 : HEq (A.mul (unitPow A p) (unitPow A ((n + 1 : Nat) : Int)))
          (A.mul (A.mul (unitPow A p) (unitPow A (n : Int))) A.u) :=
        (heq_mul_assoc A.toGradedCommRing (unitPow A p) (unitPow A (n : Int)) A.u).symm
      have h2 : HEq (A.mul (A.mul (unitPow A p) (unitPow A (n : Int))) A.u)
          (A.mul (unitPow A (p + n)) A.u) :=
        heq_mul A.toGradedCommRing rfl rfl (ih p) HEq.rfl
      have h3 : HEq (A.mul (unitPow A (p + n)) A.u) (unitPow A (p + n + 1)) :=
        heq_unitPow_add_one A (p + n)
      have h4 : HEq (unitPow A (p + n + 1)) (unitPow A (p + ((n + 1 : Nat) : Int))) := by
        have : p + (n : Int) + 1 = p + ((n + 1 : Nat) : Int) := by omega
        rw [this]
      exact h1.trans (h2.trans (h3.trans h4))
  have hneg : ∀ (n : Nat) (p : Int), HEq (A.mul (unitPow A p) (unitPow A (-(n : Int)))) (unitPow A (p - n)) := by
    intro n
    induction n with
    | zero =>
      intro p
      have h := heq_mul_one A.toGradedCommRing (unitPow A p)
      have h0 : (-(0 : Nat) : Int) = 0 := rfl
      have h0' : p - (0 : Nat) = p := by omega
      rw [h0, h0']; exact h
    | succ n ih =>
      intro p
      have hstep : HEq (unitPow A (-((n + 1 : Nat) : Int))) (A.mul (unitPow A (-(n : Int))) A.uInv) := by
        have hk : -((n + 1 : Nat) : Int) = -(n : Int) - 1 := by omega
        exact (by rw [hk] : HEq (unitPow A (-((n + 1 : Nat) : Int))) (unitPow A (-(n : Int) - 1))).trans
          (heq_unitPow_add_neg_one A (-(n : Int))).symm
      have h1 : HEq (A.mul (unitPow A p) (unitPow A (-((n + 1 : Nat) : Int))))
          (A.mul (unitPow A p) (A.mul (unitPow A (-(n : Int))) A.uInv)) :=
        heq_mul A.toGradedCommRing rfl (by omega) HEq.rfl hstep
      have h2 : HEq (A.mul (unitPow A p) (A.mul (unitPow A (-(n : Int))) A.uInv))
          (A.mul (A.mul (unitPow A p) (unitPow A (-(n : Int)))) A.uInv) :=
        (heq_mul_assoc A.toGradedCommRing (unitPow A p) (unitPow A (-(n : Int))) A.uInv).symm
      have h3 : HEq (A.mul (A.mul (unitPow A p) (unitPow A (-(n : Int)))) A.uInv)
          (A.mul (unitPow A (p - n)) A.uInv) :=
        heq_mul A.toGradedCommRing (by omega) rfl (ih p) HEq.rfl
      have h4 : HEq (A.mul (unitPow A (p - n)) A.uInv) (unitPow A (p - n - 1)) :=
        heq_unitPow_add_neg_one A (p - n)
      have h5 : HEq (unitPow A (p - n - 1)) (unitPow A (p - ((n + 1 : Nat) : Int))) := by
        have : p - (n : Int) - 1 = p - ((n + 1 : Nat) : Int) := by omega
        rw [this]
      exact h1.trans (h2.trans (h3.trans (h4.trans h5)))
  cases q with
  | ofNat n => exact hpos n p
  | negSucc n =>
    have hq : Int.negSucc n = -((n + 1 : Nat) : Int) := by omega
    have h2 : p + Int.negSucc n = p - ((n + 1 : Nat) : Int) := by omega
    exact (heq_mul A.toGradedCommRing rfl hq HEq.rfl (by rw [hq])).trans
      ((hneg (n + 1) p).trans (by rw [h2]))

private lemma part4 (A : OnePeriodicGradedCommRing) :
    (∀ (k : Int) (x : A.R k), A.add x x = A.zero k) ∧
    (∀ (k : Int),
      ∃ inv : A.R k → A.R 0,
        (∀ r, inv (laurentMap A k r) = r) ∧
        (∀ x, laurentMap A k (inv x) = x)) ∧
    (∀ (k : Int) (r s : A.R 0),
      laurentMap A k (A.add r s) = A.add (laurentMap A k r) (laurentMap A k s)) ∧
    (∀ (p q : Int) (r s : A.R 0),
      laurentMap A (p + q) (A.mul r s) = A.mul (laurentMap A p r) (laurentMap A q s)) := by
  refine ⟨char_two A, ?_, ?_, ?_⟩
  · intro k
    let inv : A.R k → A.R 0 :=
      fun x => cast (congrArg A.R (Int.add_right_neg k)) (A.mul x (unitPow A (-k)))
    refine ⟨inv, ?_, ?_⟩
    · intro r
      apply eq_of_heq
      have h1 : HEq (inv (laurentMap A k r)) (A.mul (A.mul r (unitPow A k)) (unitPow A (-k))) :=
        (cast_heq _ _).trans (heq_mul A.toGradedCommRing (Int.zero_add k).symm rfl (cast_heq _ _) HEq.rfl)
      have h2 : HEq (A.mul (A.mul r (unitPow A k)) (unitPow A (-k)))
          (A.mul r (A.mul (unitPow A k) (unitPow A (-k)))) :=
        heq_mul_assoc A.toGradedCommRing r (unitPow A k) (unitPow A (-k))
      have h3 : HEq (A.mul r (A.mul (unitPow A k) (unitPow A (-k)))) (A.mul r A.one) := by
        rw [unitPow_mul_unitPow]
        have hk : k + -k = 0 := Int.add_right_neg k
        exact heq_mul A.toGradedCommRing rfl hk HEq.rfl (by rw [hk]; exact HEq.rfl)
      exact h1.trans (h2.trans (h3.trans (heq_mul_one A.toGradedCommRing r)))
    · intro x
      apply eq_of_heq
      have h1 : HEq (laurentMap A k (inv x)) (A.mul (A.mul x (unitPow A (-k))) (unitPow A k)) :=
        (cast_heq _ _).trans (heq_mul A.toGradedCommRing (Int.add_right_neg k).symm rfl (cast_heq _ _) HEq.rfl)
      have h2 : HEq (A.mul (A.mul x (unitPow A (-k))) (unitPow A k))
          (A.mul x (A.mul (unitPow A (-k)) (unitPow A k))) :=
        heq_mul_assoc A.toGradedCommRing x (unitPow A (-k)) (unitPow A k)
      have h3 : HEq (A.mul x (A.mul (unitPow A (-k)) (unitPow A k))) (A.mul x A.one) := by
        rw [unitPow_mul_unitPow]
        have hk : -k + k = 0 := Int.add_left_neg k
        exact heq_mul A.toGradedCommRing rfl hk HEq.rfl (by rw [hk]; exact HEq.rfl)
      exact h1.trans (h2.trans (h3.trans (heq_mul_one A.toGradedCommRing x)))
  · intro k r s
    unfold laurentMap
    rw [right_distrib_eq, cast_add A.toGradedCommRing (Int.zero_add k)]
  · intro p q r s
    apply eq_of_heq
    have hL : HEq (laurentMap A (p + q) (A.mul r s)) (A.mul (A.mul r s) (unitPow A (p + q))) :=
      cast_heq _ _
    have hR : HEq (A.mul (laurentMap A p r) (laurentMap A q s))
        (A.mul (A.mul r (unitPow A p)) (A.mul s (unitPow A q))) :=
      heq_mul A.toGradedCommRing (Int.zero_add p).symm (Int.zero_add q).symm
        (cast_heq _ _) (cast_heq _ _)
    have h1 : HEq (A.mul (A.mul r s) (unitPow A (p + q)))
        (A.mul r (A.mul s (unitPow A (p + q)))) :=
      heq_mul_assoc A.toGradedCommRing r s (unitPow A (p + q))
    have h2 : HEq (A.mul r (A.mul s (unitPow A (p + q))))
        (A.mul r (A.mul s (A.mul (unitPow A p) (unitPow A q)))) := by
      rw [unitPow_mul_unitPow]
    have h3 : HEq (A.mul s (A.mul (unitPow A p) (unitPow A q)))
        (A.mul (unitPow A p) (A.mul s (unitPow A q))) :=
      (heq_mul_assoc A.toGradedCommRing s (unitPow A p) (unitPow A q)).symm.trans
        ((heq_mul A.toGradedCommRing (Int.add_comm 0 p) rfl
            (heq_strict_mul_comm A s (unitPow A p)) HEq.rfl).trans
          (heq_mul_assoc A.toGradedCommRing (unitPow A p) s (unitPow A q)))
    have h4 : HEq (A.mul r (A.mul s (A.mul (unitPow A p) (unitPow A q))))
        (A.mul r (A.mul (unitPow A p) (A.mul s (unitPow A q)))) :=
      heq_mul A.toGradedCommRing rfl (by omega) HEq.rfl h3
    have h5 : HEq (A.mul r (A.mul (unitPow A p) (A.mul s (unitPow A q))))
        (A.mul (A.mul r (unitPow A p)) (A.mul s (unitPow A q))) :=
      (heq_mul_assoc A.toGradedCommRing r (unitPow A p) (A.mul s (unitPow A q))).symm
    exact hL.trans (h1.trans (h2.trans (h4.trans (h5.trans hR.symm))))

end GradedRingHelpers

/-! ### Part 5: Non-vacuity (`𝔽₂[u, u⁻¹]`) -/

private def f2Laurent : OnePeriodicGradedCommRing where
  R _ := Bool
  zero _ := false
  one := true
  add := xor
  neg x := x
  mul := and
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_add a := by cases a <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  add_left_neg a := by cases a <;> rfl
  one_mul a := by cases a <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  mul_comm {p q} a b := by
    cases koszulOdd p q <;> cases a <;> cases b <;> rfl
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  u := true
  uInv := true
  u_mul_uInv := rfl
  uInv_mul_u := rfl

private lemma part5 : ∃ A : OnePeriodicGradedCommRing, A.one ≠ A.zero 0 :=
  ⟨f2Laurent, fun h => Bool.noConfusion h⟩

end OMA.S_mo_368758_Proof

theorem OMA.solution : type_of% @OMA.S_mo_368758.main :=
  ⟨OMA.S_mo_368758_Proof.part1, OMA.S_mo_368758_Proof.part2,
   OMA.S_mo_368758_Proof.part3, OMA.S_mo_368758_Proof.part4,
   OMA.S_mo_368758_Proof.part5⟩
