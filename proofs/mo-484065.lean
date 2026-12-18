import OMAStatements.S_mo_484065

namespace OMA_mo_484065

open OMA.S_mo_484065

-- CommRing algebra helpers

section RingAlg

variable (R : CommRing)

private lemma r_add_zero (a : R.Carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private lemma r_neg_add (a : R.Carrier) : R.add (R.neg a) a = R.zero := by
  rw [R.add_comm, R.add_neg]

private lemma r_add_left_cancel {a b c : R.Carrier} (h : R.add a b = R.add a c) : b = c := by
  have h1 := congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, ← R.add_assoc, r_neg_add, R.zero_add, R.zero_add] at h1
  exact h1

private lemma r_mul_one (a : R.Carrier) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

private lemma r_right_distrib (a b c : R.Carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

private lemma r_mul_zero (a : R.Carrier) : R.mul a R.zero = R.zero := by
  have h : R.add (R.mul a R.zero) (R.mul a R.zero) = R.add (R.mul a R.zero) R.zero := by
    rw [← R.left_distrib, R.zero_add, r_add_zero]
  exact r_add_left_cancel R h

private lemma r_zero_mul (a : R.Carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, r_mul_zero]

private lemma r_neg_eq {a b : R.Carrier} (h : R.add a b = R.zero) : b = R.neg a := by
  apply r_add_left_cancel R (a := a)
  rw [h, R.add_neg]

private lemma r_neg_zero : R.neg R.zero = R.zero :=
  (r_neg_eq R (R.zero_add R.zero)).symm

private lemma r_neg_neg (a : R.Carrier) : R.neg (R.neg a) = a :=
  (r_neg_eq R (r_neg_add R a)).symm

private lemma r_add_four (a b c d : R.Carrier) :
    R.add (R.add a b) (R.add c d) = R.add (R.add a c) (R.add b d) := by
  rw [R.add_assoc, ← R.add_assoc b c d, R.add_comm b c, R.add_assoc c b d, ← R.add_assoc]

private lemma r_neg_add_distrib (a b : R.Carrier) :
    R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  symm; apply r_neg_eq R
  rw [r_add_four R a b (R.neg a) (R.neg b), R.add_neg, R.add_neg, R.zero_add]

private lemma r_mul_neg (a b : R.Carrier) : R.mul a (R.neg b) = R.neg (R.mul a b) := by
  apply r_neg_eq R
  rw [← R.left_distrib, R.add_neg, r_mul_zero]

private lemma r_neg_mul (a b : R.Carrier) : R.mul (R.neg a) b = R.neg (R.mul a b) := by
  rw [R.mul_comm, r_mul_neg, R.mul_comm]

private lemma r_sub_zero (a : R.Carrier) : rsub R a R.zero = a := by
  simp only [rsub, r_neg_zero, r_add_zero]

private lemma r_sub_self (a : R.Carrier) : rsub R a a = R.zero :=
  R.add_neg a

private lemma r_add_sub_cancel (a b : R.Carrier) : rsub R (R.add a b) b = a := by
  simp only [rsub, R.add_assoc, R.add_neg, r_add_zero]

private lemma r_sub_add_cancel (a b : R.Carrier) : R.add (rsub R a b) b = a := by
  simp only [rsub, R.add_assoc, r_neg_add, r_add_zero]

private lemma r_mul_sub (a b c : R.Carrier) :
    R.mul a (rsub R b c) = rsub R (R.mul a b) (R.mul a c) := by
  simp only [rsub, R.left_distrib, r_mul_neg]

private lemma r_sub_mul (a b c : R.Carrier) :
    R.mul (rsub R a b) c = rsub R (R.mul a c) (R.mul b c) := by
  simp only [rsub, r_right_distrib, r_neg_mul]

-- intCast homomorphism properties

private lemma natCast_add (m n : Nat) :
    natCast R (m + n) = R.add (natCast R m) (natCast R n) := by
  induction n with
  | zero => simp [natCast, r_add_zero]
  | succ n ih =>
    rw [← Nat.add_assoc, natCast, ih, natCast, R.add_assoc]

private lemma natCast_mul (m n : Nat) :
    natCast R (m * n) = R.mul (natCast R m) (natCast R n) := by
  induction n with
  | zero => simp [natCast, r_mul_zero]
  | succ n ih =>
    rw [Nat.mul_succ, natCast_add, ih, natCast, R.left_distrib, r_mul_one]

private lemma intCast_zero : intCast R 0 = R.zero := rfl

private lemma intCast_one : intCast R 1 = R.one := by
  simp [intCast, natCast, R.zero_add]

private lemma intCast_neg (x : Int) : intCast R (-x) = R.neg (intCast R x) := by
  cases x with
  | ofNat k =>
    cases k with
    | zero => simp [intCast, natCast, r_neg_zero]
    | succ k => rfl
  | negSucc k =>
    have : -Int.negSucc k = Int.ofNat (k + 1) := rfl
    rw [this]
    simp [intCast, r_neg_neg]

private lemma intCast_add_nat (x : Int) (n : Nat) :
    intCast R (x + (n : Int)) = R.add (intCast R x) (natCast R n) := by
  induction n with
  | zero => simp [natCast, r_add_zero]
  | succ n ih =>
    have h1 : x + ((n + 1 : Nat) : Int) = (x + (n : Int)) + 1 := by omega
    rw [h1, natCast, ← R.add_assoc, ← ih]
    generalize x + (n : Int) = y
    cases y with
    | ofNat k =>
      have : Int.ofNat k + 1 = Int.ofNat (k + 1) := rfl
      rw [this]; rfl
    | negSucc k =>
      cases k with
      | zero =>
        have : Int.negSucc 0 + 1 = 0 := rfl
        rw [this]
        simp [intCast, natCast, R.zero_add, r_neg_add]
      | succ k =>
        have : Int.negSucc (k + 1) + 1 = Int.negSucc k := by omega
        rw [this]
        simp only [intCast, natCast, r_neg_add_distrib, R.add_assoc, r_neg_add, r_add_zero]

private lemma intCast_add (x y : Int) :
    intCast R (x + y) = R.add (intCast R x) (intCast R y) := by
  cases y with
  | ofNat n => exact intCast_add_nat R x n
  | negSucc n =>
    have h1 : x + Int.negSucc n = -((-x) + ((n + 1 : Nat) : Int)) := by omega
    rw [h1, intCast_neg, intCast_add_nat, intCast_neg, r_neg_add_distrib, r_neg_neg]
    rfl

private lemma intCast_sub (x y : Int) :
    intCast R (x - y) = rsub R (intCast R x) (intCast R y) := by
  have h1 : x - y = x + (-y) := by omega
  rw [h1, intCast_add, intCast_neg]
  rfl

private lemma intCast_mul (x y : Int) :
    intCast R (x * y) = R.mul (intCast R x) (intCast R y) := by
  cases x with
  | ofNat m =>
    cases y with
    | ofNat n => exact natCast_mul R m n
    | negSucc n =>
      have h1 : Int.ofNat m * Int.negSucc n = -Int.ofNat (m * (n + 1)) := by
        change (m : Int) * (-(n + 1 : Int)) = -((m * (n + 1) : Nat) : Int)
        rw [Int.mul_neg]; simp [Int.natCast_mul]
      rw [h1, intCast_neg, intCast, natCast_mul, ← r_mul_neg]
      rfl
  | negSucc m =>
    cases y with
    | ofNat n =>
      have h1 : Int.negSucc m * Int.ofNat n = -Int.ofNat ((m + 1) * n) := by
        change (-(m + 1 : Int)) * (n : Int) = -(((m + 1) * n : Nat) : Int)
        rw [Int.neg_mul]; simp [Int.natCast_mul]
      rw [h1, intCast_neg, intCast, natCast_mul, ← r_neg_mul]
      rfl
    | negSucc n =>
      have h1 : Int.negSucc m * Int.negSucc n = Int.ofNat ((m + 1) * (n + 1)) := by
        change (-(m + 1 : Int)) * (-(n + 1 : Int)) = (((m + 1) * (n + 1) : Nat) : Int)
        rw [Int.neg_mul_neg]; simp [Int.natCast_mul]
      rw [h1, intCast, natCast_mul]
      simp only [intCast, r_neg_mul, r_mul_neg, r_neg_neg]

-- sumFin helpers

private lemma sumFin_congr (n : Nat) {f g : Fin n → R.Carrier} (h : ∀ i, f i = g i) :
    sumFin R n f = sumFin R n g := by
  have : f = g := funext h
  rw [this]

private lemma sumFin_zero (n : Nat) : sumFin R n (fun _ => R.zero) = R.zero := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumFin, ih, R.zero_add]

private lemma sumFin_eq_zero (n : Nat) (f : Fin n → R.Carrier) (hf : ∀ i, f i = R.zero) :
    sumFin R n f = R.zero := by
  rw [sumFin_congr R n hf, sumFin_zero]

private lemma sumFin_add (n : Nat) (f g : Fin n → R.Carrier) :
    sumFin R n (fun i => R.add (f i) (g i)) = R.add (sumFin R n f) (sumFin R n g) := by
  induction n with
  | zero => simp [sumFin, R.zero_add]
  | succ n ih =>
    simp only [sumFin]
    rw [ih, r_add_four]

private lemma sumFin_neg (n : Nat) (f : Fin n → R.Carrier) :
    sumFin R n (fun i => R.neg (f i)) = R.neg (sumFin R n f) := by
  induction n with
  | zero => simp [sumFin, r_neg_zero]
  | succ n ih =>
    simp only [sumFin]
    rw [ih, r_neg_add_distrib]

private lemma sumFin_sub (n : Nat) (f g : Fin n → R.Carrier) :
    sumFin R n (fun i => rsub R (f i) (g i)) = rsub R (sumFin R n f) (sumFin R n g) := by
  simp only [rsub, sumFin_add, sumFin_neg]

private lemma sumFin_mul_right (n : Nat) (f : Fin n → R.Carrier) (c : R.Carrier) :
    sumFin R n (fun i => R.mul (f i) c) = R.mul (sumFin R n f) c := by
  induction n with
  | zero => simp [sumFin, r_zero_mul]
  | succ n ih =>
    simp only [sumFin]
    rw [ih, r_right_distrib]

private lemma sumFin_comm (m n : Nat) (F : Fin m → Fin n → R.Carrier) :
    sumFin R m (fun i => sumFin R n (fun j => F i j)) =
    sumFin R n (fun j => sumFin R m (fun i => F i j)) := by
  induction m with
  | zero =>
    simp only [sumFin]
    rw [sumFin_zero]
  | succ m ihm =>
    simp only [sumFin]
    rw [ihm, ← sumFin_add]

private lemma intCast_sumFinInt (n : Nat) (f : Fin n → Int) :
    intCast R (sumFinInt n f) = sumFin R n (fun i => intCast R (f i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFinInt, sumFin]
    rw [intCast_add, ih]

-- Part 1: Simplicial cochain complex and Kronecker pairing duality

private lemma cobdry1_cobdry0 {n : Nat} (K : SimplicialComplex n)
    (f : Cochain0 R n) (a b c : Fin n) :
    cobdry1 R K (cobdry0 R K f) a b c = R.zero := by
  simp only [cobdry1]
  cases h : K.hasFace a b c
  · rfl
  · obtain ⟨hab, hbc, hac⟩ := K.face_edges a b c h
    simp only [cobdry0, hab, hbc, hac, ite_true, rsub, r_neg_add_distrib, r_neg_neg]
    -- ((f c + -f b) + (-f c + f a)) + (f b + -f a) = 0
    rw [r_add_four R (f c) (R.neg (f b)) (R.neg (f c)) (f a), R.add_neg, R.zero_add]
    rw [r_add_four R (R.neg (f b)) (f a) (f b) (R.neg (f a)), r_neg_add, R.add_neg, R.zero_add]

private lemma cobdry2_cobdry1 {n : Nat} (K : SimplicialComplex n)
    (α : Cochain1 R n) (a b c d : Fin n) :
    cobdry2 R K (cobdry1 R K α) a b c d = R.zero := by
  simp only [cobdry2]
  cases h : K.hasTet a b c d
  · rfl
  · obtain ⟨hbcd, hacd, habd, habc⟩ := K.tet_faces a b c d h
    simp only [cobdry1, hbcd, hacd, habd, habc, ite_true, rsub, r_neg_add_distrib, r_neg_neg]
    -- (((α c d + -α b d) + α b c) + ((α b d + -α a d) + α a b))
    -- + (((-α c d + α a d) + -α a c) + ((-α b c + α a c) + -α a b)) = 0
    let x1 := α c d; let x2 := α b d; let x3 := α b c
    let x4 := α a d; let x5 := α a b; let x6 := α a c
    change R.add
      (R.add (R.add (R.add x1 (R.neg x2)) x3) (R.add (R.add x2 (R.neg x4)) x5))
      (R.add (R.add (R.add (R.neg x1) x4) (R.neg x6)) (R.add (R.add (R.neg x3) x6) (R.neg x5))) = R.zero
    -- Pair (1st + 3rd) and (2nd + 4th)
    rw [r_add_four R (R.add (R.add x1 (R.neg x2)) x3) (R.add (R.add x2 (R.neg x4)) x5)
                     (R.add (R.add (R.neg x1) x4) (R.neg x6)) (R.add (R.add (R.neg x3) x6) (R.neg x5))]
    -- Simplify 1st + 3rd = (-x2 + x4) + (x3 + -x6)
    have h13 : R.add (R.add (R.add x1 (R.neg x2)) x3) (R.add (R.add (R.neg x1) x4) (R.neg x6)) =
        R.add (R.add (R.neg x2) x4) (R.add x3 (R.neg x6)) := by
      rw [r_add_four R (R.add x1 (R.neg x2)) x3 (R.add (R.neg x1) x4) (R.neg x6),
          r_add_four R x1 (R.neg x2) (R.neg x1) x4, R.add_neg, R.zero_add]
    -- Simplify 2nd + 4th = (x2 + -x4) + (-x3 + x6)
    have h24 : R.add (R.add (R.add x2 (R.neg x4)) x5) (R.add (R.add (R.neg x3) x6) (R.neg x5)) =
        R.add (R.add x2 (R.neg x4)) (R.add (R.neg x3) x6) := by
      rw [r_add_four R (R.add x2 (R.neg x4)) x5 (R.add (R.neg x3) x6) (R.neg x5),
          R.add_neg, r_add_zero]
    rw [h13, h24]
    rw [r_add_four R (R.add (R.neg x2) x4) (R.add x3 (R.neg x6))
                     (R.add x2 (R.neg x4)) (R.add (R.neg x3) x6)]
    rw [r_add_four R (R.neg x2) x4 x2 (R.neg x4), r_neg_add, R.add_neg, R.zero_add]
    rw [r_add_four R x3 (R.neg x6) (R.neg x3) x6, R.add_neg, r_neg_add, R.zero_add, R.zero_add]

private lemma pair1_cobdry0 {n : Nat} (K : SimplicialComplex n)
    (f : Cochain0 R n) (c : Chain1 n) :
    pair1 R K (cobdry0 R K f) c = pair0 R f (bdry1 K c) := by
  simp only [pair1, pair0, cobdry0, bdry1]
  have hL : sumFin R n (fun a => sumFin R n (fun b =>
      if K.hasEdge a b then R.mul (intCast R (c a b)) (if K.hasEdge a b then rsub R (f b) (f a) else R.zero)
      else R.zero)) =
      rsub R
        (sumFin R n (fun a => sumFin R n (fun b => if K.hasEdge a b then R.mul (intCast R (c a b)) (f b) else R.zero)))
        (sumFin R n (fun a => sumFin R n (fun b => if K.hasEdge a b then R.mul (intCast R (c a b)) (f a) else R.zero))) := by
    rw [← sumFin_sub]
    apply sumFin_congr; intro a
    rw [← sumFin_sub]
    apply sumFin_congr; intro b
    cases K.hasEdge a b
    · simp [r_sub_zero]
    · simp [r_mul_sub]
  rw [hL]
  have hR : sumFin R n (fun v => R.mul (intCast R (sumFinInt n (fun a => if K.hasEdge a v then c a v else 0) -
      sumFinInt n (fun b => if K.hasEdge v b then c v b else 0))) (f v)) =
      rsub R
        (sumFin R n (fun v => sumFin R n (fun a => if K.hasEdge a v then R.mul (intCast R (c a v)) (f v) else R.zero)))
        (sumFin R n (fun v => sumFin R n (fun b => if K.hasEdge v b then R.mul (intCast R (c v b)) (f v) else R.zero))) := by
    rw [← sumFin_sub]
    apply sumFin_congr; intro v
    rw [intCast_sub, r_sub_mul, intCast_sumFinInt, intCast_sumFinInt, ← sumFin_mul_right, ← sumFin_mul_right]
    congr 1
    · apply sumFin_congr; intro a
      cases K.hasEdge a v <;> simp [intCast_zero, r_zero_mul]
    · apply sumFin_congr; intro b
      cases K.hasEdge v b <;> simp [intCast_zero, r_zero_mul]
  rw [hR]
  congr 1
  exact sumFin_comm R n n _

private lemma pair2_cobdry1 {n : Nat} (K : SimplicialComplex n)
    (α : Cochain1 R n) (c : Chain2 n) :
    pair2 R K (cobdry1 R K α) c = pair1 R K α (bdry2 K c) := by
  simp only [pair2, pair1, cobdry1, bdry2]
  have hL : sumFin R n (fun a => sumFin R n (fun b => sumFin R n (fun d =>
      if K.hasFace a b d then R.mul (intCast R (c a b d)) (if K.hasFace a b d then R.add (rsub R (α b d) (α a d)) (α a b) else R.zero)
      else R.zero))) =
      R.add
        (rsub R
          (sumFin R n (fun a => sumFin R n (fun b => sumFin R n (fun d =>
            if K.hasFace a b d then R.mul (intCast R (c a b d)) (α b d) else R.zero))))
          (sumFin R n (fun a => sumFin R n (fun b => sumFin R n (fun d =>
            if K.hasFace a b d then R.mul (intCast R (c a b d)) (α a d) else R.zero)))))
        (sumFin R n (fun a => sumFin R n (fun b => sumFin R n (fun d =>
          if K.hasFace a b d then R.mul (intCast R (c a b d)) (α a b) else R.zero)))) := by
    rw [← sumFin_sub, ← sumFin_add]
    apply sumFin_congr; intro a
    rw [← sumFin_sub, ← sumFin_add]
    apply sumFin_congr; intro b
    rw [← sumFin_sub, ← sumFin_add]
    apply sumFin_congr; intro d
    cases K.hasFace a b d
    · simp [r_sub_zero, R.zero_add]
    · simp [R.left_distrib, r_mul_sub]
  rw [hL]
  have hR : sumFin R n (fun u => sumFin R n (fun v =>
      if K.hasEdge u v then
        R.mul (intCast R (sumFinInt n (fun a => if K.hasFace a u v then c a u v else 0) -
          sumFinInt n (fun b => if K.hasFace u b v then c u b v else 0) +
          sumFinInt n (fun d => if K.hasFace u v d then c u v d else 0))) (α u v)
      else R.zero)) =
      R.add
        (rsub R
          (sumFin R n (fun u => sumFin R n (fun v => sumFin R n (fun a =>
            if K.hasFace a u v then R.mul (intCast R (c a u v)) (α u v) else R.zero))))
          (sumFin R n (fun u => sumFin R n (fun v => sumFin R n (fun b =>
            if K.hasFace u b v then R.mul (intCast R (c u b v)) (α u v) else R.zero)))))
        (sumFin R n (fun u => sumFin R n (fun v => sumFin R n (fun d =>
          if K.hasFace u v d then R.mul (intCast R (c u v d)) (α u v) else R.zero)))) := by
    rw [← sumFin_sub, ← sumFin_add]
    apply sumFin_congr; intro u
    rw [← sumFin_sub, ← sumFin_add]
    apply sumFin_congr; intro v
    cases huv : K.hasEdge u v
    · have h1 : sumFin R n (fun a => if K.hasFace a u v then R.mul (intCast R (c a u v)) (α u v) else R.zero) = R.zero :=
        sumFin_eq_zero R n _ fun a => by
          cases hf : K.hasFace a u v
          · rfl
          · exfalso; have := (K.face_edges a u v hf).2.1; rw [huv] at this; exact Bool.noConfusion this
      have h2 : sumFin R n (fun b => if K.hasFace u b v then R.mul (intCast R (c u b v)) (α u v) else R.zero) = R.zero :=
        sumFin_eq_zero R n _ fun b => by
          cases hf : K.hasFace u b v
          · rfl
          · exfalso; have := (K.face_edges u b v hf).2.2; rw [huv] at this; exact Bool.noConfusion this
      have h3 : sumFin R n (fun d => if K.hasFace u v d then R.mul (intCast R (c u v d)) (α u v) else R.zero) = R.zero :=
        sumFin_eq_zero R n _ fun d => by
          cases hf : K.hasFace u v d
          · rfl
          · exfalso; have := (K.face_edges u v d hf).1; rw [huv] at this; exact Bool.noConfusion this
      simp [h1, h2, h3, r_sub_zero, R.zero_add]
    · simp only [ite_true]
      rw [intCast_add, intCast_sub, r_right_distrib, r_sub_mul,
          intCast_sumFinInt, intCast_sumFinInt, intCast_sumFinInt,
          ← sumFin_mul_right, ← sumFin_mul_right, ← sumFin_mul_right]
      congr 1
      · congr 1
        · apply sumFin_congr; intro a; cases K.hasFace a u v <;> simp [intCast_zero, r_zero_mul]
        · apply sumFin_congr; intro b; cases K.hasFace u b v <;> simp [intCast_zero, r_zero_mul]
      · apply sumFin_congr; intro d; cases K.hasFace u v d <;> simp [intCast_zero, r_zero_mul]
  rw [hR]
  congr 1
  · congr 1
    · -- sum a, b, d -> sum b, d, a
      rw [sumFin_comm R n n (fun a b => sumFin R n (fun d => if K.hasFace a b d then R.mul (intCast R (c a b d)) (α b d) else R.zero))]
      apply sumFin_congr; intro b
      exact sumFin_comm R n n _
    · -- sum a, b, d -> sum a, d, b
      apply sumFin_congr; intro a
      exact sumFin_comm R n n _

private lemma pair3_cobdry2 {n : Nat} (K : SimplicialComplex n)
    (β : Cochain2 R n) (c : Chain3 n) :
    pair3 R K (cobdry2 R K β) c = pair2 R K β (bdry3 K c) := by
  simp only [pair3, pair2, cobdry2, bdry3]
  have hL : sumFin R n (fun a => sumFin R n (fun b => sumFin R n (fun d => sumFin R n (fun e =>
      if K.hasTet a b d e then
        R.mul (intCast R (c a b d e))
          (if K.hasTet a b d e then rsub R (R.add (β b d e) (β a b e)) (R.add (β a d e) (β a b d)) else R.zero)
      else R.zero)))) =
      rsub R
        (R.add
          (sumFin R n (fun a => sumFin R n (fun b => sumFin R n (fun d => sumFin R n (fun e =>
            if K.hasTet a b d e then R.mul (intCast R (c a b d e)) (β b d e) else R.zero)))))
          (sumFin R n (fun a => sumFin R n (fun b => sumFin R n (fun d => sumFin R n (fun e =>
            if K.hasTet a b d e then R.mul (intCast R (c a b d e)) (β a b e) else R.zero))))))
        (R.add
          (sumFin R n (fun a => sumFin R n (fun b => sumFin R n (fun d => sumFin R n (fun e =>
            if K.hasTet a b d e then R.mul (intCast R (c a b d e)) (β a d e) else R.zero)))))
          (sumFin R n (fun a => sumFin R n (fun b => sumFin R n (fun d => sumFin R n (fun e =>
            if K.hasTet a b d e then R.mul (intCast R (c a b d e)) (β a b d) else R.zero)))))) := by
    rw [← sumFin_add, ← sumFin_add, ← sumFin_sub]
    apply sumFin_congr; intro a
    rw [← sumFin_add, ← sumFin_add, ← sumFin_sub]
    apply sumFin_congr; intro b
    rw [← sumFin_add, ← sumFin_add, ← sumFin_sub]
    apply sumFin_congr; intro d
    rw [← sumFin_add, ← sumFin_add, ← sumFin_sub]
    apply sumFin_congr; intro e
    cases K.hasTet a b d e
    · simp [r_sub_zero, R.zero_add]
    · simp [R.left_distrib, r_mul_sub]
  rw [hL]
  have hR : sumFin R n (fun u => sumFin R n (fun v => sumFin R n (fun w =>
      if K.hasFace u v w then
        R.mul (intCast R (sumFinInt n (fun a => if K.hasTet a u v w then c a u v w else 0) -
          sumFinInt n (fun b => if K.hasTet u b v w then c u b v w else 0) +
          sumFinInt n (fun d => if K.hasTet u v d w then c u v d w else 0) -
          sumFinInt n (fun e => if K.hasTet u v w e then c u v w e else 0))) (β u v w)
      else R.zero))) =
      rsub R
        (R.add
          (sumFin R n (fun u => sumFin R n (fun v => sumFin R n (fun w => sumFin R n (fun a =>
            if K.hasTet a u v w then R.mul (intCast R (c a u v w)) (β u v w) else R.zero)))))
          (sumFin R n (fun u => sumFin R n (fun v => sumFin R n (fun w => sumFin R n (fun d =>
            if K.hasTet u v d w then R.mul (intCast R (c u v d w)) (β u v w) else R.zero))))))
        (R.add
          (sumFin R n (fun u => sumFin R n (fun v => sumFin R n (fun w => sumFin R n (fun b =>
            if K.hasTet u b v w then R.mul (intCast R (c u b v w)) (β u v w) else R.zero)))))
          (sumFin R n (fun u => sumFin R n (fun v => sumFin R n (fun w => sumFin R n (fun e =>
            if K.hasTet u v w e then R.mul (intCast R (c u v w e)) (β u v w) else R.zero)))))) := by
    rw [← sumFin_add, ← sumFin_add, ← sumFin_sub]
    apply sumFin_congr; intro u
    rw [← sumFin_add, ← sumFin_add, ← sumFin_sub]
    apply sumFin_congr; intro v
    rw [← sumFin_add, ← sumFin_add, ← sumFin_sub]
    apply sumFin_congr; intro w
    cases huvw : K.hasFace u v w
    · have h1 : sumFin R n (fun a => if K.hasTet a u v w then R.mul (intCast R (c a u v w)) (β u v w) else R.zero) = R.zero :=
        sumFin_eq_zero R n _ fun a => by
          cases ht : K.hasTet a u v w
          · rfl
          · exfalso; have := (K.tet_faces a u v w ht).1; rw [huvw] at this; exact Bool.noConfusion this
      have h2 : sumFin R n (fun b => if K.hasTet u b v w then R.mul (intCast R (c u b v w)) (β u v w) else R.zero) = R.zero :=
        sumFin_eq_zero R n _ fun b => by
          cases ht : K.hasTet u b v w
          · rfl
          · exfalso; have := (K.tet_faces u b v w ht).2.1; rw [huvw] at this; exact Bool.noConfusion this
      have h3 : sumFin R n (fun d => if K.hasTet u v d w then R.mul (intCast R (c u v d w)) (β u v w) else R.zero) = R.zero :=
        sumFin_eq_zero R n _ fun d => by
          cases ht : K.hasTet u v d w
          · rfl
          · exfalso; have := (K.tet_faces u v d w ht).2.2.1; rw [huvw] at this; exact Bool.noConfusion this
      have h4 : sumFin R n (fun e => if K.hasTet u v w e then R.mul (intCast R (c u v w e)) (β u v w) else R.zero) = R.zero :=
        sumFin_eq_zero R n _ fun e => by
          cases ht : K.hasTet u v w e
          · rfl
          · exfalso; have := (K.tet_faces u v w e ht).2.2.2; rw [huvw] at this; exact Bool.noConfusion this
      simp [h1, h2, h3, h4, r_sub_zero, R.zero_add]
    · simp only [ite_true]
      have hrearr : ∀ p q r s : R.Carrier,
          rsub R (R.add (rsub R p q) r) s = rsub R (R.add p r) (R.add q s) := by
        intro p q r s
        simp only [rsub, r_neg_add_distrib]
        rw [R.add_assoc (R.add p (R.neg q)) r (R.neg s)]
        exact r_add_four R p (R.neg q) r (R.neg s)
      rw [intCast_sub, intCast_add, intCast_sub, r_sub_mul, r_right_distrib, r_sub_mul, hrearr,
          intCast_sumFinInt, intCast_sumFinInt, intCast_sumFinInt, intCast_sumFinInt,
          ← sumFin_mul_right, ← sumFin_mul_right, ← sumFin_mul_right, ← sumFin_mul_right]
      congr 1 <;> congr 1
      · apply sumFin_congr; intro a; cases K.hasTet a u v w <;> simp [intCast_zero, r_zero_mul]
      · apply sumFin_congr; intro d; cases K.hasTet u v d w <;> simp [intCast_zero, r_zero_mul]
      · apply sumFin_congr; intro b; cases K.hasTet u b v w <;> simp [intCast_zero, r_zero_mul]
      · apply sumFin_congr; intro e; cases K.hasTet u v w e <;> simp [intCast_zero, r_zero_mul]
  rw [hR]
  congr 1 <;> congr 1
  · -- sum a, b, d, e -> sum b, d, e, a
    rw [sumFin_comm R n n (fun a b => sumFin R n (fun d => sumFin R n (fun e =>
      if K.hasTet a b d e then R.mul (intCast R (c a b d e)) (β b d e) else R.zero)))]
    apply sumFin_congr; intro b
    rw [sumFin_comm R n n (fun a d => sumFin R n (fun e =>
      if K.hasTet a b d e then R.mul (intCast R (c a b d e)) (β b d e) else R.zero))]
    apply sumFin_congr; intro d
    exact sumFin_comm R n n _
  · -- sum a, b, d, e -> sum a, b, e, d
    apply sumFin_congr; intro a
    apply sumFin_congr; intro b
    exact sumFin_comm R n n _
  · -- sum a, b, d, e -> sum a, d, e, b
    apply sumFin_congr; intro a
    rw [sumFin_comm R n n (fun b d => sumFin R n (fun e =>
      if K.hasTet a b d e then R.mul (intCast R (c a b d e)) (β a d e) else R.zero))]
    apply sumFin_congr; intro d
    exact sumFin_comm R n n _

end RingAlg

private lemma part1 (R : CommRing) (n : Nat) (K : SimplicialComplex n) :
    (∀ (f : Cochain0 R n) (a b c : Fin n), cobdry1 R K (cobdry0 R K f) a b c = R.zero) ∧
    (∀ (α : Cochain1 R n) (a b c d : Fin n), cobdry2 R K (cobdry1 R K α) a b c d = R.zero) ∧
    (∀ (f : Cochain0 R n) (c : Chain1 n), pair1 R K (cobdry0 R K f) c = pair0 R f (bdry1 K c)) ∧
    (∀ (α : Cochain1 R n) (c : Chain2 n), pair2 R K (cobdry1 R K α) c = pair1 R K α (bdry2 K c)) ∧
    (∀ (β : Cochain2 R n) (c : Chain3 n), pair3 R K (cobdry2 R K β) c = pair2 R K β (bdry3 K c)) :=
  ⟨cobdry1_cobdry0 R K, cobdry2_cobdry1 R K, pair1_cobdry0 R K, pair2_cobdry1 R K, pair3_cobdry2 R K⟩

-- Part 2: Degree-1 circular coordinates

private lemma part2 (R : CommRing) (n : Nat) (K : SimplicialComplex n) :
    (∀ (α₀ : Chain1 n) (f : Cochain0 R n) (α : Cochain1 R n),
      (∀ a b : Fin n, K.hasEdge a b = true →
        α a b = R.add (intCast R (α₀ a b)) (cobdry0 R K f a b)) →
      HasCircularLift R K α f) ∧
    (∀ (α : Cochain1 R n) (θ : Cochain0 R n),
      HasCircularLift R K α θ →
      ∀ (z : Chain1 n), IsCycle1 K z → ∃ m : Int, pair1 R K α z = intCast R m) := by
  constructor
  · intro α₀ f α hα a b hab
    refine ⟨α₀ a b, ?_⟩
    rw [hα a b hab]
    simp only [cobdry0, hab, ite_true, r_add_sub_cancel]
  · intro α θ hlift z hz
    let m : Fin n → Fin n → Int := fun a b =>
      if h : K.hasEdge a b = true then Classical.choose (hlift a b h) else 0
    have hm : ∀ a b, K.hasEdge a b = true → α a b = R.add (intCast R (m a b)) (cobdry0 R K θ a b) := by
      intro a b hab
      have hspec := Classical.choose_spec (hlift a b hab)
      have hmeq : m a b = Classical.choose (hlift a b hab) := dif_pos hab
      rw [hmeq]
      simp only [cobdry0, hab, ite_true]
      rw [← hspec, r_sub_add_cancel]
    refine ⟨sumFinInt n (fun a => sumFinInt n (fun b => if K.hasEdge a b then z a b * m a b else 0)), ?_⟩
    have hsplit : pair1 R K α z =
        R.add (pair1 R K (fun a b => intCast R (m a b)) z) (pair1 R K (cobdry0 R K θ) z) := by
      simp only [pair1]
      rw [← sumFin_add]
      apply sumFin_congr; intro a
      rw [← sumFin_add]
      apply sumFin_congr; intro b
      cases hab : K.hasEdge a b
      · simp [R.zero_add]
      · simp only [ite_true, hm a b hab, R.left_distrib]
    rw [hsplit, pair1_cobdry0]
    have h0 : pair0 R θ (bdry1 K z) = R.zero := by
      simp only [pair0]
      rw [← sumFin_zero R n]
      apply sumFin_congr; intro v
      rw [hz v, intCast_zero, r_zero_mul]
    rw [h0, r_add_zero]
    simp only [pair1]
    rw [intCast_sumFinInt]
    apply sumFin_congr; intro a
    rw [intCast_sumFinInt]
    apply sumFin_congr; intro b
    cases K.hasEdge a b
    · rfl
    · simp [intCast_mul]

-- Part 3: Degree-2 integrality obstruction

private lemma pair2_fundCycleS2_eq (R : CommRing) (β : Cochain2 R 4) :
    pair2 R sphereS2 β fundCycleS2 =
      R.add (rsub R (β 1 2 3) (β 0 2 3)) (rsub R (β 0 1 3) (β 0 1 2)) := by
  have hm1 : intCast R (-1) = R.neg R.one := by
    rw [intCast_neg, intCast_one]
  have h3 : (3 : Fin 4).val = 3 := rfl
  simp [pair2, sumFin, sphereS2, fundCycleS2, h3, r_add_zero, R.zero_add,
        intCast_one, hm1, r_neg_mul, R.one_mul, rsub]
  rw [R.add_assoc (R.add (R.neg (β 0 1 2)) (β 0 1 3)),
      R.add_comm (R.add (R.neg (β 0 1 2)) (β 0 1 3)),
      R.add_comm (R.neg (β 0 2 3)) (β 1 2 3),
      R.add_comm (R.neg (β 0 1 2)) (β 0 1 3)]

private lemma isCycle2_sphereS2_gen (z : Chain2 4) (hz : IsCycle2 sphereS2 z) :
    ∃ d : Int, ∀ a b c : Fin 4, sphereS2.hasFace a b c = true → z a b c = d * fundCycleS2 a b c := by
  refine ⟨z 1 2 3, ?_⟩
  have h23 := hz 2 3
  have h13 := hz 1 3
  have h01 := hz 0 1
  simp [bdry2, sumFinInt, sphereS2] at h23 h13 h01
  intro ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ hface
  simp only [sphereS2] at hface
  have hlt := of_decide_eq_true hface
  have hcases : (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 0 ∧ b = 1 ∧ c = 3) ∨
                (a = 0 ∧ b = 2 ∧ c = 3) ∨ (a = 1 ∧ b = 2 ∧ c = 3) := by omega
  rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · change z 0 1 2 = z 1 2 3 * (-1); omega
  · change z 0 1 3 = z 1 2 3 * 1; omega
  · change z 0 2 3 = z 1 2 3 * (-1); omega
  · change z 1 2 3 = z 1 2 3 * 1; omega

private lemma part3 :
    IsCycle2 sphereS2 fundCycleS2 ∧
    (∀ (z : Chain2 4), IsCycle2 sphereS2 z →
      ∃ d : Int, ∀ a b c : Fin 4, sphereS2.hasFace a b c = true →
        z a b c = d * fundCycleS2 a b c) ∧
    (∀ (R : CommRing) (n : Nat) (K : SimplicialComplex n)
       (Φ : Chain2 n → Chain2 4)
       (_hΦ : ∀ z : Chain2 n, IsCycle2 K z → IsCycle2 sphereS2 (Φ z))
       (ω : Cochain2 R 4)
       (_hω : pair2 R sphereS2 ω fundCycleS2 = R.one)
       (z : Chain2 n),
      IsCycle2 K z → ∃ d : Int, pair2 R sphereS2 ω (Φ z) = intCast R d) ∧
    (∀ (R : CommRing) (n : Nat) (K : SimplicialComplex n)
       (β : Cochain2 R n) (β₀ : Chain2 n) (η : Cochain1 R n),
      (∀ a b c : Fin n, K.hasFace a b c = true →
        β a b c = R.add (intCast R (β₀ a b c)) (cobdry1 R K η a b c)) →
      ∀ (z : Chain2 n), IsCycle2 K z → ∃ m : Int, pair2 R K β z = intCast R m) := by
  refine ⟨by intro u v; simp [bdry2, sumFinInt, sphereS2, fundCycleS2]; revert u v; decide,
          isCycle2_sphereS2_gen, ?_, ?_⟩
  · intro R n K Φ hΦ ω hω z hz
    obtain ⟨d, hd⟩ := isCycle2_sphereS2_gen (Φ z) (hΦ z hz)
    refine ⟨d, ?_⟩
    have hmul : pair2 R sphereS2 ω (Φ z) = R.mul (intCast R d) (pair2 R sphereS2 ω fundCycleS2) := by
      simp only [pair2]
      rw [R.mul_comm (intCast R d), ← sumFin_mul_right]
      apply sumFin_congr; intro a
      rw [← sumFin_mul_right]
      apply sumFin_congr; intro b
      rw [← sumFin_mul_right]
      apply sumFin_congr; intro c
      cases hf : sphereS2.hasFace a b c
      · simp [r_zero_mul]
      · simp only [ite_true, hd a b c hf, intCast_mul, R.mul_assoc]
        rw [R.mul_comm (intCast R d) (R.mul (intCast R (fundCycleS2 a b c)) (ω a b c)),
            ← R.mul_assoc, R.mul_assoc, R.mul_comm (ω a b c) (intCast R d), ← R.mul_assoc]
    rw [hmul, hω, r_mul_one]
  · intro R n K β β₀ η hβ z hz
    refine ⟨sumFinInt n (fun a => sumFinInt n (fun b => sumFinInt n (fun c =>
      if K.hasFace a b c then z a b c * β₀ a b c else 0))), ?_⟩
    have hsplit : pair2 R K β z =
        R.add (pair2 R K (fun a b c => intCast R (β₀ a b c)) z) (pair2 R K (cobdry1 R K η) z) := by
      simp only [pair2]
      rw [← sumFin_add]
      apply sumFin_congr; intro a
      rw [← sumFin_add]
      apply sumFin_congr; intro b
      rw [← sumFin_add]
      apply sumFin_congr; intro c
      cases hf : K.hasFace a b c
      · simp [R.zero_add]
      · simp only [ite_true, hβ a b c hf, R.left_distrib]
    rw [hsplit, pair2_cobdry1]
    have h0 : pair1 R K η (bdry2 K z) = R.zero :=
      sumFin_eq_zero R n _ fun u =>
        sumFin_eq_zero R n _ fun v => by
          cases K.hasEdge u v
          · rfl
          · simp [hz u v, intCast_zero, r_zero_mul]
    rw [h0, r_add_zero]
    simp only [pair2]
    rw [intCast_sumFinInt]
    apply sumFin_congr; intro a
    rw [intCast_sumFinInt]
    apply sumFin_congr; intro b
    rw [intCast_sumFinInt]
    apply sumFin_congr; intro c
    cases K.hasFace a b c
    · rfl
    · simp [intCast_mul]

-- Part 4: Exact integrality criterion on S^2 and dyadic rational witness Z[1/2]

private def dyadicRel (p q : Int × Nat) : Prop :=
  p.1 * (2 ^ q.2 : Int) = q.1 * (2 ^ p.2 : Int)

private def dyadicSetoid : Setoid (Int × Nat) where
  r := dyadicRel
  iseqv :=
    { refl := fun _ => rfl
      symm := fun h => h.symm
      trans := fun {p q r} hpq hqr => by
        simp only [dyadicRel] at hpq hqr ⊢
        have hpos : (2 ^ q.2 : Int) ≠ 0 := by
          have h1 : 0 < (2 : Nat) ^ q.2 := Nat.pow_pos (by decide)
          have h2 : ∀ k : Nat, (((2 : Nat) ^ k : Nat) : Int) = (2 : Int) ^ k := fun k => by
            induction k with
            | zero => rfl
            | succ k ih => rw [Nat.pow_succ, Int.natCast_mul, ih, Int.pow_succ]; rfl
          rw [← h2 q.2]; omega
        have hmul : (p.1 * (2 ^ r.2 : Int) - r.1 * (2 ^ p.2 : Int)) * (2 ^ q.2 : Int) = 0 := by
          have h1 : p.1 * (2 ^ r.2 : Int) * (2 ^ q.2 : Int) = (p.1 * (2 ^ q.2 : Int)) * (2 ^ r.2 : Int) := by
            rw [Int.mul_assoc, Int.mul_comm ((2 ^ r.2 : Int)) ((2 ^ q.2 : Int)), ← Int.mul_assoc]
          have h2 : r.1 * (2 ^ p.2 : Int) * (2 ^ q.2 : Int) = (r.1 * (2 ^ q.2 : Int)) * (2 ^ p.2 : Int) := by
            rw [Int.mul_assoc, Int.mul_comm ((2 ^ p.2 : Int)) ((2 ^ q.2 : Int)), ← Int.mul_assoc]
          rw [Int.sub_mul, h1, h2, hpq, ← hqr]
          rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm ((2 ^ p.2 : Int)) ((2 ^ r.2 : Int))]
          omega
        rcases Int.mul_eq_zero.mp hmul with h0 | h0
        · omega
        · exact absurd h0 hpos }

private abbrev Dyadic : Type := Quotient dyadicSetoid

private lemma int_two_pow_add (m n : Nat) : (2 ^ (m + n) : Int) = (2 ^ m : Int) * (2 ^ n : Int) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, Int.pow_succ, Int.pow_succ, ih, Int.mul_assoc]

private def dAdd : Dyadic → Dyadic → Dyadic :=
  Quotient.lift₂ (fun p q => Quotient.mk dyadicSetoid (p.1 * (2 ^ q.2 : Int) + q.1 * (2 ^ p.2 : Int), p.2 + q.2))
    (fun p₁ q₁ p₂ q₂ hp hq => Quotient.sound (by
      change dyadicRel _ _
      simp only [dyadicRel] at hp hq ⊢
      rw [int_two_pow_add p₂.2 q₂.2, int_two_pow_add p₁.2 q₁.2, Int.add_mul, Int.add_mul]
      have h1 : p₁.1 * (2 ^ q₁.2 : Int) * ((2 ^ p₂.2 : Int) * (2 ^ q₂.2 : Int)) =
          p₂.1 * (2 ^ q₂.2 : Int) * ((2 ^ p₁.2 : Int) * (2 ^ q₁.2 : Int)) := by
        calc p₁.1 * (2 ^ q₁.2 : Int) * ((2 ^ p₂.2 : Int) * (2 ^ q₂.2 : Int))
            = (p₁.1 * (2 ^ p₂.2 : Int)) * ((2 ^ q₁.2 : Int) * (2 ^ q₂.2 : Int)) := by grind
          _ = (p₂.1 * (2 ^ p₁.2 : Int)) * ((2 ^ q₁.2 : Int) * (2 ^ q₂.2 : Int)) := by rw [hp]
          _ = p₂.1 * (2 ^ q₂.2 : Int) * ((2 ^ p₁.2 : Int) * (2 ^ q₁.2 : Int)) := by grind
      have h2 : q₁.1 * (2 ^ p₁.2 : Int) * ((2 ^ p₂.2 : Int) * (2 ^ q₂.2 : Int)) =
          q₂.1 * (2 ^ p₂.2 : Int) * ((2 ^ p₁.2 : Int) * (2 ^ q₁.2 : Int)) := by
        calc q₁.1 * (2 ^ p₁.2 : Int) * ((2 ^ p₂.2 : Int) * (2 ^ q₂.2 : Int))
            = (q₁.1 * (2 ^ q₂.2 : Int)) * ((2 ^ p₁.2 : Int) * (2 ^ p₂.2 : Int)) := by grind
          _ = (q₂.1 * (2 ^ q₁.2 : Int)) * ((2 ^ p₁.2 : Int) * (2 ^ p₂.2 : Int)) := by rw [hq]
          _ = q₂.1 * (2 ^ p₂.2 : Int) * ((2 ^ p₁.2 : Int) * (2 ^ q₁.2 : Int)) := by grind
      rw [h1, h2]))

private def dNeg : Dyadic → Dyadic :=
  Quotient.lift (fun p => Quotient.mk dyadicSetoid (-p.1, p.2))
    (fun p₁ p₂ hp => Quotient.sound (by
      change dyadicRel _ _
      simp only [dyadicRel] at hp ⊢
      rw [Int.neg_mul, Int.neg_mul, hp]))

private def dMul : Dyadic → Dyadic → Dyadic :=
  Quotient.lift₂ (fun p q => Quotient.mk dyadicSetoid (p.1 * q.1, p.2 + q.2))
    (fun p₁ q₁ p₂ q₂ hp hq => Quotient.sound (by
      change dyadicRel _ _
      simp only [dyadicRel] at hp hq ⊢
      rw [int_two_pow_add p₂.2 q₂.2, int_two_pow_add p₁.2 q₁.2]
      calc p₁.1 * q₁.1 * ((2 ^ p₂.2 : Int) * (2 ^ q₂.2 : Int))
          = (p₁.1 * (2 ^ p₂.2 : Int)) * (q₁.1 * (2 ^ q₂.2 : Int)) := by grind
        _ = (p₂.1 * (2 ^ p₁.2 : Int)) * (q₂.1 * (2 ^ q₁.2 : Int)) := by rw [hp, hq]
        _ = p₂.1 * q₂.1 * ((2 ^ p₁.2 : Int) * (2 ^ q₁.2 : Int)) := by grind))

private def dyadicRing : CommRing where
  Carrier := Dyadic
  zero := Quotient.mk dyadicSetoid (0, 0)
  one := Quotient.mk dyadicSetoid (1, 0)
  add := dAdd
  neg := dNeg
  mul := dMul
  add_assoc := fun a b c => Quotient.inductionOn₃ a b c (fun p q r => Quotient.sound (by
    change dyadicRel _ _
    simp only [dyadicRel]
    rw [Nat.add_assoc, int_two_pow_add p.2 (q.2 + r.2), int_two_pow_add q.2 r.2, int_two_pow_add p.2 q.2]
    grind))
  zero_add := fun a => Quotient.inductionOn a (fun p => Quotient.sound (by
    change dyadicRel _ _
    simp only [dyadicRel, Int.zero_mul, Int.zero_add, Nat.zero_add, Int.pow_zero, Int.mul_one]))
  add_neg := fun a => Quotient.inductionOn a (fun p => Quotient.sound (by
    change dyadicRel _ _
    simp only [dyadicRel, Int.neg_mul, Int.add_right_neg, Int.zero_mul]))
  add_comm := fun a b => Quotient.inductionOn₂ a b (fun p q => Quotient.sound (by
    change dyadicRel _ _
    simp only [dyadicRel, Nat.add_comm p.2 q.2, Int.add_comm]))
  mul_assoc := fun a b c => Quotient.inductionOn₃ a b c (fun p q r => Quotient.sound (by
    change dyadicRel _ _
    simp only [dyadicRel, Nat.add_assoc, Int.mul_assoc]))
  one_mul := fun a => Quotient.inductionOn a (fun p => Quotient.sound (by
    change dyadicRel _ _
    simp only [dyadicRel, Int.one_mul, Nat.zero_add]))
  mul_comm := fun a b => Quotient.inductionOn₂ a b (fun p q => Quotient.sound (by
    change dyadicRel _ _
    simp only [dyadicRel, Nat.add_comm p.2 q.2, Int.mul_comm p.1 q.1]))
  left_distrib := fun a b c => Quotient.inductionOn₃ a b c (fun p q r => Quotient.sound (by
    change dyadicRel _ _
    simp only [dyadicRel]
    rw [int_two_pow_add (p.2 + q.2) (p.2 + r.2), int_two_pow_add p.2 q.2, int_two_pow_add p.2 r.2,
        int_two_pow_add p.2 (q.2 + r.2), int_two_pow_add q.2 r.2]
    grind))

private lemma dyadic_intCast (m : Int) :
    intCast dyadicRing m = Quotient.mk dyadicSetoid (m, 0) := by
  have hnat : ∀ k : Nat, natCast dyadicRing k = Quotient.mk dyadicSetoid (k, 0) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [natCast, ih]
      apply Quotient.sound
      change dyadicRel _ _
      simp only [dyadicRel, Int.pow_zero, Int.mul_one, Nat.add_zero]
      omega
  cases m with
  | ofNat k => exact hnat k
  | negSucc k =>
    simp only [intCast, hnat (k + 1)]
    apply Quotient.sound
    change dyadicRel _ _
    simp only [dyadicRel, Int.pow_zero, Int.mul_one]
    omega

private lemma part4 :
    (∀ (R : CommRing) (β : Cochain2 R 4),
      (∃ (β₀ : Chain2 4) (η : Cochain1 R 4),
        ∀ a b c : Fin 4, sphereS2.hasFace a b c = true →
          β a b c = R.add (intCast R (β₀ a b c)) (cobdry1 R sphereS2 η a b c)) ↔
      (∃ m : Int, pair2 R sphereS2 β fundCycleS2 = intCast R m)) ∧
    (∀ (R : CommRing) (half : R.Carrier),
      R.add half half = R.one →
      (∀ m : Int, R.add (intCast R m) (intCast R m) ≠ R.one) →
      ∃ β : Cochain2 R 4,
        IsCocycle2 R sphereS2 β ∧
        pair2 R sphereS2 β fundCycleS2 = half ∧
        ¬ (∃ (β₀ : Chain2 4) (η : Cochain1 R 4),
            ∀ a b c : Fin 4, sphereS2.hasFace a b c = true →
              β a b c = R.add (intCast R (β₀ a b c)) (cobdry1 R sphereS2 η a b c)) ∧
        ∀ (Φ : Chain2 4 → Chain2 4),
          (∀ z : Chain2 4, IsCycle2 sphereS2 z → IsCycle2 sphereS2 (Φ z)) →
          ∀ (ω : Cochain2 R 4),
            pair2 R sphereS2 ω fundCycleS2 = R.one →
            pair2 R sphereS2 ω (Φ fundCycleS2) ≠ pair2 R sphereS2 β fundCycleS2) ∧
    (∃ (R : CommRing) (half : R.Carrier),
      R.add half half = R.one ∧
      ∀ m : Int, R.add (intCast R m) (intCast R m) ≠ R.one) := by
  have hcrit : ∀ (R : CommRing) (β : Cochain2 R 4),
      (∃ (β₀ : Chain2 4) (η : Cochain1 R 4),
        ∀ a b c : Fin 4, sphereS2.hasFace a b c = true →
          β a b c = R.add (intCast R (β₀ a b c)) (cobdry1 R sphereS2 η a b c)) ↔
      (∃ m : Int, pair2 R sphereS2 β fundCycleS2 = intCast R m) := by
    intro R β
    constructor
    · rintro ⟨β₀, η, hβ⟩
      exact part3.2.2.2 R 4 sphereS2 β β₀ η hβ fundCycleS2 part3.1
    · rintro ⟨m, hm⟩
      rw [pair2_fundCycleS2_eq] at hm
      let β₀ : Chain2 4 := fun a b c => if a.val = 1 ∧ b.val = 2 ∧ c.val = 3 then m else 0
      let η : Cochain1 R 4 := fun a b =>
        if a.val = 0 ∧ b.val = 1 then β 0 1 2
        else if a.val = 1 ∧ b.val = 3 then rsub R (β 0 1 3) (β 0 1 2)
        else if a.val = 2 ∧ b.val = 3 then β 0 2 3
        else R.zero
      refine ⟨β₀, η, ?_⟩
      intro ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ hface
      simp only [sphereS2] at hface
      have hlt := of_decide_eq_true hface
      have h3 : (3 : Fin 4).val = 3 := rfl
      have hcases : (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 0 ∧ b = 1 ∧ c = 3) ∨
                    (a = 0 ∧ b = 2 ∧ c = 3) ∨ (a = 1 ∧ b = 2 ∧ c = 3) := by omega
      rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · change β 0 1 2 = R.add (intCast R (β₀ 0 1 2)) (cobdry1 R sphereS2 η 0 1 2)
        simp [β₀, cobdry1, sphereS2, η, intCast_zero, R.zero_add, r_sub_zero]
      · change β 0 1 3 = R.add (intCast R (β₀ 0 1 3)) (cobdry1 R sphereS2 η 0 1 3)
        simp [β₀, cobdry1, sphereS2, η, h3, intCast_zero, R.zero_add, r_sub_zero, r_sub_add_cancel]
      · change β 0 2 3 = R.add (intCast R (β₀ 0 2 3)) (cobdry1 R sphereS2 η 0 2 3)
        simp [β₀, cobdry1, sphereS2, η, h3, intCast_zero, R.zero_add, r_sub_zero, r_add_zero]
      · change β 1 2 3 = R.add (intCast R (β₀ 1 2 3)) (cobdry1 R sphereS2 η 1 2 3)
        simp [β₀, cobdry1, sphereS2, η, h3, r_add_zero]
        rw [← hm]
        simp only [rsub, r_neg_add_distrib, r_neg_neg]
        rw [r_add_four R (R.add (β 1 2 3) (R.neg (β 0 2 3))) (R.add (β 0 1 3) (R.neg (β 0 1 2)))
                         (β 0 2 3) (R.add (R.neg (β 0 1 3)) (β 0 1 2))]
        rw [R.add_assoc (β 1 2 3), r_neg_add, r_add_zero]
        rw [r_add_four R (β 0 1 3) (R.neg (β 0 1 2)) (R.neg (β 0 1 3)) (β 0 1 2),
            R.add_neg, r_neg_add, R.zero_add, r_add_zero]
  refine ⟨hcrit, ?_, ?_⟩
  · intro R half hhalf hno
    let β : Cochain2 R 4 := fun a b c => if a.val = 1 ∧ b.val = 2 ∧ c.val = 3 then half else R.zero
    have hper : pair2 R sphereS2 β fundCycleS2 = half := by
      have h3 : (3 : Fin 4).val = 3 := rfl
      rw [pair2_fundCycleS2_eq]
      simp [β, h3, r_sub_zero, r_add_zero]
    refine ⟨β, fun _ _ _ _ => rfl, hper, ?_, ?_⟩
    · intro hcoh
      obtain ⟨m, hm⟩ := (hcrit R β).mp hcoh
      rw [hper] at hm
      exact hno m (by rw [← hm, hhalf])
    · intro Φ hΦ ω hω heq
      obtain ⟨d, hd⟩ := part3.2.2.1 R 4 sphereS2 Φ hΦ ω hω fundCycleS2 part3.1
      rw [hd, hper] at heq
      exact hno d (by rw [heq, hhalf])
  · refine ⟨dyadicRing, Quotient.mk dyadicSetoid (1, 1), ?_, ?_⟩
    · apply Quotient.sound
      change dyadicRel _ _
      simp only [dyadicRel]
      decide
    · intro m hm
      rw [dyadic_intCast] at hm
      have hrel : dyadicRel (m * (2 ^ 0 : Int) + m * (2 ^ 0 : Int), 0 + 0) (1, 0) := Quotient.exact hm
      simp only [dyadicRel, Int.pow_zero, Int.mul_one] at hrel
      omega

end OMA_mo_484065

theorem OMA.solution : type_of% @OMA.S_mo_484065.main :=
  ⟨OMA_mo_484065.part1, OMA_mo_484065.part2, OMA_mo_484065.part3, OMA_mo_484065.part4⟩
