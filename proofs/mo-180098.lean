import OMAStatements.S_mo_180098

namespace OMA.S_mo_180098

-- ============================================================================
-- Section 1: Ring helpers and Part 1 (Quantum integers & Weyl formula)
-- ============================================================================

section RingHelpers

variable {R : Type} {z o : R} {add mul : R → R → R} {neg : R → R}

private lemma r_add_zero (hR : IsCommRing R z o add mul neg) (a : R) : add a z = a := by
  rw [hR.2.1, hR.2.2.1]

private lemma r_add_neg (hR : IsCommRing R z o add mul neg) (a : R) : add a (neg a) = z := by
  rw [hR.2.1, hR.2.2.2.1]

private lemma r_mul_one (hR : IsCommRing R z o add mul neg) (a : R) : mul a o = a := by
  rw [hR.2.2.2.2.2.1, hR.2.2.2.2.2.2.1]

private lemma r_add_mul (hR : IsCommRing R z o add mul neg) (a b c : R) :
    mul (add a b) c = add (mul a c) (mul b c) := by
  rw [hR.2.2.2.2.2.1, hR.2.2.2.2.2.2.2, hR.2.2.2.2.2.1 c a, hR.2.2.2.2.2.1 c b]

private lemma r_add_left_cancel (hR : IsCommRing R z o add mul neg) {a b c : R}
    (h : add a b = add a c) : b = c := by
  have h1 := congrArg (add (neg a)) h
  rw [← hR.1, ← hR.1, hR.2.2.2.1, hR.2.2.1, hR.2.2.1] at h1
  exact h1

private lemma r_mul_zero (hR : IsCommRing R z o add mul neg) (a : R) : mul a z = z := by
  apply r_add_left_cancel hR (a := mul a z)
  rw [← hR.2.2.2.2.2.2.2, hR.2.2.1, r_add_zero hR]

private lemma r_zero_mul (hR : IsCommRing R z o add mul neg) (a : R) : mul z a = z := by
  rw [hR.2.2.2.2.2.1, r_mul_zero hR]

private lemma r_neg_unique (hR : IsCommRing R z o add mul neg) {a b : R}
    (h : add a b = z) : b = neg a := by
  apply r_add_left_cancel hR (a := a)
  rw [h, r_add_neg hR]

private lemma r_neg_zero (hR : IsCommRing R z o add mul neg) : neg z = z :=
  (r_neg_unique hR (hR.2.2.1 z)).symm

private lemma r_neg_neg (hR : IsCommRing R z o add mul neg) (a : R) : neg (neg a) = a :=
  (r_neg_unique hR (hR.2.2.2.1 a)).symm

private lemma r_neg_add (hR : IsCommRing R z o add mul neg) (a b : R) :
    neg (add a b) = add (neg a) (neg b) := by
  symm
  apply r_neg_unique hR
  rw [hR.1, ← hR.1 b, hR.2.1 b (neg a), hR.1 (neg a), r_add_neg hR, r_add_zero hR, r_add_neg hR]

private lemma r_mul_neg (hR : IsCommRing R z o add mul neg) (a b : R) :
    mul a (neg b) = neg (mul a b) := by
  apply r_neg_unique hR
  rw [← hR.2.2.2.2.2.2.2, r_add_neg hR, r_mul_zero hR]

private lemma r_neg_mul (hR : IsCommRing R z o add mul neg) (a b : R) :
    mul (neg a) b = neg (mul a b) := by
  rw [hR.2.2.2.2.2.1, r_mul_neg hR, hR.2.2.2.2.2.1]

private lemma r_neg_one_mul (hR : IsCommRing R z o add mul neg) (a : R) :
    mul (neg o) a = neg a := by
  rw [r_neg_mul hR, hR.2.2.2.2.2.2.1]

private lemma r_neg_mul_neg (hR : IsCommRing R z o add mul neg) (a b : R) :
    mul (neg a) (neg b) = mul a b := by
  rw [r_neg_mul hR, r_mul_neg hR, r_neg_neg hR]

private lemma rSign_add (hR : IsCommRing R z o add mul neg) (a b : Nat) :
    mul (rSign o neg a) (rSign o neg b) = rSign o neg (a + b) := by
  unfold rSign
  by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0
  · have hab : (a + b) % 2 = 0 := by omega
    rw [if_pos ha, if_pos hb, if_pos hab, hR.2.2.2.2.2.2.1]
  · have hab : (a + b) % 2 ≠ 0 := by omega
    rw [if_pos ha, if_neg hb, if_neg hab, hR.2.2.2.2.2.2.1]
  · have hab : (a + b) % 2 ≠ 0 := by omega
    rw [if_neg ha, if_pos hb, if_neg hab, r_mul_one hR]
  · have hab : (a + b) % 2 = 0 := by omega
    rw [if_neg ha, if_neg hb, if_pos hab, r_neg_mul_neg hR, hR.2.2.2.2.2.2.1]

private lemma rSign_succ (hR : IsCommRing R z o add mul neg) (k : Nat) :
    rSign o neg (k + 1) = neg (rSign o neg k) := by
  unfold rSign
  by_cases hk : k % 2 = 0
  · have hk1 : (k + 1) % 2 ≠ 0 := by omega
    rw [if_pos hk, if_neg hk1]
  · have hk1 : (k + 1) % 2 = 0 := by omega
    rw [if_neg hk, if_pos hk1, r_neg_neg hR]

private lemma rSign_add_two (k : Nat) :
    rSign o neg (k + 2) = rSign o neg k := by
  unfold rSign
  have : (k + 2) % 2 = k % 2 := by omega
  rw [this]

private lemma rPow_neg (hR : IsCommRing R z o add mul neg) (a : R) (n : Nat) :
    rPow o mul (neg a) n = mul (rSign o neg n) (rPow o mul a n) := by
  induction n with
  | zero =>
    dsimp [rPow, rSign]
    rw [hR.2.2.2.2.2.2.1]
  | succ k ih =>
    dsimp [rPow]
    rw [ih, rSign_succ hR, r_neg_mul hR, r_neg_mul hR,
      ← hR.2.2.2.2.1 a (rSign o neg k), hR.2.2.2.2.2.1 a (rSign o neg k),
      hR.2.2.2.2.1 (rSign o neg k) a]

private lemma rPow_mul_inv (hR : IsCommRing R z o add mul neg) {q qInv : R} (hq : mul q qInv = o) :
    ∀ m : Nat, mul q (rPow o mul qInv (m + 1)) = rPow o mul qInv m
  | m => by
    dsimp [rPow]
    rw [← hR.2.2.2.2.1 q qInv, hq, hR.2.2.2.2.2.2.1]

private lemma rPow_inv_mul (hR : IsCommRing R z o add mul neg) {q qInv : R} (hq : mul q qInv = o) :
    ∀ m : Nat, mul qInv (rPow o mul q (m + 1)) = rPow o mul q m
  | m => by
    dsimp [rPow]
    rw [← hR.2.2.2.2.1 qInv q, hR.2.2.2.2.2.1 qInv q, hq, hR.2.2.2.2.2.2.1]

private lemma nat_strong_ind {P : Nat → Prop} (h : ∀ n, (∀ m, m < n → P m) → P n) (n : Nat) : P n := by
  have haux : ∀ k m, m ≤ k → P m := by
    intro k
    induction k with
    | zero => intro m hm; exact h m (by omega)
    | succ k ih => intro m hm; exact h m (fun j hj => ih j (by omega))
  exact haux n n (Nat.le_refl n)

private lemma part1a_proof (hR : IsCommRing R z o add mul neg) {q qInv : R} (hq : mul q qInv = o) :
    (∀ m, qInt z o add mul qInv q m = qInt z o add mul q qInv m) ∧
    (∀ m, qInt z o add mul (neg q) (neg qInv) (m + 1) =
          mul (rSign o neg m) (qInt z o add mul q qInv (m + 1))) ∧
    (∀ m, mul (add q (neg qInv)) (qInt z o add mul q qInv m) =
          add (rPow o mul q m) (neg (rPow o mul qInv m))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m
    refine nat_strong_ind (P := fun m => qInt z o add mul qInv q m = qInt z o add mul q qInv m) (fun m ih => ?_) m
    match m with
    | 0 => rfl
    | 1 => rfl
    | k + 2 =>
      dsimp [qInt]
      rw [ih k (by omega), hR.2.1 (rPow o mul qInv (k + 1)) (rPow o mul q (k + 1))]
  · intro m
    refine nat_strong_ind (P := fun m => qInt z o add mul (neg q) (neg qInv) (m + 1) = mul (rSign o neg m) (qInt z o add mul q qInv (m + 1))) (fun m ih => ?_) m
    match m with
    | 0 =>
      dsimp [qInt, rSign]
      rw [hR.2.2.2.2.2.2.1]
    | 1 =>
      dsimp [qInt, rPow, rSign]
      rw [r_mul_one hR, r_mul_one hR, r_mul_one hR, r_mul_one hR, r_add_zero hR, r_add_zero hR,
        r_neg_one_mul hR, r_neg_add hR]
    | k + 2 =>
      dsimp [qInt]
      rw [rPow_neg hR q (k + 2), rPow_neg hR qInv (k + 2), ih k (by omega),
        rSign_add_two k, ← hR.2.2.2.2.2.2.2, ← hR.2.2.2.2.2.2.2]
  · intro m
    refine nat_strong_ind (P := fun m => mul (add q (neg qInv)) (qInt z o add mul q qInv m) = add (rPow o mul q m) (neg (rPow o mul qInv m))) (fun m ih => ?_) m
    match m with
    | 0 =>
      dsimp [qInt, rPow]
      rw [r_mul_zero hR, r_add_neg hR]
    | 1 =>
      dsimp [qInt, rPow]
      rw [r_mul_one hR, r_mul_one hR, r_mul_one hR]
    | k + 2 =>
      dsimp [qInt]
      rw [hR.2.2.2.2.2.2.2, ih k (by omega)]
      have hstep : mul (add q (neg qInv)) (add (rPow o mul q (k + 1)) (rPow o mul qInv (k + 1))) =
          add (add (rPow o mul q (k + 2)) (neg (rPow o mul q k)))
              (add (rPow o mul qInv k) (neg (rPow o mul qInv (k + 2)))) := by
        rw [r_add_mul hR, hR.2.2.2.2.2.2.2, hR.2.2.2.2.2.2.2,
          r_neg_mul hR, r_neg_mul hR,
          rPow_mul_inv hR hq k, rPow_inv_mul hR hq k]
        -- q^(k+2) + qInv^k + (-(q^k) + -(qInv^(k+2)))
        -- = (q^(k+2) + -(q^k)) + (qInv^k + -(qInv^(k+2)))
        dsimp [rPow]
        rw [hR.1, ← hR.1 (rPow o mul qInv k), hR.2.1 (rPow o mul qInv k) (neg (rPow o mul q k)),
          hR.1 (neg (rPow o mul q k)), ← hR.1]
      rw [hstep]
      -- ((q^(k+2) + -q^k) + (qInv^k + -qInv^(k+2))) + (q^k + -qInv^k) = q^(k+2) + -qInv^(k+2)
      have hcancel : ∀ a b c d : R,
          add (add (add a (neg b)) (add c (neg d))) (add b (neg c)) = add a (neg d) := by
        intro a b c d
        -- Reorder to (a + -d) + ((-b + b) + (c + -c))
        calc add (add (add a (neg b)) (add c (neg d))) (add b (neg c))
            = add (add a (neg b)) (add (add c (neg d)) (add b (neg c))) := hR.1 _ _ _
          _ = add (add a (neg b)) (add (add (neg d) c) (add (neg c) b)) := by
              rw [hR.2.1 c (neg d), hR.2.1 b (neg c)]
          _ = add (add a (neg b)) (add (neg d) (add c (add (neg c) b))) := by
              rw [hR.1 (neg d) c]
          _ = add (add a (neg b)) (add (neg d) b) := by
              rw [← hR.1 c (neg c), r_add_neg hR, hR.2.2.1]
          _ = add a (add (neg b) (add b (neg d))) := by
              rw [hR.1 a (neg b), hR.2.1 (neg d) b]
          _ = add a (neg d) := by
              rw [← hR.1 (neg b) b, hR.2.2.2.1, hR.2.2.1]
      exact hcancel _ _ _ _

private lemma finProd_congr {k : Nat} (f g : Fin k → R) (h : ∀ i, f i = g i) :
    finProd o mul f = finProd o mul g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp [finProd]
    rw [h 0, ih _ _ (fun i => h _)]

private lemma finProd_mul (hR : IsCommRing R z o add mul neg) {k : Nat} (f g : Fin k → R) :
    finProd o mul (fun i => mul (f i) (g i)) = mul (finProd o mul f) (finProd o mul g) := by
  induction k with
  | zero =>
    dsimp [finProd]
    exact (hR.2.2.2.2.2.2.1 o).symm
  | succ k ih =>
    dsimp [finProd]
    rw [ih]
    rw [hR.2.2.2.2.1, ← hR.2.2.2.2.1 (g _), hR.2.2.2.2.2.1 (g _) (finProd o mul _),
      hR.2.2.2.2.1 (finProd o mul _), ← hR.2.2.2.2.1]

private lemma finProd_rSign (hR : IsCommRing R z o add mul neg) {k : Nat} (f : Fin k → Nat) :
    finProd o mul (fun i => rSign o neg (f i)) = rSign o neg (natSum f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp [finProd, natSum]
    rw [ih, rSign_add hR]

private lemma part1b_proof (hR : IsCommRing R z o add mul neg) {q qInv : R} (hq : mul q qInv = o)
    (Npos : Nat) (lamPair rhoPair : Fin Npos → Nat) (hrho : ∀ α, 0 < rhoPair α) :
    weylNum z o add mul qInv q lamPair rhoPair = weylNum z o add mul q qInv lamPair rhoPair ∧
    mul (weylNum z o add mul (neg q) (neg qInv) lamPair rhoPair)
        (weylDen z o add mul q qInv rhoPair) =
    mul (rSign o neg (natSum lamPair))
        (mul (weylNum z o add mul q qInv lamPair rhoPair)
             (weylDen z o add mul (neg q) (neg qInv) rhoPair)) := by
  obtain ⟨hsym, hpar, _⟩ := part1a_proof hR hq
  constructor
  · exact finProd_congr _ _ (fun α => hsym _)
  · have hnum : weylNum z o add mul (neg q) (neg qInv) lamPair rhoPair =
        mul (rSign o neg (natSum (fun α => lamPair α + (rhoPair α - 1))))
            (weylNum z o add mul q qInv lamPair rhoPair) := by
      unfold weylNum
      rw [← finProd_rSign hR, ← finProd_mul hR]
      apply finProd_congr
      intro α
      have h1 : lamPair α + rhoPair α = (lamPair α + (rhoPair α - 1)) + 1 := by
        have := hrho α; omega
      rw [h1, hpar]
    have hden : weylDen z o add mul (neg q) (neg qInv) rhoPair =
        mul (rSign o neg (natSum (fun α => rhoPair α - 1)))
            (weylDen z o add mul q qInv rhoPair) := by
      unfold weylDen
      rw [← finProd_rSign hR, ← finProd_mul hR]
      apply finProd_congr
      intro α
      have h1 : rhoPair α = (rhoPair α - 1) + 1 := by
        have := hrho α; omega
      have h2 := hpar (rhoPair α - 1)
      rw [← h1] at h2
      exact h2
    have hsum : natSum (fun α => lamPair α + (rhoPair α - 1)) =
        natSum lamPair + natSum (fun α => rhoPair α - 1) := by
      clear hnum hden hsym hpar hrho
      induction Npos with
      | zero => rfl
      | succ k ih =>
        dsimp [natSum]
        rw [ih]
        omega
    rw [hnum, hden, hsum, ← rSign_add hR]
    -- (s1 * s2 * N) * D = s1 * (N * (s2 * D))
    rw [hR.2.2.2.2.1, hR.2.2.2.2.1]
    exact congrArg (mul _) (by rw [← hR.2.2.2.2.1, hR.2.2.2.2.2.1 _ (weylNum z o add mul q qInv lamPair rhoPair), hR.2.2.2.2.1])

private lemma rPow_pos (hP : IsPosCone R z o add mul neg pos) {a : R} (ha : pos a) :
    ∀ n : Nat, pos (rPow o mul a n)
  | 0 => hP.1
  | n + 1 => hP.2.2.1 a _ ha (rPow_pos hP ha n)

private lemma qInt_pos_aux (hR : IsCommRing R z o add mul neg)
    (hP : IsPosCone R z o add mul neg pos) {q qInv : R} (hq : pos q) (hqInv : pos qInv) :
    ∀ n m : Nat, m ≤ n → 0 < m → pos (qInt z o add mul q qInv m) := by
  intro n
  induction n with
  | zero => intro m hmn hm; omega
  | succ n ih =>
    intro m hmn hm
    match m with
    | 0 => omega
    | 1 => exact hP.1
    | 2 =>
      dsimp [qInt, rPow]
      rw [r_add_zero hR, r_mul_one hR, r_mul_one hR]
      exact hP.2.1 q qInv hq hqInv
    | k + 3 =>
      dsimp [qInt]
      exact hP.2.1 _ _ (hP.2.1 _ _ (rPow_pos hP hq _) (rPow_pos hP hqInv _)) (ih (k + 1) (by omega) (by omega))

private lemma qInt_pos (hR : IsCommRing R z o add mul neg)
    (hP : IsPosCone R z o add mul neg pos) {q qInv : R} (hq : pos q) (hqInv : pos qInv) :
    ∀ m : Nat, 0 < m → pos (qInt z o add mul q qInv m) :=
  fun m hm => qInt_pos_aux hR hP hq hqInv m m (Nat.le_refl m) hm

private lemma finProd_pos (hP : IsPosCone R z o add mul neg pos) {k : Nat} (f : Fin k → R)
    (hf : ∀ i, pos (f i)) : pos (finProd o mul f) := by
  induction k with
  | zero => exact hP.1
  | succ k ih =>
    dsimp [finProd]
    exact hP.2.2.1 _ _ (hf ⟨0, Nat.zero_lt_succ k⟩) (ih _ (fun i => hf _))

private lemma part1c_proof (hR : IsCommRing R z o add mul neg)
    (hP : IsPosCone R z o add mul neg pos) {q qInv : R}
    (hq : mul q qInv = o) (hqPos : pos q) (hqInvPos : pos qInv)
    (Npos : Nat) (lamPair rhoPair : Fin Npos → Nat) (hrho : ∀ α, 0 < rhoPair α) :
    pos (weylNum z o add mul q qInv lamPair rhoPair) ∧
    pos (weylDen z o add mul q qInv rhoPair) ∧
    (natSum lamPair % 2 = 1 →
      pos (neg (mul (weylNum z o add mul (neg q) (neg qInv) lamPair rhoPair)
                    (weylDen z o add mul (neg q) (neg qInv) rhoPair)))) := by
  have hnum_pos : pos (weylNum z o add mul q qInv lamPair rhoPair) :=
    finProd_pos hP _ (fun α => qInt_pos hR hP hqPos hqInvPos _ (by have := hrho α; omega))
  have hden_pos : pos (weylDen z o add mul q qInv rhoPair) :=
    finProd_pos hP _ (fun α => qInt_pos hR hP hqPos hqInvPos _ (hrho α))
  refine ⟨hnum_pos, hden_pos, ?_⟩
  intro hodd
  obtain ⟨_, hpar, _⟩ := part1a_proof hR hq
  have hnum : weylNum z o add mul (neg q) (neg qInv) lamPair rhoPair =
      mul (rSign o neg (natSum (fun α => lamPair α + (rhoPair α - 1))))
          (weylNum z o add mul q qInv lamPair rhoPair) := by
    unfold weylNum
    rw [← finProd_rSign hR, ← finProd_mul hR]
    apply finProd_congr
    intro α
    have h1 : lamPair α + rhoPair α = (lamPair α + (rhoPair α - 1)) + 1 := by
      have := hrho α; omega
    rw [h1, hpar]
  have hden : weylDen z o add mul (neg q) (neg qInv) rhoPair =
      mul (rSign o neg (natSum (fun α => rhoPair α - 1)))
          (weylDen z o add mul q qInv rhoPair) := by
    unfold weylDen
    rw [← finProd_rSign hR, ← finProd_mul hR]
    apply finProd_congr
    intro α
    have h1 : rhoPair α = (rhoPair α - 1) + 1 := by
      have := hrho α; omega
    have h2 := hpar (rhoPair α - 1)
    rw [← h1] at h2
    exact h2
  have hsum : natSum (fun α => lamPair α + (rhoPair α - 1)) =
      natSum lamPair + natSum (fun α => rhoPair α - 1) := by
    clear hnum hden hnum_pos hden_pos hpar hrho hodd
    induction Npos with
    | zero => rfl
    | succ k ih =>
      dsimp [natSum]
      rw [ih]
      omega
  have hprod : mul (weylNum z o add mul (neg q) (neg qInv) lamPair rhoPair)
      (weylDen z o add mul (neg q) (neg qInv) rhoPair) =
      neg (mul (weylNum z o add mul q qInv lamPair rhoPair)
               (weylDen z o add mul q qInv rhoPair)) := by
    rw [hnum, hden]
    -- (s1 * N) * (s2 * D) = (s1 * s2) * (N * D)
    have hrearr : ∀ a b c d : R, mul (mul a b) (mul c d) = mul (mul a c) (mul b d) := by
      intro a b c d
      rw [hR.2.2.2.2.1, ← hR.2.2.2.2.1 b c, hR.2.2.2.2.2.1 b c, hR.2.2.2.2.1 c b, ← hR.2.2.2.2.1]
    rw [hrearr, rSign_add hR, hsum]
    have hpar_odd : (natSum lamPair + natSum (fun α => rhoPair α - 1) +
        natSum (fun α => rhoPair α - 1)) % 2 ≠ 0 := by omega
    unfold rSign
    rw [if_neg hpar_odd, r_neg_one_mul hR]
  rw [hprod, r_neg_neg hR]
  exact hP.2.2.1 _ _ hnum_pos hden_pos

end RingHelpers

-- ============================================================================
-- Section 2: Part 2a & Part 2b (Cartan data, Dynkin tau, Bicharacter twist)
-- ============================================================================

private lemma intSum_congr {k : Nat} (f g : Fin k → Int) (h : ∀ i, f i = g i) :
    intSum f = intSum g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp [intSum]
    rw [h 0, ih _ _ (fun i => h _)]

private lemma intSum_mul_left {k : Nat} (a : Int) (f : Fin k → Int) :
    intSum (fun i => a * f i) = a * intSum f := by
  induction k with
  | zero => simp [intSum]
  | succ k ih =>
    dsimp [intSum]
    rw [ih, Int.mul_add]

private lemma part2a_proof (R : Type) (z o : R) (add mul : R → R → R) (neg : R → R)
    (r : Nat) (A : Fin r → Fin r → Int) (d c : Fin r → Nat)
    (hR : IsCommRing R z o add mul neg) (hC : IsCartanDatum A d) (h2r : IsTwoRhoCoeffs A c) :
    (∀ (i j : Fin r) (k : Nat),
      ((d i : Int) * (k : Int) * (1 - A i j - (k : Int)) - (d i : Int) * A i j * (k : Int)) % 2 = 0) ∧
    (∀ i : Fin r, dynkinTau o neg A d i i = o) ∧
    (∀ i j : Fin r, i ≠ j →
      mul (dynkinTau o neg A d i j) (dynkinTau o neg A d j i) =
      rSignInt o neg ((d i : Int) * A i j)) ∧
    (∀ i : Fin r, sigmaSign o neg d i (simpleRootCoord A i) = o) ∧
    (∀ i j : Fin r, sigmaSign o neg d i (simpleRootCoord A j) =
      rSignInt o neg ((d i : Int) * A i j)) ∧
    (∀ k : Fin r, twoRhoPair d c (simpleRootCoord A k) % 2 = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j k
    have heq : (d i : Int) * (k : Int) * (1 - A i j - (k : Int)) - (d i : Int) * A i j * (k : Int) =
        (d i : Int) * ((k : Int) * (1 - (k : Int))) - 2 * ((d i : Int) * A i j * (k : Int)) := by
      have h1 : (d i : Int) * (k : Int) * (1 - A i j - (k : Int)) =
          (d i : Int) * ((k : Int) * (1 - (k : Int))) - (d i : Int) * A i j * (k : Int) := by
        rw [Int.mul_sub, Int.mul_sub, Int.mul_one, Int.mul_sub, Int.mul_one, Int.mul_sub]
        have hc : (d i : Int) * (k : Int) * A i j = (d i : Int) * A i j * (k : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (k : Int) (A i j), ← Int.mul_assoc]
        have ha : (d i : Int) * (k : Int) * (k : Int) = (d i : Int) * ((k : Int) * (k : Int)) :=
          Int.mul_assoc _ _ _
        rw [hc, ha]
        omega
      omega
    rw [heq]
    have heven : ((k : Int) * (1 - (k : Int))) % 2 = 0 := by
      have hmod : (k : Int) % 2 = 0 ∨ (k : Int) % 2 = 1 := by omega
      rcases hmod with h | h
      · rw [Int.mul_emod, h, Int.zero_mul, Int.zero_emod]
      · rw [Int.mul_emod, Int.sub_emod, h]; rfl
    have hmul : ((d i : Int) * ((k : Int) * (1 - (k : Int)))) % 2 = 0 := by
      rw [Int.mul_emod, heven, Int.mul_zero, Int.zero_emod]
    omega
  · intro i
    unfold dynkinTau
    rw [if_neg (Nat.lt_irrefl i.1)]
  · intro i j hij
    unfold dynkinTau
    have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
    by_cases hlt : i.1 < j.1
    · rw [if_pos hlt, if_neg (by omega), r_mul_one hR]
    · have hgt : j.1 < i.1 := by omega
      rw [if_neg hlt, if_pos hgt, hR.2.2.2.2.2.2.1, hC.2.2.2 j i]
  · intro i
    unfold sigmaSign weightRootPair simpleRootCoord rSignInt
    rw [hC.2.1 i]
    have : ((d i : Int) * 2) % 2 = 0 := by omega
    rw [if_pos this]
  · intro i j
    rfl
  · intro k
    unfold twoRhoPair simpleRootCoord
    have heq : intSum (fun j => (c j : Int) * (d j : Int) * A j k) =
        (d k : Int) * intSum (fun j => A k j * (c j : Int)) := by
      rw [← intSum_mul_left]
      apply intSum_congr
      intro j
      have hsym := hC.2.2.2 j k
      calc (c j : Int) * (d j : Int) * A j k
          = (c j : Int) * ((d j : Int) * A j k) := Int.mul_assoc _ _ _
        _ = (c j : Int) * ((d k : Int) * A k j) := by rw [hsym]
        _ = (d k : Int) * (A k j * (c j : Int)) := by
            rw [Int.mul_comm (c j : Int), Int.mul_assoc, Int.mul_comm (A k j)]
    rw [heq, h2r k]
    omega

private lemma bSign_xor {R : Type} {z o : R} {add mul : R → R → R} {neg : R → R}
    (hR : IsCommRing R z o add mul neg) (a b : Bool) :
    mul (bSign o neg a) (bSign o neg b) = bSign o neg (xor a b) := by
  cases a <;> cases b <;> dsimp [bSign]
  · exact hR.2.2.2.2.2.2.1 o
  · exact hR.2.2.2.2.2.2.1 (neg o)
  · exact r_mul_one hR (neg o)
  · rw [r_neg_mul_neg hR, hR.2.2.2.2.2.2.1]

private lemma rowSum_congr {k : Nat} (f g : Fin k → Bool) (h : ∀ i, f i = g i) :
    boolBilin.rowSum f = boolBilin.rowSum g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp [boolBilin.rowSum]
    rw [h 0, ih _ _ (fun i => h _)]

private lemma rowSum_xor {k : Nat} (f g : Fin k → Bool) :
    boolBilin.rowSum (fun i => xor (f i) (g i)) = xor (boolBilin.rowSum f) (boolBilin.rowSum g) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp [boolBilin.rowSum]
    rw [ih]
    cases f 0 <;> cases g 0 <;>
    cases boolBilin.rowSum (fun i : Fin k => f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) <;>
    cases boolBilin.rowSum (fun i : Fin k => g ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) <;> rfl

private lemma int_add_mod2_ne_zero (a b : Int) :
    ((a + b) % 2 != 0) = xor (a % 2 != 0) (b % 2 != 0) := by
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · have hab : (a + b) % 2 = 0 := by omega
    rw [ha, hb, hab]; rfl
  · have hab : (a + b) % 2 = 1 := by omega
    rw [ha, hb, hab]; rfl
  · have hab : (a + b) % 2 = 1 := by omega
    rw [ha, hb, hab]; rfl
  · have hab : (a + b) % 2 = 0 := by omega
    rw [ha, hb, hab]; rfl

private lemma int_neg_mod2_ne_zero (a : Int) :
    ((-a) % 2 != 0) = (a % 2 != 0) := by
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases ha with ha | ha
  · have hna : (-a) % 2 = 0 := by omega
    rw [ha, hna]
  · have hna : (-a) % 2 = 1 := by omega
    rw [ha, hna]

private lemma boolBilin_add_left {r : Nat} (M : Fin r → Fin r → Bool)
    (lam mu nu : Fin r → Int) :
    boolBilin M (fun i => lam i + mu i) nu = xor (boolBilin M lam nu) (boolBilin M mu nu) := by
  unfold boolBilin
  rw [← rowSum_xor]
  apply rowSum_congr
  intro a
  rw [← rowSum_xor]
  apply rowSum_congr
  intro b
  rw [int_add_mod2_ne_zero]
  cases M a b <;> cases (lam a % 2 != 0) <;> cases (mu a % 2 != 0) <;> cases (nu b % 2 != 0) <;> rfl

private lemma boolBilin_add_right {r : Nat} (M : Fin r → Fin r → Bool)
    (lam mu nu : Fin r → Int) :
    boolBilin M lam (fun i => mu i + nu i) = xor (boolBilin M lam mu) (boolBilin M lam nu) := by
  unfold boolBilin
  rw [← rowSum_xor]
  apply rowSum_congr
  intro a
  rw [← rowSum_xor]
  apply rowSum_congr
  intro b
  rw [int_add_mod2_ne_zero]
  cases M a b <;> cases (lam a % 2 != 0) <;> cases (mu b % 2 != 0) <;> cases (nu b % 2 != 0) <;> rfl

private lemma boolBilin_neg_left {r : Nat} (M : Fin r → Fin r → Bool)
    (lam mu : Fin r → Int) :
    boolBilin M (fun i => -lam i) mu = boolBilin M lam mu := by
  unfold boolBilin
  apply rowSum_congr; intro a
  apply rowSum_congr; intro b
  rw [int_neg_mod2_ne_zero]

private lemma boolBilin_neg_right {r : Nat} (M : Fin r → Fin r → Bool)
    (lam mu : Fin r → Int) :
    boolBilin M lam (fun i => -mu i) = boolBilin M lam mu := by
  unfold boolBilin
  apply rowSum_congr; intro a
  apply rowSum_congr; intro b
  rw [int_neg_mod2_ne_zero]

private lemma rSignInt_eq_bSign {R : Type} (o : R) (neg : R → R) (k : Int) :
    rSignInt o neg k = bSign o neg (k % 2 != 0) := by
  unfold rSignInt bSign
  by_cases h : k % 2 = 0
  · rw [if_pos h, h]; rfl
  · rw [if_neg h]
    have : (k % 2 != 0) = true := by
      simp [bne, h]
    rw [this]; rfl

private lemma part2b_proof (R : Type) (z o : R) (add mul : R → R → R) (neg : R → R)
    (r : Nat) (A : Fin r → Fin r → Int) (d : Fin r → Nat) (M : Fin r → Fin r → Bool)
    (hR : IsCommRing R z o add mul neg) :
    (∀ lam mu nu,
      mul (bSign o neg (boolBilin M lam mu))
          (bSign o neg (boolBilin M (fun i => lam i + mu i) nu)) =
      mul (bSign o neg (boolBilin M mu nu))
          (bSign o neg (boolBilin M lam (fun i => mu i + nu i)))) ∧
    (∀ lam, bSign o neg (boolBilin M lam (fun i => -lam i)) =
            bSign o neg (boolBilin M (fun i => -lam i) lam)) ∧
    (IsDrinfeldTwistMatrix A d M →
      ∀ (lam mu : Fin r → Int) (i : Fin r),
        mul (bSign o neg (boolBilin M (fun k => lam k + simpleRootCoord A i k) mu))
            (bSign o neg (boolBilin M lam mu)) =
        mul (bSign o neg (boolBilin M (fun k => lam k + mu k) (simpleRootCoord A i)))
            (mul (bSign o neg (boolBilin M lam (simpleRootCoord A i)))
                 (sigmaSign o neg d i mu))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro lam mu nu
    rw [bSign_xor hR, bSign_xor hR, boolBilin_add_left, boolBilin_add_right]
    congr 1
    cases boolBilin M lam mu <;> cases boolBilin M lam nu <;> cases boolBilin M mu nu <;> rfl
  · intro lam
    rw [boolBilin_neg_right, boolBilin_neg_left]
  · intro hM lam mu i
    unfold sigmaSign
    rw [rSignInt_eq_bSign, bSign_xor hR, bSign_xor hR, bSign_xor hR,
      boolBilin_add_left, boolBilin_add_left]
    congr 1
    have hcomp := hM.1 mu i
    rw [← hcomp]
    cases boolBilin M lam mu <;> cases boolBilin M (simpleRootCoord A i) mu <;>
    cases boolBilin M lam (simpleRootCoord A i) <;> cases boolBilin M mu (simpleRootCoord A i) <;> rfl

-- ============================================================================
-- Section 3: Part 3a (Infinite families A_n, B_n, C_n, D_n)
-- ============================================================================

private lemma intSum_add {n : Nat} (f g : Fin n → Int) :
    intSum (fun i => f i + g i) = intSum f + intSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp [intSum]
    rw [ih]
    omega

private lemma intSum_single {n : Nat} (a : Fin n) (c : Int) :
    intSum (fun i : Fin n => if i.1 = a.1 then c else 0) = c := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    dsimp [intSum]
    match a with
    | ⟨0, _⟩ =>
      simp only [↓reduceIte]
      have hz : intSum (fun i : Fin n => if i.1 + 1 = 0 then c else 0) = 0 := by
        have h0 : ∀ m : Nat, intSum (fun _ : Fin m => (0 : Int)) = 0 := by
          intro m
          induction m with
          | zero => rfl
          | succ m ihm => dsimp [intSum]; rw [ihm]; rfl
        rw [intSum_congr _ (fun _ => 0) (fun i => by simp only [Nat.add_one_ne_zero, ↓reduceIte])]
        exact h0 n
      rw [hz, Int.add_zero]
    | ⟨k + 1, hk⟩ =>
      simp only [Nat.zero_ne_add_one, ↓reduceIte, Int.zero_add]
      have hcongr : intSum (fun i : Fin n => if i.1 + 1 = k + 1 then c else 0) =
          intSum (fun i : Fin n => if i.1 = k then c else 0) := by
        apply intSum_congr; intro i
        by_cases h : i.1 = k
        · rw [if_pos (by omega), if_pos h]
        · rw [if_neg (by omega), if_neg h]
      rw [hcongr]
      exact ih ⟨k, Nat.lt_of_succ_lt_succ hk⟩

private lemma intSum_zero {n : Nat} : intSum (fun _ : Fin n => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => dsimp [intSum]; rw [ih, Int.zero_add]

private lemma intSum_pair {n : Nat} (a b : Fin n) (hab : a.1 ≠ b.1) (ca cb : Int) :
    intSum (fun i : Fin n => if i.1 = a.1 then ca else if i.1 = b.1 then cb else 0) = ca + cb := by
  have h : ∀ i : Fin n,
      (if i.1 = a.1 then ca else if i.1 = b.1 then cb else 0) =
      (if i.1 = a.1 then ca else 0) + (if i.1 = b.1 then cb else 0) := by
    intro i
    by_cases ha : i.1 = a.1
    · rw [if_pos ha, if_pos ha, if_neg (by omega), Int.add_zero]
    · rw [if_neg ha, if_neg ha, Int.zero_add]
  rw [intSum_congr _ _ h, intSum_add, intSum_single, intSum_single]

private lemma intSum_triple {n : Nat} (a b c : Fin n)
    (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1) (hbc : b.1 ≠ c.1) (ca cb cc : Int) :
    intSum (fun i : Fin n =>
      if i.1 = a.1 then ca else if i.1 = b.1 then cb else if i.1 = c.1 then cc else 0) =
    ca + cb + cc := by
  have h : ∀ i : Fin n,
      (if i.1 = a.1 then ca else if i.1 = b.1 then cb else if i.1 = c.1 then cc else 0) =
      ((if i.1 = a.1 then ca else 0) + (if i.1 = b.1 then cb else 0)) +
      (if i.1 = c.1 then cc else 0) := by
    intro i
    by_cases ha : i.1 = a.1
    · rw [if_pos ha, if_pos ha, if_neg (by omega), if_neg (by omega), Int.add_zero, Int.add_zero]
    · by_cases hb : i.1 = b.1
      · rw [if_neg ha, if_pos hb, if_neg ha, if_pos hb, if_neg (by omega), Int.zero_add, Int.add_zero]
      · rw [if_neg ha, if_neg hb, if_neg ha, if_neg hb, Int.zero_add, Int.zero_add]
  rw [intSum_congr _ _ h, intSum_add, intSum_add, intSum_single, intSum_single, intSum_single]

private lemma intSum_quad {n : Nat} (a b c d : Fin n)
    (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1) (had : a.1 ≠ d.1)
    (hbc : b.1 ≠ c.1) (hbd : b.1 ≠ d.1) (hcd : c.1 ≠ d.1) (ca cb cc cd : Int) :
    intSum (fun i : Fin n =>
      if i.1 = a.1 then ca else if i.1 = b.1 then cb else
      if i.1 = c.1 then cc else if i.1 = d.1 then cd else 0) =
    ca + cb + cc + cd := by
  have h : ∀ i : Fin n,
      (if i.1 = a.1 then ca else if i.1 = b.1 then cb else
       if i.1 = c.1 then cc else if i.1 = d.1 then cd else 0) =
      (((if i.1 = a.1 then ca else 0) + (if i.1 = b.1 then cb else 0)) +
       (if i.1 = c.1 then cc else 0)) + (if i.1 = d.1 then cd else 0) := by
    intro i
    by_cases ha : i.1 = a.1
    · rw [if_pos ha, if_pos ha, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      omega
    · by_cases hb : i.1 = b.1
      · rw [if_neg ha, if_pos hb, if_neg ha, if_pos hb, if_neg (by omega), if_neg (by omega)]
        omega
      · by_cases hc : i.1 = c.1
        · rw [if_neg ha, if_neg hb, if_pos hc, if_neg ha, if_neg hb, if_pos hc, if_neg (by omega)]
          omega
        · rw [if_neg ha, if_neg hb, if_neg hc, if_neg ha, if_neg hb, if_neg hc]
          omega
  rw [intSum_congr _ _ h, intSum_add, intSum_add, intSum_add,
    intSum_single, intSum_single, intSum_single, intSum_single]

private lemma part3a_A (n : Nat) (hn : 1 ≤ n) :
    IsCartanDatum (cartanA n) (symmA n) ∧
    IsTwoRhoCoeffs (cartanA n) (twoRhoA n) ∧
    (IsPivotalNegQInvariant (symmA n) (twoRhoA n) ↔ n % 2 = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun _ => by simp [symmA], fun i => by simp [cartanA], ?_, ?_⟩
    · intro i j hij
      unfold cartanA
      have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
      rw [if_neg hne]
      repeat split <;> omega
    · intro i j
      unfold cartanA symmA
      by_cases h : i.1 = j.1
      · rw [if_pos h, if_pos h.symm]
      · rw [if_neg h, if_neg (Ne.symm h)]
        by_cases h1 : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
        · rw [if_pos h1, if_pos (Or.symm h1)]
        · rw [if_neg h1, if_neg (fun h2 => h1 (Or.symm h2))]
  · intro i
    by_cases hn1 : n = 1
    · subst hn1
      match i with
      | ⟨0, _⟩ => rfl
    · by_cases hi0 : i.1 = 0
      · have hcongr : intSum (fun j => cartanA n i j * (twoRhoA n j : Int)) =
            intSum (fun j : Fin n =>
              if j.1 = (⟨0, by omega⟩ : Fin n).1 then 2 * (twoRhoA n ⟨0, by omega⟩ : Int)
              else if j.1 = (⟨1, by omega⟩ : Fin n).1 then -(twoRhoA n ⟨1, by omega⟩ : Int)
              else 0) := by
          apply intSum_congr; intro j
          unfold cartanA
          by_cases hj0 : j.1 = 0
          · rw [if_pos (by omega), if_pos hj0]
            have : j = ⟨0, by omega⟩ := Fin.ext hj0
            rw [this]
          · by_cases hj1 : j.1 = 1
            · rw [if_neg (by omega), if_pos (by omega), if_neg hj0, if_pos hj1]
              have : j = ⟨1, by omega⟩ := Fin.ext hj1
              rw [this]; omega
            · rw [if_neg (by omega), if_neg (by omega), if_neg hj0, if_neg hj1]; omega
        rw [hcongr, intSum_pair _ _ (by dsimp only; omega)]
        unfold twoRhoA; dsimp only
        have h1 : (0 + 1) * (n - 0) = n := by omega
        have h2 : (1 + 1) * (n - 1) = 2 * n - 2 := by omega
        rw [h1, h2]; omega
      · by_cases hin : i.1 + 1 = n
        · have hcongr : intSum (fun j => cartanA n i j * (twoRhoA n j : Int)) =
              intSum (fun j : Fin n =>
                if j.1 = i.1 then 2 * (twoRhoA n i : Int)
                else if j.1 = (⟨i.1 - 1, by omega⟩ : Fin n).1 then -(twoRhoA n ⟨i.1 - 1, by omega⟩ : Int)
                else 0) := by
            apply intSum_congr; intro j
            unfold cartanA
            by_cases hji : j.1 = i.1
            · rw [if_pos hji.symm, if_pos hji]
              have : j = i := Fin.ext hji; rw [this]
            · by_cases hjm : j.1 = i.1 - 1
              · rw [if_neg (by omega), if_pos (by omega), if_neg hji, if_pos hjm]
                have : j = ⟨i.1 - 1, by omega⟩ := Fin.ext hjm; rw [this]; omega
              · rw [if_neg (by omega), if_neg (by omega), if_neg hji, if_neg hjm]; omega
          rw [hcongr, intSum_pair _ _ (by dsimp only; omega)]
          unfold twoRhoA; dsimp only
          have h1 : i.1 + 1 = n := hin
          have h2 : n - i.1 = 1 := by omega
          have h3 : i.1 - 1 + 1 = i.1 := by omega
          have h4 : n - (i.1 - 1) = 2 := by omega
          rw [h1, h2, h3, h4]
          omega
        · have hcongr : intSum (fun j => cartanA n i j * (twoRhoA n j : Int)) =
              intSum (fun j : Fin n =>
                if j.1 = i.1 then 2 * (twoRhoA n i : Int)
                else if j.1 = (⟨i.1 - 1, by omega⟩ : Fin n).1 then -(twoRhoA n ⟨i.1 - 1, by omega⟩ : Int)
                else if j.1 = (⟨i.1 + 1, by omega⟩ : Fin n).1 then -(twoRhoA n ⟨i.1 + 1, by omega⟩ : Int)
                else 0) := by
            apply intSum_congr; intro j
            unfold cartanA
            by_cases hji : j.1 = i.1
            · rw [if_pos hji.symm, if_pos hji]
              have : j = i := Fin.ext hji; rw [this]
            · by_cases hjm : j.1 = i.1 - 1
              · rw [if_neg (by omega), if_pos (by omega), if_neg hji, if_pos hjm]
                have : j = ⟨i.1 - 1, by omega⟩ := Fin.ext hjm; rw [this]; omega
              · by_cases hjp : j.1 = i.1 + 1
                · rw [if_neg (by omega), if_pos (by omega), if_neg hji, if_neg hjm, if_pos hjp]
                  have : j = ⟨i.1 + 1, by omega⟩ := Fin.ext hjp; rw [this]; omega
                · rw [if_neg (by omega), if_neg (by omega), if_neg hji, if_neg hjm, if_neg hjp]; omega
          rw [hcongr, intSum_triple _ _ _ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)]
          unfold twoRhoA; dsimp only
          have hsub1 : i.1 - 1 + 1 = i.1 := by omega
          have hsub2 : n - (i.1 - 1) = (n - i.1) + 1 := by omega
          have hsub3 : n - i.1 = (n - (i.1 + 1)) + 1 := by omega
          rw [hsub1, hsub2, hsub3]
          generalize n - (i.1 + 1) = m
          generalize i.1 = k
          have hnat : 2 * ((k + 1) * (m + 1)) = k * (m + 1 + 1) + (k + 1 + 1) * m + 2 := by
            simp only [Nat.add_mul, Nat.mul_add]
            omega
          omega
  · unfold IsPivotalNegQInvariant symmA twoRhoA
    constructor
    · intro h
      have h0 := h ⟨0, by omega⟩
      simp at h0
      exact h0
    · intro heven j
      simp only [Nat.mul_one]
      have hparity : (j.1 + 1) % 2 = 0 ∨ (n - j.1) % 2 = 0 := by omega
      rcases hparity with h1 | h2
      · rw [Nat.mul_mod, h1]; simp
      · rw [Nat.mul_mod, h2]; simp

private lemma part3a_B (n : Nat) (hn : 2 ≤ n) :
    IsCartanDatum (cartanB n) (symmB n) ∧
    IsTwoRhoCoeffs (cartanB n) (twoRhoB n) ∧
    (IsPivotalNegQInvariant (symmB n) (twoRhoB n) ↔ n % 2 = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun i => by unfold symmB; repeat split <;> omega,
      fun i => by simp [cartanB], ?_, ?_⟩
    · intro i j hij
      unfold cartanB
      have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
      rw [if_neg hne]
      repeat split <;> omega
    · intro i j
      unfold cartanB symmB
      by_cases h : i.1 = j.1
      · rw [if_pos h, if_pos h.symm, h]
      · rw [if_neg h, if_neg (Ne.symm h)]
        by_cases hi : i.1 + 1 = n <;> by_cases hj : j.1 + 1 = n
        · rw [if_pos hi, if_pos hj]; repeat split <;> omega
        · rw [if_pos hi, if_neg hj]; repeat split <;> omega
        · rw [if_neg hi, if_pos hj]; repeat split <;> omega
        · rw [if_neg hi, if_neg hj]; repeat split <;> omega
  · intro i
    by_cases hi0 : i.1 = 0
    · have hcongr : intSum (fun j => cartanB n i j * (twoRhoB n j : Int)) =
          intSum (fun j : Fin n =>
            if j.1 = (⟨0, by omega⟩ : Fin n).1 then 2 * (twoRhoB n ⟨0, by omega⟩ : Int)
            else if j.1 = (⟨1, by omega⟩ : Fin n).1 then -(twoRhoB n ⟨1, by omega⟩ : Int)
            else 0) := by
        apply intSum_congr; intro j
        unfold cartanB
        by_cases hj0 : j.1 = 0
        · rw [if_pos (by omega), if_pos hj0]
          have : j = ⟨0, by omega⟩ := Fin.ext hj0; rw [this]
        · by_cases hj1 : j.1 = 1
          · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg hj0, if_pos hj1]
            have : j = ⟨1, by omega⟩ := Fin.ext hj1; rw [this]; omega
          · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg hj0, if_neg hj1]; omega
      rw [hcongr, intSum_pair _ _ (by dsimp only; omega)]
      unfold twoRhoB; dsimp only
      have h1 : 2 * n - 1 - 0 = 2 * n - 1 := by omega
      have h2 : 2 * n - 1 - 1 = 2 * n - 2 := by omega
      rw [h1, h2]
      omega
    · by_cases hin : i.1 + 1 = n
      · have hcongr : intSum (fun j => cartanB n i j * (twoRhoB n j : Int)) =
            intSum (fun j : Fin n =>
              if j.1 = i.1 then 2 * (twoRhoB n i : Int)
              else if j.1 = (⟨i.1 - 1, by omega⟩ : Fin n).1 then -2 * (twoRhoB n ⟨i.1 - 1, by omega⟩ : Int)
              else 0) := by
          apply intSum_congr; intro j
          unfold cartanB
          by_cases hji : j.1 = i.1
          · rw [if_pos hji.symm, if_pos hji]
            have : j = i := Fin.ext hji; rw [this]
          · by_cases hjm : j.1 = i.1 - 1
            · rw [if_neg (by omega), if_pos (by omega), if_neg hji, if_pos hjm]
              have : j = ⟨i.1 - 1, by omega⟩ := Fin.ext hjm; rw [this]
            · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg hji, if_neg hjm]; omega
        rw [hcongr, intSum_pair _ _ (by dsimp only; omega)]
        unfold twoRhoB; dsimp only
        have h1 : i.1 + 1 = n := hin
        have h2 : 2 * n - 1 - i.1 = n := by omega
        have h3 : i.1 - 1 + 1 = n - 1 := by omega
        have h4 : 2 * n - 1 - (i.1 - 1) = n + 1 := by omega
        rw [h1, h2, h3, h4]
        generalize hnm : n - 1 = m
        have hn_eq : n = m + 1 := by omega
        rw [hn_eq]
        have : (2 : Int) * (((m + 1) * (m + 1) : Nat) : Int) +
            (-2 : Int) * (((m * (m + 1 + 1) : Nat) : Int)) = 2 := by
          have hsq : ((m + 1) * (m + 1) : Nat) = m * (m + 1 + 1) + 1 := by
            simp only [Nat.add_mul, Nat.mul_add]; omega
          rw [hsq]; omega
        exact this
      · have hcongr : intSum (fun j => cartanB n i j * (twoRhoB n j : Int)) =
            intSum (fun j : Fin n =>
              if j.1 = i.1 then 2 * (twoRhoB n i : Int)
              else if j.1 = (⟨i.1 - 1, by omega⟩ : Fin n).1 then -(twoRhoB n ⟨i.1 - 1, by omega⟩ : Int)
              else if j.1 = (⟨i.1 + 1, by omega⟩ : Fin n).1 then -(twoRhoB n ⟨i.1 + 1, by omega⟩ : Int)
              else 0) := by
          apply intSum_congr; intro j
          unfold cartanB
          by_cases hji : j.1 = i.1
          · rw [if_pos hji.symm, if_pos hji]
            have : j = i := Fin.ext hji; rw [this]
          · by_cases hjm : j.1 = i.1 - 1
            · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg hji, if_pos hjm]
              have : j = ⟨i.1 - 1, by omega⟩ := Fin.ext hjm; rw [this]; omega
            · by_cases hjp : j.1 = i.1 + 1
              · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg hji, if_neg hjm, if_pos hjp]
                have : j = ⟨i.1 + 1, by omega⟩ := Fin.ext hjp; rw [this]; omega
              · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg hji, if_neg hjm, if_neg hjp]; omega
        rw [hcongr, intSum_triple _ _ _ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)]
        unfold twoRhoB; dsimp only
        have hsub1 : i.1 - 1 + 1 = i.1 := by omega
        have hsub2 : 2 * n - 1 - (i.1 - 1) = (2 * n - 1 - (i.1 + 1)) + 2 := by omega
        have hsub3 : 2 * n - 1 - i.1 = (2 * n - 1 - (i.1 + 1)) + 1 := by omega
        rw [hsub1, hsub2, hsub3]
        generalize 2 * n - 1 - (i.1 + 1) = m
        generalize i.1 = k
        have : (2 : Int) * (((k + 1) * (m + 1) : Nat) : Int) +
            -(((k * (m + 2) : Nat) : Int)) +
            -((((k + 1 + 1) * m : Nat) : Int)) = 2 := by
          have h1 : 2 * ((k + 1) * (m + 1)) = k * (m + 2) + (k + 1 + 1) * m + 2 := by
            simp only [Nat.add_mul, Nat.mul_add]
            omega
          omega
        exact this
  · unfold IsPivotalNegQInvariant symmB twoRhoB
    constructor
    · intro h
      have hlast := h ⟨n - 1, by omega⟩
      have h1 : n - 1 + 1 = n := by omega
      have h2 : 2 * n - 1 - (n - 1) = n := by omega
      rw [if_pos h1, h1, h2, Nat.mul_one] at hlast
      have : n % 2 = 0 ∨ n % 2 = 1 := by omega
      rcases this with h0 | h1'
      · exact h0
      · rw [Nat.mul_mod, h1'] at hlast; simp at hlast
    · intro heven j
      by_cases hj : j.1 + 1 = n
      · rw [if_pos hj, hj, Nat.mul_one, Nat.mul_mod, heven]; simp
      · rw [if_neg hj]; omega

private lemma part3a_C (n : Nat) (hn : 2 ≤ n) :
    IsCartanDatum (cartanC n) (symmC n) ∧
    IsTwoRhoCoeffs (cartanC n) (twoRhoC n) ∧
    IsPivotalNegQInvariant (symmC n) (twoRhoC n) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun i => by unfold symmC; repeat split <;> omega,
      fun i => by simp [cartanC], ?_, ?_⟩
    · intro i j hij
      unfold cartanC
      have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
      rw [if_neg hne]
      repeat split <;> omega
    · intro i j
      unfold cartanC symmC
      by_cases h : i.1 = j.1
      · rw [if_pos h, if_pos h.symm, h]
      · rw [if_neg h, if_neg (Ne.symm h)]
        by_cases hi : i.1 + 1 = n <;> by_cases hj : j.1 + 1 = n
        · rw [if_pos hi, if_pos hj]; repeat split <;> omega
        · rw [if_pos hi, if_neg hj]; repeat split <;> omega
        · rw [if_neg hi, if_pos hj]; repeat split <;> omega
        · rw [if_neg hi, if_neg hj]; repeat split <;> omega
  · intro i
    have hdiv2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := by
      have hev : (n * (n + 1)) % 2 = 0 := by
        have : n % 2 = 0 ∨ n % 2 = 1 := by omega
        rcases this with h | h
        · rw [Nat.mul_mod, h]; simp
        · have h1 : (n + 1) % 2 = 0 := by omega
          rw [Nat.mul_mod, h, h1]
      omega
    by_cases hi0 : i.1 = 0
    · by_cases hn2 : n = 2
      · subst hn2
        match i, hi0 with
        | ⟨0, _⟩, _ => rfl
      · have hcongr : intSum (fun j => cartanC n i j * (twoRhoC n j : Int)) =
            intSum (fun j : Fin n =>
              if j.1 = (⟨0, by omega⟩ : Fin n).1 then 2 * (twoRhoC n ⟨0, by omega⟩ : Int)
              else if j.1 = (⟨1, by omega⟩ : Fin n).1 then -(twoRhoC n ⟨1, by omega⟩ : Int)
              else 0) := by
          apply intSum_congr; intro j
          unfold cartanC
          by_cases hj0 : j.1 = 0
          · rw [if_pos (by omega), if_pos hj0]
            have : j = ⟨0, by omega⟩ := Fin.ext hj0; rw [this]
          · by_cases hj1 : j.1 = 1
            · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg hj0, if_pos hj1]
              have : j = ⟨1, by omega⟩ := Fin.ext hj1; rw [this]; omega
            · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg hj0, if_neg hj1]; omega
        rw [hcongr, intSum_pair _ _ (by dsimp only; omega)]
        unfold twoRhoC; dsimp only
        rw [if_neg (by omega), if_neg (by omega)]
        omega
    · by_cases hin : i.1 + 1 = n
      · have hcongr : intSum (fun j => cartanC n i j * (twoRhoC n j : Int)) =
            intSum (fun j : Fin n =>
              if j.1 = i.1 then 2 * (twoRhoC n i : Int)
              else if j.1 = (⟨i.1 - 1, by omega⟩ : Fin n).1 then -(twoRhoC n ⟨i.1 - 1, by omega⟩ : Int)
              else 0) := by
          apply intSum_congr; intro j
          unfold cartanC
          by_cases hji : j.1 = i.1
          · rw [if_pos hji.symm, if_pos hji]
            have : j = i := Fin.ext hji; rw [this]
          · by_cases hjm : j.1 = i.1 - 1
            · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg hji, if_pos hjm]
              have : j = ⟨i.1 - 1, by omega⟩ := Fin.ext hjm; rw [this]; omega
            · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg hji, if_neg hjm]; omega
        rw [hcongr, intSum_pair _ _ (by dsimp only; omega)]
        unfold twoRhoC; dsimp only
        rw [if_pos hin, if_neg (by omega)]
        have h1 : i.1 - 1 + 1 = n - 1 := by omega
        have h2 : 2 * n - (i.1 - 1) = n + 2 := by omega
        rw [h1, h2]
        generalize hnm : n - 1 = m
        have hn_eq : n = m + 1 := by omega
        rw [hn_eq] at hdiv2 ⊢
        have hmul : (m + 1) * (m + 1 + 1) = m * (m + 1 + 2) + 2 := by
          simp only [Nat.add_mul, Nat.mul_add]; omega
        omega
      · by_cases hin2 : i.1 + 2 = n
        · have hcongr : intSum (fun j => cartanC n i j * (twoRhoC n j : Int)) =
              intSum (fun j : Fin n =>
                if j.1 = i.1 then 2 * (twoRhoC n i : Int)
                else if j.1 = (⟨i.1 - 1, by omega⟩ : Fin n).1 then -(twoRhoC n ⟨i.1 - 1, by omega⟩ : Int)
                else if j.1 = (⟨i.1 + 1, by omega⟩ : Fin n).1 then -2 * (twoRhoC n ⟨i.1 + 1, by omega⟩ : Int)
                else 0) := by
            apply intSum_congr; intro j
            unfold cartanC
            by_cases hji : j.1 = i.1
            · rw [if_pos hji.symm, if_pos hji]
              have : j = i := Fin.ext hji; rw [this]
            · by_cases hjm : j.1 = i.1 - 1
              · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg hji, if_pos hjm]
                have : j = ⟨i.1 - 1, by omega⟩ := Fin.ext hjm; rw [this]; omega
              · by_cases hjp : j.1 = i.1 + 1
                · rw [if_neg (by omega), if_pos (by omega), if_neg hji, if_neg hjm, if_pos hjp]
                  have : j = ⟨i.1 + 1, by omega⟩ := Fin.ext hjp; rw [this]
                · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg hji, if_neg hjm, if_neg hjp]; omega
          rw [hcongr, intSum_triple _ _ _ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)]
          unfold twoRhoC; dsimp only
          rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
          have h1 : i.1 + 1 = n - 1 := by omega
          have h2 : 2 * n - i.1 = n + 2 := by omega
          have h3 : i.1 - 1 + 1 = n - 2 := by omega
          have h4 : 2 * n - (i.1 - 1) = n + 3 := by omega
          rw [h1, h2, h3, h4]
          generalize hnm : n - 2 = m
          have hn_eq : n = m + 2 := by omega
          have hnm1 : n - 1 = m + 1 := by omega
          rw [hn_eq] at hdiv2
          rw [hnm1, hn_eq]
          have hmul : 2 * ((m + 1) * (m + 2 + 2)) = m * (m + 2 + 3) + (m + 2) * (m + 2 + 1) + 2 := by
            simp only [Nat.add_mul, Nat.mul_add]; omega
          omega
        · have hcongr : intSum (fun j => cartanC n i j * (twoRhoC n j : Int)) =
              intSum (fun j : Fin n =>
                if j.1 = i.1 then 2 * (twoRhoC n i : Int)
                else if j.1 = (⟨i.1 - 1, by omega⟩ : Fin n).1 then -(twoRhoC n ⟨i.1 - 1, by omega⟩ : Int)
                else if j.1 = (⟨i.1 + 1, by omega⟩ : Fin n).1 then -(twoRhoC n ⟨i.1 + 1, by omega⟩ : Int)
                else 0) := by
            apply intSum_congr; intro j
            unfold cartanC
            by_cases hji : j.1 = i.1
            · rw [if_pos hji.symm, if_pos hji]
              have : j = i := Fin.ext hji; rw [this]
            · by_cases hjm : j.1 = i.1 - 1
              · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg hji, if_pos hjm]
                have : j = ⟨i.1 - 1, by omega⟩ := Fin.ext hjm; rw [this]; omega
              · by_cases hjp : j.1 = i.1 + 1
                · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg hji, if_neg hjm, if_pos hjp]
                  have : j = ⟨i.1 + 1, by omega⟩ := Fin.ext hjp; rw [this]; omega
                · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg hji, if_neg hjm, if_neg hjp]; omega
          rw [hcongr, intSum_triple _ _ _ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)]
          unfold twoRhoC; dsimp only
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          have hsub1 : i.1 - 1 + 1 = i.1 := by omega
          have hsub2 : 2 * n - (i.1 - 1) = (2 * n - (i.1 + 1)) + 2 := by omega
          have hsub3 : 2 * n - i.1 = (2 * n - (i.1 + 1)) + 1 := by omega
          rw [hsub1, hsub2, hsub3]
          generalize 2 * n - (i.1 + 1) = m
          generalize i.1 = k
          have h1 : 2 * ((k + 1) * (m + 1)) = k * (m + 2) + (k + 1 + 1) * m + 2 := by
            simp only [Nat.add_mul, Nat.mul_add]; omega
          omega
  · unfold IsPivotalNegQInvariant symmC twoRhoC
    intro j
    by_cases hj : j.1 + 1 = n
    · rw [if_pos hj, if_pos hj]; omega
    · rw [if_neg hj, if_neg hj, Nat.mul_one]
      have hpar : (j.1 + 1) % 2 = 0 ∨ (2 * n - j.1) % 2 = 0 := by omega
      rcases hpar with h1 | h2
      · rw [Nat.mul_mod, h1]; simp
      · rw [Nat.mul_mod, h2]; simp

private lemma part3a_D (n : Nat) (hn : 4 ≤ n) :
    IsCartanDatum (cartanD n) (symmD n) ∧
    IsTwoRhoCoeffs (cartanD n) (twoRhoD n) ∧
    (IsPivotalNegQInvariant (symmD n) (twoRhoD n) ↔ n % 4 = 0 ∨ n % 4 = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun _ => by simp [symmD], fun i => by simp [cartanD], ?_, ?_⟩
    · intro i j hij
      unfold cartanD
      have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
      rw [if_neg hne]
      repeat split <;> omega
    · intro i j
      unfold cartanD symmD
      by_cases h : i.1 = j.1
      · rw [if_pos h, if_pos h.symm]
      · rw [if_neg h, if_neg (Ne.symm h)]
        by_cases h1 : (i.1 + 3 = n ∧ j.1 + 1 = n) ∨ (j.1 + 3 = n ∧ i.1 + 1 = n)
        · rw [if_pos h1, if_pos (Or.symm h1)]
        · rw [if_neg h1, if_neg (fun h2 => h1 (Or.symm h2))]
          by_cases h2 : (i.1 + 2 = n ∧ j.1 + 1 = n) ∨ (j.1 + 2 = n ∧ i.1 + 1 = n)
          · rw [if_pos h2, if_pos (Or.symm h2)]
          · rw [if_neg h2, if_neg (fun h3 => h2 (Or.symm h3))]
            by_cases h3 : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
            · rw [if_pos h3, if_pos (Or.symm h3)]
            · rw [if_neg h3, if_neg (fun h4 => h3 (Or.symm h4))]
  · intro i
    have hdiv2 : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
      have hev : (n * (n - 1)) % 2 = 0 := by
        have : n % 2 = 0 ∨ n % 2 = 1 := by omega
        rcases this with h | h
        · rw [Nat.mul_mod, h]; simp
        · have h1 : (n - 1) % 2 = 0 := by omega
          rw [Nat.mul_mod, h, h1]
      omega
    by_cases hi0 : i.1 = 0
    · have hcongr : intSum (fun j => cartanD n i j * (twoRhoD n j : Int)) =
          intSum (fun j : Fin n =>
            if j.1 = (⟨0, by omega⟩ : Fin n).1 then 2 * (twoRhoD n ⟨0, by omega⟩ : Int)
            else if j.1 = (⟨1, by omega⟩ : Fin n).1 then -(twoRhoD n ⟨1, by omega⟩ : Int)
            else 0) := by
        apply intSum_congr; intro j
        unfold cartanD
        by_cases hj0 : j.1 = 0
        · rw [if_pos (by omega), if_pos hj0]
          have : j = ⟨0, by omega⟩ := Fin.ext hj0; rw [this]
        · by_cases hj1 : j.1 = 1
          · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
              if_neg hj0, if_pos hj1]
            have : j = ⟨1, by omega⟩ := Fin.ext hj1; rw [this]; omega
          · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
              if_neg hj0, if_neg hj1]; omega
      rw [hcongr, intSum_pair _ _ (by dsimp only; omega)]
      unfold twoRhoD; dsimp only
      rw [if_neg (by omega), if_neg (by omega)]
      omega
    · by_cases hin1 : i.1 + 1 = n
      · have hcongr : intSum (fun j => cartanD n i j * (twoRhoD n j : Int)) =
            intSum (fun j : Fin n =>
              if j.1 = i.1 then 2 * (twoRhoD n i : Int)
              else if j.1 = (⟨n - 3, by omega⟩ : Fin n).1 then -(twoRhoD n ⟨n - 3, by omega⟩ : Int)
              else 0) := by
          apply intSum_congr; intro j
          unfold cartanD
          by_cases hji : j.1 = i.1
          · rw [if_pos hji.symm, if_pos hji]
            have : j = i := Fin.ext hji; rw [this]
          · by_cases hj3 : j.1 = n - 3
            · rw [if_neg (by omega), if_pos (by omega), if_neg hji, if_pos hj3]
              have : j = ⟨n - 3, by omega⟩ := Fin.ext hj3; rw [this]; omega
            · by_cases hj2 : j.1 = n - 2
              · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg hji, if_neg hj3]; omega
              · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
                  if_neg hji, if_neg hj3]; omega
        rw [hcongr, intSum_pair _ _ (by dsimp only; omega)]
        unfold twoRhoD; dsimp only
        rw [if_pos (by omega), if_neg (by omega)]
        have h1 : n - 3 + 1 = n - 2 := by omega
        have h2 : 2 * n - 2 - (n - 3) = n + 1 := by omega
        rw [h1, h2]
        generalize hnm : n - 2 = m
        have hn_eq : n = m + 2 := by omega
        have hnm1 : n - 1 = m + 1 := by omega
        rw [hnm1, hn_eq] at hdiv2 ⊢
        have hmul : (m + 2) * (m + 1) = m * (m + 2 + 1) + 2 := by
          simp only [Nat.add_mul, Nat.mul_add]; omega
        omega
      · by_cases hin2 : i.1 + 2 = n
        · have hcongr : intSum (fun j => cartanD n i j * (twoRhoD n j : Int)) =
              intSum (fun j : Fin n =>
                if j.1 = i.1 then 2 * (twoRhoD n i : Int)
                else if j.1 = (⟨n - 3, by omega⟩ : Fin n).1 then -(twoRhoD n ⟨n - 3, by omega⟩ : Int)
                else 0) := by
            apply intSum_congr; intro j
            unfold cartanD
            by_cases hji : j.1 = i.1
            · rw [if_pos hji.symm, if_pos hji]
              have : j = i := Fin.ext hji; rw [this]
            · by_cases hj3 : j.1 = n - 3
              · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
                  if_neg hji, if_pos hj3]
                have : j = ⟨n - 3, by omega⟩ := Fin.ext hj3; rw [this]; omega
              · by_cases hj1 : j.1 = n - 1
                · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg hji, if_neg hj3]; omega
                · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
                    if_neg hji, if_neg hj3]; omega
          rw [hcongr, intSum_pair _ _ (by dsimp only; omega)]
          unfold twoRhoD; dsimp only
          rw [if_pos (by omega), if_neg (by omega)]
          have h1 : n - 3 + 1 = n - 2 := by omega
          have h2 : 2 * n - 2 - (n - 3) = n + 1 := by omega
          rw [h1, h2]
          generalize hnm : n - 2 = m
          have hn_eq : n = m + 2 := by omega
          have hnm1 : n - 1 = m + 1 := by omega
          rw [hn_eq] at hdiv2
          rw [hnm1, hn_eq]
          have hmul : (m + 2) * (m + 1) = m * (m + 2 + 1) + 2 := by
            simp only [Nat.add_mul, Nat.mul_add]; omega
          have hsub : m + 2 - 1 = m + 1 := by omega
          try rw [hsub] at hdiv2
          try rw [hsub]
          omega
        · by_cases hin3 : i.1 + 3 = n
          · have hcongr : intSum (fun j => cartanD n i j * (twoRhoD n j : Int)) =
                intSum (fun j : Fin n =>
                  if j.1 = i.1 then 2 * (twoRhoD n i : Int)
                  else if j.1 = (⟨i.1 - 1, by omega⟩ : Fin n).1 then -(twoRhoD n ⟨i.1 - 1, by omega⟩ : Int)
                  else if j.1 = (⟨n - 2, by omega⟩ : Fin n).1 then -(twoRhoD n ⟨n - 2, by omega⟩ : Int)
                  else if j.1 = (⟨n - 1, by omega⟩ : Fin n).1 then -(twoRhoD n ⟨n - 1, by omega⟩ : Int)
                  else 0) := by
              apply intSum_congr; intro j
              unfold cartanD
              by_cases hji : j.1 = i.1
              · rw [if_pos hji.symm, if_pos hji]
                have : j = i := Fin.ext hji; rw [this]
              · by_cases hjm : j.1 = i.1 - 1
                · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
                    if_neg hji, if_pos hjm]
                  have : j = ⟨i.1 - 1, by omega⟩ := Fin.ext hjm; rw [this]; omega
                · by_cases hj2 : j.1 = n - 2
                  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
                      if_neg hji, if_neg hjm, if_pos hj2]
                    have : j = ⟨n - 2, by omega⟩ := Fin.ext hj2; rw [this]; omega
                  · by_cases hj1 : j.1 = n - 1
                    · rw [if_neg (by omega), if_pos (by omega),
                        if_neg hji, if_neg hjm, if_neg hj2, if_pos hj1]
                      have : j = ⟨n - 1, by omega⟩ := Fin.ext hj1; rw [this]; omega
                    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
                        if_neg hji, if_neg hjm, if_neg hj2, if_neg hj1]; omega
            rw [hcongr, intSum_quad _ _ _ _ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)]
            unfold twoRhoD; dsimp only
            rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega)]
            have h1 : i.1 + 1 = n - 2 := by omega
            have h2 : 2 * n - 2 - i.1 = n + 1 := by omega
            have h3 : i.1 - 1 + 1 = n - 3 := by omega
            have h4 : 2 * n - 2 - (i.1 - 1) = n + 2 := by omega
            rw [h1, h2, h3, h4]
            generalize hnm : n - 3 = m
            have hn_eq : n = m + 3 := by omega
            have hnm1 : n - 1 = m + 2 := by omega
            have hnm2 : n - 2 = m + 1 := by omega
            rw [hnm1, hn_eq] at hdiv2; rw [hnm1, hnm2, hn_eq]
            have hmul : 2 * ((m + 1) * (m + 3 + 1)) = m * (m + 3 + 2) + (m + 3) * (m + 2) + 2 := by
              simp only [Nat.add_mul, Nat.mul_add]; omega
            omega
          · have hcongr : intSum (fun j => cartanD n i j * (twoRhoD n j : Int)) =
                intSum (fun j : Fin n =>
                  if j.1 = i.1 then 2 * (twoRhoD n i : Int)
                  else if j.1 = (⟨i.1 - 1, by omega⟩ : Fin n).1 then -(twoRhoD n ⟨i.1 - 1, by omega⟩ : Int)
                  else if j.1 = (⟨i.1 + 1, by omega⟩ : Fin n).1 then -(twoRhoD n ⟨i.1 + 1, by omega⟩ : Int)
                  else 0) := by
              apply intSum_congr; intro j
              unfold cartanD
              by_cases hji : j.1 = i.1
              · rw [if_pos hji.symm, if_pos hji]
                have : j = i := Fin.ext hji; rw [this]
              · by_cases hjm : j.1 = i.1 - 1
                · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
                    if_neg hji, if_pos hjm]
                  have : j = ⟨i.1 - 1, by omega⟩ := Fin.ext hjm; rw [this]; omega
                · by_cases hjp : j.1 = i.1 + 1
                  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
                      if_neg hji, if_neg hjm, if_pos hjp]
                    have : j = ⟨i.1 + 1, by omega⟩ := Fin.ext hjp; rw [this]; omega
                  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
                      if_neg hji, if_neg hjm, if_neg hjp]; omega
            rw [hcongr, intSum_triple _ _ _ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)]
            unfold twoRhoD; dsimp only
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
            have hsub1 : i.1 - 1 + 1 = i.1 := by omega
            have hsub2 : 2 * n - 2 - (i.1 - 1) = (2 * n - 2 - (i.1 + 1)) + 2 := by omega
            have hsub3 : 2 * n - 2 - i.1 = (2 * n - 2 - (i.1 + 1)) + 1 := by omega
            rw [hsub1, hsub2, hsub3]
            generalize 2 * n - 2 - (i.1 + 1) = m
            generalize i.1 = k
            have h1 : 2 * ((k + 1) * (m + 1)) = k * (m + 2) + (k + 1 + 1) * m + 2 := by
              simp only [Nat.add_mul, Nat.mul_add]; omega
            omega
  · unfold IsPivotalNegQInvariant symmD twoRhoD
    have hmod4 : (n * (n - 1) / 2) % 2 = 0 ↔ n % 4 = 0 ∨ n % 4 = 1 := by
      have hq : n = 4 * (n / 4) + n % 4 := (Nat.div_add_mod n 4).symm
      generalize n / 4 = q at hq
      have hr : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
      rcases hr with hr | hr | hr | hr
      · rw [hr] at hq
        have hn1 : n - 1 = 4 * q - 1 := by omega
        have hprod : n * (n - 1) = 4 * (q * (4 * q - 1)) := by
          rw [hn1, hq, Nat.add_zero, Nat.mul_assoc]
        rw [hprod]
        constructor <;> intro _
        · left; omega
        · omega
      · rw [hr] at hq
        have hn1 : n - 1 = 4 * q := by omega
        have hprod : n * (n - 1) = 4 * ((4 * q + 1) * q) := by
          rw [hn1, hq, Nat.mul_comm (4 * q + 1), Nat.mul_assoc, Nat.mul_comm q]
        rw [hprod]
        constructor <;> intro _
        · right; omega
        · omega
      · rw [hr] at hq
        have hn1 : n - 1 = 4 * q + 1 := by omega
        have hprod : n * (n - 1) = 4 * (4 * (q * q) + 3 * q) + 2 := by
          rw [hn1, hq]
          simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
          have hcomm : q * (4 * q) = 4 * (q * q) := by rw [← Nat.mul_assoc, Nat.mul_comm q 4, Nat.mul_assoc]
          rw [hcomm]; omega
        rw [hprod]
        constructor <;> intro h <;> omega
      · rw [hr] at hq
        have hn1 : n - 1 = 4 * q + 2 := by omega
        have hprod : n * (n - 1) = 4 * (4 * (q * q) + 5 * q + 1) + 2 := by
          rw [hn1, hq]
          simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
          have hcomm : q * (4 * q) = 4 * (q * q) := by rw [← Nat.mul_assoc, Nat.mul_comm q 4, Nat.mul_assoc]
          rw [hcomm]; omega
        rw [hprod]
        constructor <;> intro h <;> omega
    constructor
    · intro h
      have hlast := h ⟨n - 1, by omega⟩
      dsimp only at hlast
      rw [if_pos (by omega), Nat.mul_one] at hlast
      exact hmod4.mp hlast
    · intro h4 j
      rw [Nat.mul_one]
      by_cases hj : j.1 + 2 ≥ n
      · rw [if_pos hj]
        exact hmod4.mpr h4
      · rw [if_neg hj]
        have hpar : (j.1 + 1) % 2 = 0 ∨ (2 * n - 2 - j.1) % 2 = 0 := by omega
        rcases hpar with h1 | h2
        · rw [Nat.mul_mod, h1]; simp
        · rw [Nat.mul_mod, h2]; simp

-- ============================================================================
-- Section 4: Part 3c (Rank-2 Drinfeld twists)
-- ============================================================================

private lemma rank2_twist_check (A : Fin 2 → Fin 2 → Int) (d : Fin 2 → Nat)
    (h00 : A 0 0 % 2 = 0) (h11 : A 1 1 % 2 = 0)
    (h01 : (A 0 1 % 2 != 0) = (d 1 % 2 != 0))
    (h10 : (A 1 0 % 2 != 0) = (d 0 % 2 != 0)) :
    IsDrinfeldTwistMatrix A d rank2TwistMat := by
  have hbilin : ∀ u v : Fin 2 → Int,
      boolBilin rank2TwistMat u v = ((u 0 % 2 != 0) && (v 1 % 2 != 0)) := by
    intro u v
    dsimp [boolBilin, boolBilin.rowSum, rank2TwistMat]
    cases (u 0 % 2 != 0) <;> cases (v 1 % 2 != 0) <;> rfl
  constructor
  · intro mu i
    rw [hbilin, hbilin]
    unfold simpleRootCoord weightRootPair
    have hmul_mod : ∀ (a : Nat) (b : Int), (((a : Int) * b) % 2 != 0) = ((a % 2 != 0) && (b % 2 != 0)) := by
      intro a b
      have ha' : (a : Int) % 2 = 0 ∨ (a : Int) % 2 = 1 := by omega
      have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
      rcases ha' with ha | ha <;> rcases hb with hb | hb
      · have h0 : a % 2 = 0 := by omega
        have : ((a : Int) * b) % 2 = 0 := by rw [Int.mul_emod, ha, hb]; rfl
        rw [this, h0, hb]; rfl
      · have h0 : a % 2 = 0 := by omega
        have : ((a : Int) * b) % 2 = 0 := by rw [Int.mul_emod, ha, hb]; rfl
        rw [this, h0, hb]; rfl
      · have h1 : a % 2 = 1 := by omega
        have : ((a : Int) * b) % 2 = 0 := by rw [Int.mul_emod, ha, hb]; rfl
        rw [this, h1, hb]; rfl
      · have h1 : a % 2 = 1 := by omega
        have : ((a : Int) * b) % 2 = 1 := by rw [Int.mul_emod, ha, hb]; rfl
        rw [this, h1, hb]; rfl
    rw [hmul_mod]
    match i with
    | ⟨0, _⟩ =>
      change xor ((mu 0 % 2 != 0) && (A 1 0 % 2 != 0)) ((A 0 0 % 2 != 0) && (mu 1 % 2 != 0)) =
        ((d 0 % 2 != 0) && (mu 0 % 2 != 0))
      rw [h00, h10]
      cases (mu 0 % 2 != 0) <;> cases (mu 1 % 2 != 0) <;> cases (d 0 % 2 != 0) <;> rfl
    | ⟨1, _⟩ =>
      change xor ((mu 0 % 2 != 0) && (A 1 1 % 2 != 0)) ((A 0 1 % 2 != 0) && (mu 1 % 2 != 0)) =
        ((d 1 % 2 != 0) && (mu 1 % 2 != 0))
      rw [h11, h01]
      cases (mu 0 % 2 != 0) <;> cases (mu 1 % 2 != 0) <;> cases (d 1 % 2 != 0) <;> rfl
  · intro i
    rw [hbilin]
    unfold simpleRootCoord
    match i with
    | ⟨0, _⟩ =>
      change ((A 0 0 % 2 != 0) && (A 1 0 % 2 != 0)) = false
      rw [h00]; rfl
    | ⟨1, _⟩ =>
      change ((A 0 1 % 2 != 0) && (A 1 1 % 2 != 0)) = false
      rw [h11]; simp

end OMA.S_mo_180098

theorem OMA.solution : type_of% @OMA.S_mo_180098.main := by
  open OMA.S_mo_180098 in
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R z o add mul neg q qInv hR hq
    exact part1a_proof hR hq
  · intro R z o add mul neg q qInv Npos lamPair rhoPair hR hq hrho
    exact part1b_proof hR hq Npos lamPair rhoPair hrho
  · intro R z o add mul neg pos q qInv Npos lamPair rhoPair hR hP hq hqPos hqInvPos hrho
    exact part1c_proof hR hP hq hqPos hqInvPos Npos lamPair rhoPair hrho
  · intro R z o add mul neg r A d c hR hC h2r
    exact part2a_proof R z o add mul neg r A d c hR hC h2r
  · intro R z o add mul neg r A d M hR
    exact part2b_proof R z o add mul neg r A d M hR
  · exact part3a_A
  · exact part3a_B
  · exact part3a_C
  · exact part3a_D
  · exact ⟨by unfold IsCartanDatum; decide, by unfold IsTwoRhoCoeffs; decide,
      by unfold IsPivotalNegQInvariant; decide⟩
  · exact ⟨by unfold IsCartanDatum; decide, by unfold IsTwoRhoCoeffs; decide,
      by unfold IsPivotalNegQInvariant; decide⟩
  · exact ⟨by unfold IsCartanDatum; decide, by unfold IsTwoRhoCoeffs; decide,
      by unfold IsPivotalNegQInvariant; decide⟩
  · exact ⟨by unfold IsCartanDatum; decide, by unfold IsTwoRhoCoeffs; decide,
      by unfold IsPivotalNegQInvariant; decide⟩
  · exact ⟨by unfold IsCartanDatum; decide, by unfold IsTwoRhoCoeffs; decide,
      by unfold IsPivotalNegQInvariant; decide⟩
  · refine ⟨?_, ?_, ?_, by unfold IsPivotalNegQInvariant; decide⟩
    · exact rank2_twist_check (cartanA 2) (symmA 2) (by decide) (by decide) (by decide) (by decide)
    · exact rank2_twist_check (cartanB 2) (symmB 2) (by decide) (by decide) (by decide) (by decide)
    · exact rank2_twist_check cartanG2 symmG2 (by decide) (by decide) (by decide) (by decide)
