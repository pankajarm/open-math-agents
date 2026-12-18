import OMAStatements.S_mo_385189

namespace OMA_mo_385189_Proof

open OMA.S_mo_385189

/-! ### 1. Basic `AbGroup` and `sumInt` / `sumFin` lemmas -/

private lemma ab_add_zero (A : AbGroup) (x : A.G) : A.add x A.zero = x := by
  rw [A.add_comm, A.zero_add]

private lemma ab_add_right_neg (A : AbGroup) (x : A.G) : A.add x (A.neg x) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private lemma ab_add_left_comm (A : AbGroup) (x y z : A.G) :
    A.add x (A.add y z) = A.add y (A.add x z) := by
  rw [← A.add_assoc, A.add_comm x y, A.add_assoc]

private lemma ab_neg_unique (A : AbGroup) {x y : A.G} (h : A.add y x = A.zero) : y = A.neg x := by
  have h1 : A.add (A.add y x) (A.neg x) = A.add A.zero (A.neg x) := congrArg (fun z => A.add z (A.neg x)) h
  rw [A.add_assoc, ab_add_right_neg, ab_add_zero, A.zero_add] at h1
  exact h1

private lemma ab_neg_zero (A : AbGroup) : A.neg A.zero = A.zero :=
  (ab_neg_unique A (A.zero_add A.zero)).symm

private lemma ab_neg_neg (A : AbGroup) (x : A.G) : A.neg (A.neg x) = x :=
  (ab_neg_unique A (ab_add_right_neg A x)).symm

private lemma ab_neg_add (A : AbGroup) (x y : A.G) :
    A.neg (A.add x y) = A.add (A.neg x) (A.neg y) := by
  symm
  apply ab_neg_unique A
  rw [A.add_assoc, ab_add_left_comm A (A.neg y) x y, A.add_left_neg, ab_add_zero, A.add_left_neg]

private lemma ab_nsmul_zero_right (A : AbGroup) (n : Nat) : A.nsmul n A.zero = A.zero := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [AbGroup.nsmul, ih, A.zero_add]

private lemma ab_nsmul_add_left (A : AbGroup) (m n : Nat) (x : A.G) :
    A.nsmul (m + n) x = A.add (A.nsmul m x) (A.nsmul n x) := by
  induction n with
  | zero => simp only [Nat.add_zero, AbGroup.nsmul, ab_add_zero]
  | succ n ih =>
      rw [Nat.add_succ]
      change A.add (A.nsmul (m + n) x) x = A.add (A.nsmul m x) (A.add (A.nsmul n x) x)
      rw [ih, A.add_assoc]

private lemma ab_nsmul_add_right (A : AbGroup) (n : Nat) (x y : A.G) :
    A.nsmul n (A.add x y) = A.add (A.nsmul n x) (A.nsmul n y) := by
  induction n with
  | zero => simp only [AbGroup.nsmul, A.zero_add]
  | succ n ih =>
      simp only [AbGroup.nsmul, ih]
      rw [A.add_assoc, ab_add_left_comm A (A.nsmul n y) x y, ← A.add_assoc]

private lemma ab_nsmul_neg_right (A : AbGroup) (n : Nat) (x : A.G) :
    A.nsmul n (A.neg x) = A.neg (A.nsmul n x) := by
  induction n with
  | zero => simp only [AbGroup.nsmul, ab_neg_zero]
  | succ n ih => simp only [AbGroup.nsmul, ih, ab_neg_add]

private lemma ab_nsmul_mul (A : AbGroup) (m n : Nat) (x : A.G) :
    A.nsmul (m * n) x = A.nsmul m (A.nsmul n x) := by
  induction m with
  | zero => simp only [Nat.zero_mul, AbGroup.nsmul]
  | succ m ih =>
      rw [Nat.succ_mul, ab_nsmul_add_left, ih]
      rfl

private lemma ab_zsmul_zero_left (A : AbGroup) (x : A.G) : A.zsmul 0 x = A.zero := rfl

private lemma ab_zsmul_one_left (A : AbGroup) (x : A.G) : A.zsmul 1 x = x := by
  change A.add A.zero x = x
  exact A.zero_add x

private lemma ab_zsmul_zero_right (A : AbGroup) (k : Int) : A.zsmul k A.zero = A.zero := by
  cases k with
  | ofNat n => exact ab_nsmul_zero_right A n
  | negSucc n => simp only [AbGroup.zsmul, ab_nsmul_zero_right, ab_neg_zero]

private lemma ab_zsmul_neg_left (A : AbGroup) (k : Int) (x : A.G) :
    A.zsmul (-k) x = A.neg (A.zsmul k x) := by
  cases k with
  | ofNat n =>
      cases n with
      | zero => exact (ab_neg_zero A).symm
      | succ n => rfl
  | negSucc n =>
      change A.nsmul (n + 1) x = A.neg (A.neg (A.nsmul (n + 1) x))
      exact (ab_neg_neg A _).symm

private lemma ab_zsmul_add_right (A : AbGroup) (k : Int) (x y : A.G) :
    A.zsmul k (A.add x y) = A.add (A.zsmul k x) (A.zsmul k y) := by
  cases k with
  | ofNat n => exact ab_nsmul_add_right A n x y
  | negSucc n => simp only [AbGroup.zsmul, ab_nsmul_add_right, ab_neg_add]

private lemma ab_zsmul_neg_right (A : AbGroup) (k : Int) (x : A.G) :
    A.zsmul k (A.neg x) = A.neg (A.zsmul k x) := by
  cases k with
  | ofNat n => exact ab_nsmul_neg_right A n x
  | negSucc n => simp only [AbGroup.zsmul, ab_nsmul_neg_right]

private lemma ab_zsmul_subNatNat (A : AbGroup) (m n : Nat) (x : A.G) :
    A.zsmul (Int.ofNat m - Int.ofNat n) x = A.add (A.nsmul m x) (A.neg (A.nsmul n x)) := by
  by_cases h : n ≤ m
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have h1 : Int.ofNat (n + d) - Int.ofNat n = Int.ofNat d := by
      simp only [Int.ofNat_eq_natCast]; omega
    rw [h1, AbGroup.zsmul, ab_nsmul_add_left, A.add_comm (A.nsmul n x), A.add_assoc,
      ab_add_right_neg, ab_add_zero]
  · have h' : m < n := Nat.lt_of_not_ge h
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt h'
    have h1 : Int.ofNat m - Int.ofNat n = Int.negSucc d := by
      simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
    rw [h1, hd, Nat.add_assoc]
    change A.neg (A.nsmul (d + 1) x) = A.add (A.nsmul m x) (A.neg (A.nsmul (m + (d + 1)) x))
    rw [ab_nsmul_add_left A m (d + 1), ab_neg_add, ← A.add_assoc, ab_add_right_neg, A.zero_add]

private lemma ab_zsmul_add_left (A : AbGroup) (a b : Int) (x : A.G) :
    A.zsmul (a + b) x = A.add (A.zsmul a x) (A.zsmul b x) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
        change A.nsmul (m + n) x = A.add (A.nsmul m x) (A.nsmul n x)
        exact ab_nsmul_add_left A m n x
    | negSucc n =>
        have h : Int.ofNat m + Int.negSucc n = Int.ofNat m - Int.ofNat (n + 1) := by
          simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
        rw [h]
        exact ab_zsmul_subNatNat A m (n + 1) x
  | negSucc m =>
    cases b with
    | ofNat n =>
        have h : Int.negSucc m + Int.ofNat n = Int.ofNat n - Int.ofNat (m + 1) := by
          simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
        rw [h, ab_zsmul_subNatNat, A.add_comm]
        rfl
    | negSucc n =>
        have h : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by
          simp only [Int.negSucc_eq]; omega
        rw [h, AbGroup.zsmul]
        have hm : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
        rw [hm, ab_nsmul_add_left, ab_neg_add]
        rfl

private lemma ab_zsmul_mul (A : AbGroup) (a b : Int) (x : A.G) :
    A.zsmul (a * b) x = A.zsmul a (A.zsmul b x) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
        change A.nsmul (m * n) x = A.nsmul m (A.nsmul n x)
        exact ab_nsmul_mul A m n x
    | negSucc n =>
        have h : Int.ofNat m * Int.negSucc n = -(Int.ofNat (m * (n + 1))) := by
          simp only [Int.ofNat_eq_natCast, Int.negSucc_eq, Int.natCast_mul, Int.natCast_add,
            Int.natCast_one, Int.mul_neg]
        rw [h, ab_zsmul_neg_left]
        change A.neg (A.nsmul (m * (n + 1)) x) = A.nsmul m (A.neg (A.nsmul (n + 1) x))
        rw [ab_nsmul_mul, ab_nsmul_neg_right]
  | negSucc m =>
    cases b with
    | ofNat n =>
        have h : Int.negSucc m * Int.ofNat n = -(Int.ofNat ((m + 1) * n)) := by
          simp only [Int.ofNat_eq_natCast, Int.negSucc_eq, Int.natCast_mul, Int.natCast_add,
            Int.natCast_one, Int.neg_mul]
        rw [h, ab_zsmul_neg_left]
        change A.neg (A.nsmul ((m + 1) * n) x) = A.neg (A.nsmul (m + 1) (A.nsmul n x))
        rw [ab_nsmul_mul]
    | negSucc n =>
        have h : Int.negSucc m * Int.negSucc n = Int.ofNat ((m + 1) * (n + 1)) := by
          simp only [Int.ofNat_eq_natCast, Int.negSucc_eq, Int.natCast_mul, Int.natCast_add,
            Int.natCast_one, Int.neg_mul_neg]
        rw [h]
        change A.nsmul ((m + 1) * (n + 1)) x = A.neg (A.nsmul (m + 1) (A.neg (A.nsmul (n + 1) x)))
        rw [ab_nsmul_neg_right, ab_neg_neg, ab_nsmul_mul]

private lemma sumFin_congr (A : AbGroup) (m : Nat) (f g : Fin m → A.G) (h : ∀ i, f i = g i) :
    A.sumFin m f = A.sumFin m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [AbGroup.sumFin]
      rw [ih _ _ (fun i => h _), h]

private lemma sumFin_zero (A : AbGroup) (m : Nat) : A.sumFin m (fun _ => A.zero) = A.zero := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [AbGroup.sumFin, ih, A.zero_add]

private lemma sumFin_add (A : AbGroup) (m : Nat) (f g : Fin m → A.G) :
    A.sumFin m (fun i => A.add (f i) (g i)) = A.add (A.sumFin m f) (A.sumFin m g) := by
  induction m with
  | zero => simp only [AbGroup.sumFin, A.zero_add]
  | succ m ih =>
      simp only [AbGroup.sumFin, ih]
      rw [A.add_assoc, ab_add_left_comm A (A.sumFin m _) (f _) (g _), ← A.add_assoc]

private lemma sumFin_neg (A : AbGroup) (m : Nat) (f : Fin m → A.G) :
    A.sumFin m (fun i => A.neg (f i)) = A.neg (A.sumFin m f) := by
  induction m with
  | zero => simp only [AbGroup.sumFin, ab_neg_zero]
  | succ m ih => simp only [AbGroup.sumFin, ih, ab_neg_add]

private lemma sumFin_zsmul (A : AbGroup) (m : Nat) (k : Int) (f : Fin m → A.G) :
    A.sumFin m (fun i => A.zsmul k (f i)) = A.zsmul k (A.sumFin m f) := by
  induction m with
  | zero => simp only [AbGroup.sumFin, ab_zsmul_zero_right]
  | succ m ih => simp only [AbGroup.sumFin, ih, ab_zsmul_add_right]

private lemma sumFin_comm (A : AbGroup) (m n : Nat) (f : Fin m → Fin n → A.G) :
    A.sumFin m (fun i => A.sumFin n (fun j => f i j)) =
      A.sumFin n (fun j => A.sumFin m (fun i => f i j)) := by
  induction m with
  | zero => simp only [AbGroup.sumFin, sumFin_zero]
  | succ m ih =>
      simp only [AbGroup.sumFin, ih, ← sumFin_add]

private lemma sumFin_zsmul_eq (A : AbGroup) (m : Nat) (f : Fin m → Int) (x : A.G) :
    A.sumFin m (fun i => A.zsmul (f i) x) = A.zsmul (sumInt m f) x := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [AbGroup.sumFin, sumInt, ih, ab_zsmul_add_left]

private lemma sumInt_congr (m : Nat) (f g : Fin m → Int) (h : ∀ i, f i = g i) :
    sumInt m f = sumInt m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [sumInt]
      rw [ih _ _ (fun i => h _), h]

private lemma sumInt_zero (m : Nat) : sumInt m (fun _ => 0) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [sumInt, ih, Int.add_zero]

private lemma sumInt_add (m : Nat) (f g : Fin m → Int) :
    sumInt m (fun i => f i + g i) = sumInt m f + sumInt m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [sumInt, ih]
      omega

private lemma sumInt_mul_left (m : Nat) (c : Int) (f : Fin m → Int) :
    sumInt m (fun i => c * f i) = c * sumInt m f := by
  induction m with
  | zero => simp only [sumInt, Int.mul_zero]
  | succ m ih =>
      simp only [sumInt, ih, Int.mul_add]

private lemma sumInt_mul_right (m : Nat) (c : Int) (f : Fin m → Int) :
    sumInt m (fun i => f i * c) = sumInt m f * c := by
  induction m with
  | zero => simp only [sumInt, Int.zero_mul]
  | succ m ih =>
      simp only [sumInt, ih, Int.add_mul]

private lemma sumInt_comm (m n : Nat) (f : Fin m → Fin n → Int) :
    sumInt m (fun i => sumInt n (fun j => f i j)) =
      sumInt n (fun j => sumInt m (fun i => f i j)) := by
  induction m with
  | zero => simp only [sumInt, sumInt_zero]
  | succ m ih =>
      simp only [sumInt, ih, ← sumInt_add]

private lemma sumInt_split (a b : Nat) (f : Fin (a + b) → Int) :
    sumInt (a + b) f =
      sumInt a (fun i => f ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right a b)⟩) +
      sumInt b (fun j => f ⟨a + j.1, Nat.add_lt_add_left j.2 a⟩) := by
  induction b with
  | zero =>
      simp only [Nat.add_zero, sumInt, Int.add_zero]
      rfl
  | succ b ih =>
      change sumInt (a + b) (fun k => f ⟨k.1, Nat.lt_succ_of_lt k.2⟩) + f ⟨a + b, _⟩ =
        sumInt a (fun i => f ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right a (b + 1))⟩) +
        (sumInt b (fun j => f ⟨a + j.1, Nat.add_lt_add_left (Nat.lt_succ_of_lt j.2) a⟩) +
          f ⟨a + b, Nat.add_lt_add_left (Nat.lt_succ_self b) a⟩)
      rw [ih (fun k => f ⟨k.1, Nat.lt_succ_of_lt k.2⟩), Int.add_assoc]

private lemma sumInt_single (m : Nat) (k : Fin m) (f : Fin m → Int)
    (h : ∀ j : Fin m, j ≠ k → f j = 0) :
    sumInt m f = f k := by
  induction m with
  | zero => exact Fin.elim0 k
  | succ m ih =>
      simp only [sumInt]
      by_cases hk : k.1 = m
      · have hk' : k = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hk
        subst hk'
        have hzero : sumInt m (fun j => f ⟨j.1, Nat.lt_succ_of_lt j.2⟩) = 0 := by
          rw [sumInt_congr m _ (fun _ => 0) (fun j => h _ (fun heq => by
            have := congrArg Fin.val heq; dsimp at this; omega))]
          exact sumInt_zero m
        rw [hzero, Int.zero_add]
      · have hklt : k.1 < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.2) hk
        have hlast : f ⟨m, Nat.lt_succ_self m⟩ = 0 := h _ (fun heq => by
          have := congrArg Fin.val heq; dsimp at this; omega)
        rw [hlast, Int.add_zero]
        exact ih ⟨k.1, hklt⟩ (fun j => f ⟨j.1, Nat.lt_succ_of_lt j.2⟩) (fun j hj =>
          h ⟨j.1, Nat.lt_succ_of_lt j.2⟩ (fun heq => hj (Fin.ext (by simpa using congrArg Fin.val heq))))

/-! ### 2. Cochain complex and pullback lemmas -/

private lemma evalD_add (C : RawComplex) (A : AbGroup) (n : Nat) (α β : Fin (C.rank n) → A.G) :
    evalD C A n (fun j => A.add (α j) (β j)) =
      fun i => A.add (evalD C A n α i) (evalD C A n β i) := by
  funext i
  simp only [evalD, ab_zsmul_add_right, sumFin_add]

private lemma evalD_neg (C : RawComplex) (A : AbGroup) (n : Nat) (α : Fin (C.rank n) → A.G) :
    evalD C A n (fun j => A.neg (α j)) = fun i => A.neg (evalD C A n α i) := by
  funext i
  simp only [evalD, ab_zsmul_neg_right, sumFin_neg]

private lemma evalD_zero (C : RawComplex) (A : AbGroup) (n : Nat) :
    evalD C A n (fun _ => A.zero) = fun _ => A.zero := by
  funext i
  simp only [evalD, ab_zsmul_zero_right, sumFin_zero]

private lemma evalD_evalD_eq_zero (C : RawComplex) (A : AbGroup) (n : Nat)
    (hC : IsFreeComplex C) (α : Fin (C.rank n) → A.G) :
    evalD C A (n + 1) (evalD C A n α) = fun _ => A.zero := by
  funext i
  simp only [evalD]
  rw [sumFin_congr A (C.rank (n + 1)) _
    (fun j => A.sumFin (C.rank n) (fun k => A.zsmul (C.d (n + 1) i j * C.d n j k) (α k)))
    (fun j => by
      rw [← sumFin_zsmul]
      exact sumFin_congr A _ _ _ (fun k => (ab_zsmul_mul A _ _ _).symm))]
  rw [sumFin_comm]
  rw [sumFin_congr A (C.rank n) _ (fun _ => A.zero) (fun k => by
    rw [sumFin_zsmul_eq, hC n i k, ab_zsmul_zero_left])]
  exact sumFin_zero A _

private lemma pullback_add {C D : RawComplex} (f : RawMap C D) (A : AbGroup) (n : Nat)
    (α β : Fin (C.rank n) → A.G) :
    pullback f A n (fun j => A.add (α j) (β j)) =
      fun i => A.add (pullback f A n α i) (pullback f A n β i) := by
  funext i
  simp only [pullback, ab_zsmul_add_right, sumFin_add]

private lemma pullback_neg {C D : RawComplex} (f : RawMap C D) (A : AbGroup) (n : Nat)
    (α : Fin (C.rank n) → A.G) :
    pullback f A n (fun j => A.neg (α j)) = fun i => A.neg (pullback f A n α i) := by
  funext i
  simp only [pullback, ab_zsmul_neg_right, sumFin_neg]

private lemma pullback_zero {C D : RawComplex} (f : RawMap C D) (A : AbGroup) (n : Nat) :
    pullback f A n (fun _ => A.zero) = fun _ => A.zero := by
  funext i
  simp only [pullback, ab_zsmul_zero_right, sumFin_zero]

private lemma pullback_evalD {C D : RawComplex} (f : RawMap C D) (A : AbGroup) (n : Nat)
    (hf : IsCochainMap f) (α : Fin (C.rank n) → A.G) :
    pullback f A (n + 1) (evalD C A n α) = evalD D A n (pullback f A n α) := by
  funext i
  simp only [pullback, evalD]
  rw [sumFin_congr A (C.rank (n + 1)) _
    (fun j => A.sumFin (C.rank n) (fun k => A.zsmul (f (n + 1) i j * C.d n j k) (α k)))
    (fun j => by
      rw [← sumFin_zsmul]
      exact sumFin_congr A _ _ _ (fun k => (ab_zsmul_mul A _ _ _).symm))]
  rw [sumFin_comm A (C.rank (n + 1)) (C.rank n)]
  rw [sumFin_congr A (D.rank n) _
    (fun j => A.sumFin (C.rank n) (fun k => A.zsmul (D.d n i j * f n j k) (α k)))
    (fun j => by
      rw [← sumFin_zsmul]
      exact sumFin_congr A _ _ _ (fun k => (ab_zsmul_mul A _ _ _).symm))]
  rw [sumFin_comm A (D.rank n) (C.rank n)]
  exact sumFin_congr A (C.rank n) _ _ (fun k => by
    rw [sumFin_zsmul_eq, sumFin_zsmul_eq, hf n i k])

private lemma pullback_retract {C D : RawComplex} (p : RawMap C D) (s : RawMap D C)
    (A : AbGroup) (n : Nat)
    (hsp : ∀ (i k : Fin (C.rank n)),
      sumInt (D.rank n) (fun j => s n i j * p n j k) = if i = k then 1 else 0)
    (α : Fin (C.rank n) → A.G) :
    pullback s A n (pullback p A n α) = α := by
  funext i
  simp only [pullback]
  rw [sumFin_congr A (D.rank n) _
    (fun j => A.sumFin (C.rank n) (fun k => A.zsmul (s n i j * p n j k) (α k)))
    (fun j => by
      rw [← sumFin_zsmul]
      exact sumFin_congr A _ _ _ (fun k => (ab_zsmul_mul A _ _ _).symm))]
  rw [sumFin_comm]
  rw [sumFin_congr A (C.rank n) _ (fun k => if i = k then α k else A.zero) (fun k => by
    rw [sumFin_zsmul_eq, hsp i k]
    split
    · exact ab_zsmul_one_left A (α k)
    · exact ab_zsmul_zero_left A (α k))]
  -- sumFin where only k = i is nonzero
  have hsingle : ∀ (m : Nat) (k : Fin m) (g : Fin m → A.G),
      (∀ j, j ≠ k → g j = A.zero) → A.sumFin m g = g k := by
    intro m
    induction m with
    | zero => intro k; exact Fin.elim0 k
    | succ m ih =>
        intro k g hg
        simp only [AbGroup.sumFin]
        by_cases hk : k.1 = m
        · have hk' : k = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hk
          subst hk'
          have hz : A.sumFin m (fun j => g ⟨j.1, Nat.lt_succ_of_lt j.2⟩) = A.zero := by
            rw [sumFin_congr A m _ (fun _ => A.zero) (fun j => hg _ (fun heq => by
              have := congrArg Fin.val heq; dsimp at this; omega))]
            exact sumFin_zero A m
          rw [hz, A.zero_add]
        · have hklt : k.1 < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.2) hk
          have hlast : g ⟨m, Nat.lt_succ_self m⟩ = A.zero := hg _ (fun heq => by
            have := congrArg Fin.val heq; dsimp at this; omega)
          rw [hlast, ab_add_zero]
          exact ih ⟨k.1, hklt⟩ _ (fun j hj => hg _ (fun heq => hj (Fin.ext (by simpa using congrArg Fin.val heq))))
  rw [hsingle (C.rank n) i _ (fun j hj => by simp [Ne.symm hj])]
  simp

private lemma mu_neg (S : ShortExactZ2) (x : S.Theta.G) : S.mu (S.Theta.neg x) = S.mu x := by
  have h := S.mu_add (S.Theta.neg x) x
  rw [S.Theta.add_left_neg, S.mu_zero] at h
  cases h1 : S.mu (S.Theta.neg x) <;> cases h2 : S.mu x <;> simp [h1, h2] at h ⊢

private lemma mu_nsmul (S : ShortExactZ2) (n : Nat) (x : S.Theta.G) :
    S.mu (S.Theta.nsmul n x) = z2Group.nsmul n (S.mu x) := by
  induction n with
  | zero => exact S.mu_zero
  | succ n ih => simp only [AbGroup.nsmul, S.mu_add, ih]; rfl

private lemma mu_zsmul (S : ShortExactZ2) (k : Int) (x : S.Theta.G) :
    S.mu (S.Theta.zsmul k x) = z2Group.zsmul k (S.mu x) := by
  cases k with
  | ofNat n => exact mu_nsmul S n x
  | negSucc n => simp only [AbGroup.zsmul, mu_neg, mu_nsmul]; rfl

private lemma mu_sumFin (S : ShortExactZ2) (m : Nat) (f : Fin m → S.Theta.G) :
    S.mu (S.Theta.sumFin m f) = z2Group.sumFin m (fun i => S.mu (f i)) := by
  induction m with
  | zero => exact S.mu_zero
  | succ m ih => simp only [AbGroup.sumFin, S.mu_add, ih]; rfl

private lemma mu_evalD (S : ShortExactZ2) (C : RawComplex) (n : Nat) (γ : Fin (C.rank n) → S.Theta.G) :
    (fun i => S.mu (evalD C S.Theta n γ i)) = evalD C z2Group n (fun j => S.mu (γ j)) := by
  funext i
  simp only [evalD, mu_sumFin, mu_zsmul]
  rfl

private lemma mu_pullback (S : ShortExactZ2) {C D : RawComplex} (f : RawMap C D) (n : Nat)
    (γ : Fin (C.rank n) → S.Theta.G) :
    (fun i => S.mu (pullback f S.Theta n γ i)) = pullback f z2Group n (fun j => S.mu (γ j)) := by
  funext i
  simp only [pullback, mu_sumFin, mu_zsmul]
  rfl

private lemma kernel_nsmul (S : ShortExactZ2) (n : Nat) (x : S.Kernel.G) :
    (S.Kernel.nsmul n x).1 = S.Theta.nsmul n x.1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change S.Theta.add (S.Kernel.nsmul n x).1 x.1 = S.Theta.add (S.Theta.nsmul n x.1) x.1
      rw [ih]

private lemma kernel_zsmul (S : ShortExactZ2) (k : Int) (x : S.Kernel.G) :
    (S.Kernel.zsmul k x).1 = S.Theta.zsmul k x.1 := by
  cases k with
  | ofNat n => exact kernel_nsmul S n x
  | negSucc n =>
      change S.Theta.neg (S.Kernel.nsmul (n + 1) x).1 = S.Theta.neg (S.Theta.nsmul (n + 1) x.1)
      rw [kernel_nsmul]

private lemma kernel_sumFin (S : ShortExactZ2) (m : Nat) (f : Fin m → S.Kernel.G) :
    (S.Kernel.sumFin m f).1 = S.Theta.sumFin m (fun i => (f i).1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      change S.Theta.add (S.Kernel.sumFin m (fun j => f ⟨j.1, Nat.lt_succ_of_lt j.2⟩)).1
          (f ⟨m, Nat.lt_succ_self m⟩).1 =
        S.Theta.add (S.Theta.sumFin m (fun j => (f ⟨j.1, Nat.lt_succ_of_lt j.2⟩).1))
          (f ⟨m, Nat.lt_succ_self m⟩).1
      rw [ih]

private lemma kernel_evalD (S : ShortExactZ2) (C : RawComplex) (n : Nat)
    (η : Fin (C.rank n) → S.Kernel.G) :
    (fun i => (evalD C S.Kernel n η i).1) = evalD C S.Theta n (fun j => (η j).1) := by
  funext i
  simp only [evalD, kernel_sumFin, kernel_zsmul]

/-! ### 3. Part 1: Splitting characterization -/

private theorem part1 :
    (∀ S : ShortExactZ2, HasOrderTwoLift S ↔ Splits S) ∧
    ¬ HasOrderTwoLift intMod2SES ∧
    HasOrderTwoLift splitZ2SES := by
  refine ⟨?_, ?_, ?_⟩
  · intro S
    constructor
    · rintro ⟨x, hmu, h2⟩
      refine ⟨fun b => if b then x else S.Theta.zero, rfl, ?_, ?_⟩
      · intro a b
        cases a <;> cases b
        · exact (S.Theta.zero_add S.Theta.zero).symm
        · exact (S.Theta.zero_add x).symm
        · exact (ab_add_zero S.Theta x).symm
        · exact h2.symm
      · intro a
        cases a
        · exact S.mu_zero
        · exact hmu
    · rintro ⟨σ, h0, hadd, hmu⟩
      exact ⟨σ true, hmu true, by rw [← hadd true true]; exact h0⟩
  · rintro ⟨x, hmu, h2⟩
    have hx : ∀ y : Int, y + y = 0 → y = 0 := fun y hy => by omega
    have h0 : x = (0 : Int) := hx x h2
    have hmu' : intMod2SES.mu (0 : Int) = true := h0 ▸ hmu
    exact Bool.noConfusion hmu'
  · exact ⟨(0, true), rfl, rfl⟩

/-! ### 4. Part 2: Exactness and retraction reflection -/

private theorem part2 :
    (∀ (S : ShortExactZ2) (C : RawComplex) (α : Fin (C.rank 4) → Bool),
       IsFreeComplex C → IsCocycle C z2Group 4 α →
       (CohomologyLiftsToTheta S C α ↔ BocksteinVanishes S C α)) ∧
    (∀ (S : ShortExactZ2) (C D : RawComplex) (p : RawMap C D) (s : RawMap D C)
      (α : Fin (C.rank 4) → Bool),
      IsFreeComplex C → IsFreeComplex D → IsRetractionPair p s → IsCocycle C z2Group 4 α →
      ((Cohomologous D z2Group 4 (pullback p z2Group 4 α) (fun _ => false) ↔
          Cohomologous C z2Group 4 α (fun _ => false)) ∧
       (CohomologyLiftsToTheta S D (pullback p z2Group 4 α) ↔
          CohomologyLiftsToTheta S C α))) := by
  constructor
  · intro S C α hC _hα
    constructor
    · rintro ⟨γ, hγ, β, hβ⟩
      rcases S.mu_surj with ⟨x₁, hx₁⟩
      let β' : Fin (C.rank 3) → S.Theta.G :=
        fun j => match β j with | true => x₁ | false => S.Theta.zero
      have hβ'_mu : (fun j => S.mu (β' j)) = β := by
        funext j
        dsimp [β']
        cases β j
        · exact S.mu_zero
        · exact hx₁
      let lift : Fin (C.rank 4) → S.Theta.G := fun i => S.Theta.add (γ i) (evalD C S.Theta 3 β' i)
      refine ⟨lift, ?_, fun _ => S.Kernel.zero, ?_⟩
      · intro i
        dsimp [lift]
        rw [S.mu_add]
        have h1 : S.mu (evalD C S.Theta 3 β' i) = evalD C z2Group 3 β i := by
          have := congrFun (mu_evalD S C 3 β') i
          rw [hβ'_mu] at this
          exact this
        rw [h1, congrFun hβ i]
        change xor (S.mu (γ i)) (xor (S.mu (γ i)) (α i)) = α i
        cases S.mu (γ i) <;> cases α i <;> rfl
      · rw [evalD_add, hγ, evalD_evalD_eq_zero C S.Theta 3 hC β', kernel_evalD]
        change (fun _ => S.Theta.add S.Theta.zero S.Theta.zero) = evalD C S.Theta 4 (fun _ => S.Theta.zero)
        rw [evalD_zero, S.Theta.zero_add]
    · rintro ⟨lift, hlift_mu, η, hη⟩
      let γ : Fin (C.rank 4) → S.Theta.G := fun i => S.Theta.add (lift i) (S.Theta.neg (η i).1)
      refine ⟨γ, ?_, fun _ => z2Group.zero, ?_⟩
      · change evalD C S.Theta 4 (fun i => S.Theta.add (lift i) (S.Theta.neg (η i).1)) = fun _ => S.Theta.zero
        rw [evalD_add, evalD_neg, hη, kernel_evalD]
        funext i
        exact ab_add_right_neg S.Theta _
      · rw [evalD_zero]
        funext i
        dsimp [γ]
        change false = xor (S.mu (S.Theta.add (lift i) (S.Theta.neg (η i).1))) (α i)
        rw [S.mu_add, mu_neg, hlift_mu i, (η i).2]
        cases α i <;> rfl
  · intro S C D p s α _hC _hD ⟨hp, hs, hsp⟩ _hα
    constructor
    · constructor
      · rintro ⟨β, hβ⟩
        refine ⟨pullback s z2Group 3 β, ?_⟩
        rw [← pullback_evalD s z2Group 3 hs β, hβ]
        funext i
        have h1 : (fun j => z2Group.add (pullback p z2Group 4 α j) (z2Group.neg false)) =
            pullback p z2Group 4 α := by
          funext j; cases pullback p z2Group 4 α j <;> rfl
        rw [h1, pullback_retract p s z2Group 4 (hsp 4) α]
        cases α i <;> rfl
      · rintro ⟨β, hβ⟩
        refine ⟨pullback p z2Group 3 β, ?_⟩
        rw [← pullback_evalD p z2Group 3 hp β, hβ]
        funext i
        have h1 : (fun j => z2Group.add (α j) (z2Group.neg false)) = α := by
          funext j; cases α j <;> rfl
        rw [h1]
        cases pullback p z2Group 4 α i <;> rfl
    · constructor
      · rintro ⟨γ, hγ, β, hβ⟩
        refine ⟨pullback s S.Theta 4 γ, ?_, pullback s z2Group 3 β, ?_⟩
        · change evalD C S.Theta 4 (pullback s S.Theta 4 γ) = fun _ => S.Theta.zero
          rw [← pullback_evalD s S.Theta 4 hs γ, hγ, pullback_zero]
        · rw [← pullback_evalD s z2Group 3 hs β, hβ]
          have h1 := pullback_add s z2Group 4 (fun i => (S.mu (γ i) : z2Group.G))
            (fun i => z2Group.neg (pullback p z2Group 4 α i))
          have h2 := pullback_neg s z2Group 4 (pullback p z2Group 4 α)
          have h3 := mu_pullback S s 4 γ
          have h4 := pullback_retract p s z2Group 4 (hsp 4) α
          change pullback s z2Group 4 (fun i => z2Group.add (S.mu (γ i) : z2Group.G)
            (z2Group.neg (pullback p z2Group 4 α i))) = _
          rw [h1, h2, ← h3, h4]
      · rintro ⟨γ, hγ, β, hβ⟩
        refine ⟨pullback p S.Theta 4 γ, ?_, pullback p z2Group 3 β, ?_⟩
        · change evalD D S.Theta 4 (pullback p S.Theta 4 γ) = fun _ => S.Theta.zero
          rw [← pullback_evalD p S.Theta 4 hp γ, hγ, pullback_zero]
        · rw [← pullback_evalD p z2Group 3 hp β, hβ]
          have h1 := pullback_add p z2Group 4 (fun i => (S.mu (γ i) : z2Group.G))
            (fun i => z2Group.neg (α i))
          have h2 := pullback_neg p z2Group 4 α
          have h3 := mu_pullback S p 4 γ
          change pullback p z2Group 4 (fun i => z2Group.add (S.mu (γ i) : z2Group.G)
            (z2Group.neg (α i))) = _
          rw [h1, h2, ← h3]

/-! ### 5. Part 3: Product complexes and retractions -/

private lemma idRawMap_isRetraction (C : RawComplex) :
    IsRetractionPair (idRawMap C) (idRawMap C) := by
  have hid : IsCochainMap (idRawMap C) := by
    intro n i k
    rw [sumInt_single (C.rank (n + 1)) i _ (fun j hj => by simp [idRawMap, Ne.symm hj])]
    rw [sumInt_single (C.rank n) k _ (fun j hj => by simp [idRawMap, hj])]
    simp [idRawMap]
  refine ⟨hid, hid, fun n i k => ?_⟩
  rw [sumInt_single (C.rank n) i _ (fun j hj => by simp [idRawMap, Ne.symm hj])]
  simp [idRawMap]

private lemma compRawMap_isCochainMap {C D E : RawComplex} {g : RawMap D E} {f : RawMap C D}
    (hg : IsCochainMap g) (hf : IsCochainMap f) : IsCochainMap (compRawMap g f) := by
  intro n i k
  simp only [compRawMap]
  rw [sumInt_congr (C.rank (n + 1)) _
    (fun j => sumInt (D.rank (n + 1)) (fun l => g (n + 1) i l * (f (n + 1) l j * C.d n j k)))
    (fun j => by rw [← sumInt_mul_right]; exact sumInt_congr _ _ _ (fun l => Int.mul_assoc _ _ _))]
  rw [sumInt_comm]
  rw [sumInt_congr (D.rank (n + 1)) _
    (fun l => g (n + 1) i l * sumInt (D.rank n) (fun m => D.d n l m * f n m k))
    (fun l => by rw [sumInt_mul_left, hf n l k])]
  rw [sumInt_congr (D.rank (n + 1)) _
    (fun l => sumInt (D.rank n) (fun m => (g (n + 1) i l * D.d n l m) * f n m k))
    (fun l => by rw [← sumInt_mul_left]; exact sumInt_congr _ _ _ (fun m => (Int.mul_assoc _ _ _).symm))]
  rw [sumInt_comm]
  rw [sumInt_congr (D.rank n) _
    (fun m => sumInt (E.rank n) (fun l => (E.d n i l * g n l m) * f n m k))
    (fun m => by
      rw [sumInt_mul_right, hg n i m, ← sumInt_mul_right])]
  rw [sumInt_comm]
  exact sumInt_congr (E.rank n) _ _ (fun l => by
    rw [← sumInt_mul_left]
    exact sumInt_congr _ _ _ (fun m => Int.mul_assoc _ _ _))

private lemma compRawMap_isRetraction {C D E : RawComplex}
    {p₁ : RawMap C D} {s₁ : RawMap D C} {p₂ : RawMap D E} {s₂ : RawMap E D}
    (h1 : IsRetractionPair p₁ s₁) (h2 : IsRetractionPair p₂ s₂) :
    IsRetractionPair (compRawMap p₂ p₁) (compRawMap s₁ s₂) := by
  refine ⟨compRawMap_isCochainMap h2.1 h1.1, compRawMap_isCochainMap h1.2.1 h2.2.1, fun n i k => ?_⟩
  simp only [compRawMap]
  rw [sumInt_congr (E.rank n) _
    (fun j => sumInt (D.rank n) (fun l => s₁ n i l * (s₂ n l j * sumInt (D.rank n) (fun m => p₂ n j m * p₁ n m k))))
    (fun j => by rw [← sumInt_mul_right]; exact sumInt_congr _ _ _ (fun l => Int.mul_assoc _ _ _))]
  rw [sumInt_comm]
  rw [sumInt_congr (D.rank n) _
    (fun l => s₁ n i l * sumInt (D.rank n) (fun m => sumInt (E.rank n) (fun j => s₂ n l j * p₂ n j m) * p₁ n m k))
    (fun l => by
      rw [sumInt_mul_left]
      congr 1
      rw [sumInt_congr (E.rank n) _
        (fun j => sumInt (D.rank n) (fun m => (s₂ n l j * p₂ n j m) * p₁ n m k))
        (fun j => by rw [← sumInt_mul_left]; exact sumInt_congr _ _ _ (fun m => (Int.mul_assoc _ _ _).symm))]
      rw [sumInt_comm]
      exact sumInt_congr _ _ _ (fun m => sumInt_mul_right _ _ _))]
  rw [sumInt_congr (D.rank n) _ (fun l => s₁ n i l * p₁ n l k) (fun l => by
    congr 1
    rw [sumInt_single (D.rank n) l _ (fun m hm => by rw [h2.2.2 n l m]; simp [Ne.symm hm])]
    rw [h2.2.2 n l l]
    simp)]
  exact h1.2.2 n i k

private lemma sumInt_eq_zero_of_forall {m : Nat} {f : Fin m → Int} (h : ∀ j, f j = 0) :
    sumInt m f = 0 := by
  rw [sumInt_congr m f (fun _ => 0) h]
  exact sumInt_zero m

private lemma sumInt_split_right_zero (a b : Nat) (f : Fin (a + b) → Int)
    (h : ∀ j : Fin b, f ⟨a + j.1, Nat.add_lt_add_left j.2 a⟩ = 0) :
    sumInt (a + b) f = sumInt a (fun i => f ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right a b)⟩) := by
  rw [sumInt_split, sumInt_eq_zero_of_forall h, Int.add_zero]

private lemma sumInt_split_left_zero (a b : Nat) (f : Fin (a + b) → Int)
    (h : ∀ i : Fin a, f ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right a b)⟩ = 0) :
    sumInt (a + b) f = sumInt b (fun j => f ⟨a + j.1, Nat.add_lt_add_left j.2 a⟩) := by
  rw [sumInt_split, sumInt_eq_zero_of_forall h, Int.zero_add]

private lemma tensorS1_isFree (C : RawComplex) (hC : IsFreeComplex C) :
    IsFreeComplex (tensorS1 C) := by
  intro n i k
  cases n with
  | zero =>
      simp only [tensorS1]
      rw [sumInt_split (C.rank 1) (C.rank 0)]
      rw [sumInt_eq_zero_of_forall (m := C.rank 0) (fun j => by
        have hnot : ¬ (C.rank 1 + j.1 < C.rank 1) := by omega
        simp [hnot]), Int.add_zero]
      by_cases hi : i.1 < C.rank 2
      · rw [sumInt_congr (C.rank 1) _ (fun j => C.d 1 ⟨i.1, hi⟩ j * C.d 0 j k)
          (fun j => by simp [hi, j.2])]
        exact hC 0 ⟨i.1, hi⟩ k
      · exact sumInt_eq_zero_of_forall (fun j => by simp [hi, j.2])
  | succ n =>
      simp only [tensorS1]
      rw [sumInt_split (C.rank (n + 2)) (C.rank (n + 1))]
      by_cases hi : i.1 < C.rank (n + 3)
      · rw [sumInt_eq_zero_of_forall (m := C.rank (n + 1)) (fun j => by
          have hnot : ¬ (C.rank (n + 2) + j.1 < C.rank (n + 2)) := by omega
          simp [hi, hnot]), Int.add_zero]
        by_cases hk : k.1 < C.rank (n + 1)
        · rw [sumInt_congr (C.rank (n + 2)) _ (fun j => C.d (n + 2) ⟨i.1, hi⟩ j * C.d (n + 1) j ⟨k.1, hk⟩)
            (fun j => by simp [hi, j.2, hk])]
          exact hC (n + 1) ⟨i.1, hi⟩ ⟨k.1, hk⟩
        · exact sumInt_eq_zero_of_forall (fun j => by simp [hi, j.2, hk])
      · rw [sumInt_eq_zero_of_forall (m := C.rank (n + 2)) (fun j => by simp [hi, j.2]), Int.zero_add]
        by_cases hk : k.1 < C.rank (n + 1)
        · exact sumInt_eq_zero_of_forall (fun j => by
            have hnot : ¬ (C.rank (n + 2) + j.1 < C.rank (n + 2)) := by omega
            simp [hi, hnot, hk])
        · rw [sumInt_congr (C.rank (n + 1)) _
            (fun j => C.d (n + 1) ⟨i.1 - C.rank (n + 3), Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi) i.2⟩ j *
              C.d n j ⟨k.1 - C.rank (n + 1), Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hk) k.2⟩)
            (fun j => by
              have hnot : ¬ (C.rank (n + 2) + j.1 < C.rank (n + 2)) := by omega
              simp [hi, hnot, hk])]
          exact hC n _ _

private lemma s1_isRetraction (C : RawComplex) :
    IsRetractionPair (s1ProjMat C) (s1SectMat C) := by
  refine ⟨?_, ?_, ?_⟩
  · -- IsCochainMap (s1ProjMat C)
    intro n i k
    cases n with
    | zero =>
        simp only [tensorS1]
        rw [sumInt_single (C.rank 0) k _ (fun j hj => by
          have : ¬ (j.1 = k.1) := fun h => hj (Fin.ext h)
          simp [s1ProjMat, this])]
        by_cases hi : i.1 < C.rank 1
        · rw [sumInt_single (C.rank 1) ⟨i.1, hi⟩ _ (fun j hj => by
            have : ¬ (i.1 = j.1) := fun h => hj (Fin.ext h.symm)
            simp [s1ProjMat, this])]
          simp [s1ProjMat, hi]
        · rw [sumInt_eq_zero_of_forall (fun j => by simp [s1ProjMat, hi])]
          simp [s1ProjMat, hi]
    | succ n =>
        simp only [tensorS1]
        rw [sumInt_split (C.rank (n + 1)) (C.rank n)]
        rw [sumInt_eq_zero_of_forall (m := C.rank n) (fun j => by
          have hnot : ¬ (C.rank (n + 1) + j.1 < C.rank (n + 1)) := by omega
          simp [s1ProjMat, hnot]), Int.add_zero]
        rw [sumInt_single (C.rank (n + 1)) k _ (fun j hj => by
          have : ¬ (j.1 = k.1) := fun h => hj (Fin.ext h)
          simp [s1ProjMat, this])]
        by_cases hi : i.1 < C.rank (n + 2)
        · rw [sumInt_single (C.rank (n + 2)) ⟨i.1, hi⟩ _ (fun j hj => by
            have : ¬ (i.1 = j.1) := fun h => hj (Fin.ext h.symm)
            simp [s1ProjMat, this])]
          simp [s1ProjMat, hi, k.2]
        · rw [sumInt_eq_zero_of_forall (fun j => by simp [s1ProjMat, hi])]
          simp [s1ProjMat, hi, k.2]
  · -- IsCochainMap (s1SectMat C)
    intro n i k
    cases n with
    | zero =>
        simp only [tensorS1]
        rw [sumInt_split (C.rank 1) (C.rank 0)]
        rw [sumInt_eq_zero_of_forall (m := C.rank 0) (fun j => by
          have hnot : ¬ (C.rank 1 + j.1 < C.rank 1) := by omega
          simp [s1SectMat, hnot]), Int.add_zero]
        rw [sumInt_single (C.rank 1) i _ (fun j hj => by
          have : ¬ (i.1 = j.1) := fun h => hj (Fin.ext h.symm)
          simp [s1SectMat, this])]
        rw [sumInt_single (C.rank 0) k _ (fun j hj => by
          have : ¬ (j.1 = k.1) := fun h => hj (Fin.ext h)
          simp [s1SectMat, this])]
        simp [s1SectMat, i.2]
    | succ n =>
        simp only [tensorS1]
        rw [sumInt_split (C.rank (n + 2)) (C.rank (n + 1))]
        rw [sumInt_eq_zero_of_forall (m := C.rank (n + 1)) (fun j => by
          have hnot : ¬ (C.rank (n + 2) + j.1 < C.rank (n + 2)) := by omega
          simp [s1SectMat, hnot]), Int.add_zero]
        rw [sumInt_single (C.rank (n + 2)) i _ (fun j hj => by
          have : ¬ (i.1 = j.1) := fun h => hj (Fin.ext h.symm)
          simp [s1SectMat, this])]
        by_cases hk : k.1 < C.rank (n + 1)
        · rw [sumInt_single (C.rank (n + 1)) ⟨k.1, hk⟩ _ (fun j hj => by
            have : ¬ (j.1 = k.1) := fun h => hj (Fin.ext h)
            simp [s1SectMat, this])]
          simp [s1SectMat, i.2, hk]
        · rw [sumInt_eq_zero_of_forall (fun j => by simp [s1SectMat, hk])]
          simp [s1SectMat, i.2, hk]
  · -- s ∘ p = id
    intro n i k
    cases n with
    | zero =>
        simp only [tensorS1]
        rw [sumInt_single (C.rank 0) i _ (fun j hj => by
          have : ¬ (i.1 = j.1) := fun h => hj (Fin.ext h.symm)
          simp [s1SectMat, this])]
        by_cases hik : i = k
        · subst hik; simp [s1SectMat, s1ProjMat]
        · have : ¬ (i.1 = k.1) := fun h => hik (Fin.ext h)
          simp [s1SectMat, s1ProjMat, hik, this]
    | succ n =>
        simp only [tensorS1]
        rw [sumInt_split (C.rank (n + 1)) (C.rank n)]
        rw [sumInt_eq_zero_of_forall (m := C.rank n) (fun j => by
          have hnot : ¬ (C.rank (n + 1) + j.1 < C.rank (n + 1)) := by omega
          simp [s1SectMat, hnot]), Int.add_zero]
        rw [sumInt_single (C.rank (n + 1)) i _ (fun j hj => by
          have : ¬ (i.1 = j.1) := fun h => hj (Fin.ext h.symm)
          simp [s1SectMat, this])]
        by_cases hik : i = k
        · subst hik; simp [s1SectMat, s1ProjMat, i.2]
        · have : ¬ (i.1 = k.1) := fun h => hik (Fin.ext h)
          simp [s1SectMat, s1ProjMat, hik, this, i.2]

private lemma altSign_succ_add (n : Nat) : altSign (n + 1) + altSign n = 0 := by
  simp only [altSign]
  by_cases h : n % 2 = 0
  · have h1 : (n + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (n + 1) % 2 = 0 := by omega
    simp [h, h1]

private lemma tensorInterval1_isFree (C : RawComplex) (hC : IsFreeComplex C) :
    IsFreeComplex (tensorInterval1 C) := by
  intro n i k
  cases n with
  | zero =>
      simp only [tensorInterval1]
      by_cases hi0 : i.1 < C.rank 2
      · rw [sumInt_split_right_zero (C.rank 1 + C.rank 1) (C.rank 0) _ (fun j => by
          have hnot : ¬ (C.rank 1 + C.rank 1 + j.1 < C.rank 1) := by omega
          simp [hi0, hnot])]
        rw [sumInt_split_right_zero (C.rank 1) (C.rank 1) _ (fun j => by
          have hnot : ¬ (C.rank 1 + j.1 < C.rank 1) := by omega
          simp [hi0, hnot])]
        by_cases hk0 : k.1 < C.rank 0
        · rw [sumInt_congr (C.rank 1) _ (fun j => C.d 1 ⟨i.1, hi0⟩ j * C.d 0 j ⟨k.1, hk0⟩)
            (fun j => by simp [hi0, j.2, hk0])]
          exact hC 0 ⟨i.1, hi0⟩ ⟨k.1, hk0⟩
        · exact sumInt_eq_zero_of_forall (fun j => by simp [hi0, j.2, hk0])
      · by_cases hi1 : i.1 < C.rank 2 + C.rank 2
        · rw [sumInt_split_right_zero (C.rank 1 + C.rank 1) (C.rank 0) _ (fun j => by
            have hnot1 : ¬ (C.rank 1 + C.rank 1 + j.1 < C.rank 1) := by omega
            have hnot2 : ¬ (C.rank 1 + C.rank 1 + j.1 < C.rank 1 + C.rank 1) := by omega
            simp [hi0, hi1, hnot1, hnot2])]
          rw [sumInt_split_left_zero (C.rank 1) (C.rank 1) _ (fun j => by simp [hi0, hi1, j.2])]
          by_cases hk0 : k.1 < C.rank 0
          · exact sumInt_eq_zero_of_forall (fun j => by
              have hnot1 : ¬ (C.rank 1 + j.1 < C.rank 1) := by omega
              have hlt2 : C.rank 1 + j.1 < C.rank 1 + C.rank 1 := by omega
              simp [hi0, hi1, hnot1, hlt2, hk0])
          · rw [sumInt_congr (C.rank 1) _
              (fun j => C.d 1 ⟨i.1 - C.rank 2, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi0) hi1⟩ j *
                C.d 0 j ⟨k.1 - C.rank 0, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hk0) k.2⟩)
              (fun j => by
                have hnot1 : ¬ (C.rank 1 + j.1 < C.rank 1) := by omega
                have hlt2 : C.rank 1 + j.1 < C.rank 1 + C.rank 1 := by omega
                simp [hi0, hi1, hnot1, hlt2, hk0])]
            exact hC 0 _ _
        · -- 3rd block for i
          have hilt : i.1 - (C.rank 2 + C.rank 2) < C.rank 1 :=
            Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi1) i.2
          let i' : Fin (C.rank 1) := ⟨i.1 - (C.rank 2 + C.rank 2), hilt⟩
          rw [sumInt_split (C.rank 1 + C.rank 1) (C.rank 0)]
          by_cases hk0 : k.1 < C.rank 0
          · rw [sumInt_split_right_zero (C.rank 1) (C.rank 1) _ (fun j => by
              have hnot1 : ¬ (C.rank 1 + j.1 < C.rank 1) := by omega
              have hlt2 : C.rank 1 + j.1 < C.rank 1 + C.rank 1 := by omega
              simp [hi0, hi1, hnot1, hlt2, hk0])]
            rw [sumInt_single (C.rank 1) i' _ (fun j hj => by
              have hne : ¬ (i.1 - (C.rank 2 + C.rank 2) = j.1) := fun h => hj (Fin.ext h.symm)
              simp [hi0, hi1, j.2, hne])]
            rw [sumInt_single (C.rank 0) ⟨k.1, hk0⟩ _ (fun j hj => by
              have hnot1 : ¬ (C.rank 1 + C.rank 1 + j.1 < C.rank 1) := by omega
              have hnot2 : ¬ (C.rank 1 + C.rank 1 + j.1 < C.rank 1 + C.rank 1) := by omega
              have hne : ¬ (j.1 = k.1) := fun h => hj (Fin.ext h)
              simp [hi0, hi1, hnot1, hnot2, hk0, hne])]
            have hnot1 : ¬ (C.rank 1 + C.rank 1 + k.1 < C.rank 1) := by omega
            have hnot2 : ¬ (C.rank 1 + C.rank 1 + k.1 < C.rank 1 + C.rank 1) := by omega
            simp only [hi0, hi1, i'.2, hk0, hnot1, hnot2, ↓reduceDIte, ↓reduceIte,
              Nat.add_sub_cancel_left]
            have hs : -altSign 1 * C.d 0 i' ⟨k.1, hk0⟩ + C.d 0 i' ⟨k.1, hk0⟩ * -altSign 0 =
                -(altSign 1 + altSign 0) * C.d 0 i' ⟨k.1, hk0⟩ := by
              rw [Int.mul_comm (C.d 0 i' ⟨k.1, hk0⟩), ← Int.add_mul, Int.neg_add]
            dsimp [i'] at hs ⊢
            simp only [↓reduceIte]
            rw [hs, altSign_succ_add 0, Int.neg_zero, Int.zero_mul]
          · rw [sumInt_split_left_zero (C.rank 1) (C.rank 1) _ (fun j => by simp [hi0, hi1, j.2, hk0])]
            have hklt : k.1 - C.rank 0 < C.rank 0 := Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hk0) k.2
            let k' : Fin (C.rank 0) := ⟨k.1 - C.rank 0, hklt⟩
            rw [sumInt_single (C.rank 1) i' _ (fun j hj => by
              have hnot1 : ¬ (C.rank 1 + j.1 < C.rank 1) := by omega
              have hlt2 : C.rank 1 + j.1 < C.rank 1 + C.rank 1 := by omega
              have hne : ¬ (i.1 - (C.rank 2 + C.rank 2) = j.1) := fun h => hj (Fin.ext h.symm)
              simp [hi0, hi1, hnot1, hlt2, hne])]
            rw [sumInt_single (C.rank 0) k' _ (fun j hj => by
              have hnot1 : ¬ (C.rank 1 + C.rank 1 + j.1 < C.rank 1) := by omega
              have hnot2 : ¬ (C.rank 1 + C.rank 1 + j.1 < C.rank 1 + C.rank 1) := by omega
              have hne : ¬ (j.1 = k.1 - C.rank 0) := fun h => hj (Fin.ext h)
              simp [hi0, hi1, hnot1, hnot2, hk0, hne])]
            have hnot1a : ¬ (C.rank 1 + i'.1 < C.rank 1) := by omega
            have hlt2a : C.rank 1 + i'.1 < C.rank 1 + C.rank 1 := by omega
            have hnot1b : ¬ (C.rank 1 + C.rank 1 + k'.1 < C.rank 1) := by omega
            have hnot2b : ¬ (C.rank 1 + C.rank 1 + k'.1 < C.rank 1 + C.rank 1) := by omega
            simp only [hi0, hi1, hk0, hnot1a, hlt2a, hnot1b, hnot2b, ↓reduceDIte, ↓reduceIte,
              Nat.add_sub_cancel_left]
            have hs : altSign 1 * C.d 0 i' k' + C.d 0 i' k' * altSign 0 =
                (altSign 1 + altSign 0) * C.d 0 i' k' := by
              rw [Int.mul_comm (C.d 0 i' k'), ← Int.add_mul]
            dsimp [i', k'] at hs ⊢
            simp only [↓reduceIte]
            rw [hs, altSign_succ_add 0, Int.zero_mul]
  | succ n =>
      simp only [tensorInterval1]
      by_cases hi0 : i.1 < C.rank (n + 3)
      · rw [sumInt_split_right_zero (C.rank (n + 2) + C.rank (n + 2)) (C.rank (n + 1)) _ (fun j => by
          have hnot : ¬ (C.rank (n + 2) + C.rank (n + 2) + j.1 < C.rank (n + 2)) := by omega
          simp [hi0, hnot])]
        rw [sumInt_split_right_zero (C.rank (n + 2)) (C.rank (n + 2)) _ (fun j => by
          have hnot : ¬ (C.rank (n + 2) + j.1 < C.rank (n + 2)) := by omega
          simp [hi0, hnot])]
        by_cases hk0 : k.1 < C.rank (n + 1)
        · rw [sumInt_congr (C.rank (n + 2)) _ (fun j => C.d (n + 2) ⟨i.1, hi0⟩ j * C.d (n + 1) j ⟨k.1, hk0⟩)
            (fun j => by simp [hi0, j.2, hk0])]
          exact hC (n + 1) ⟨i.1, hi0⟩ ⟨k.1, hk0⟩
        · exact sumInt_eq_zero_of_forall (fun j => by simp [hi0, j.2, hk0])
      · by_cases hi1 : i.1 < C.rank (n + 3) + C.rank (n + 3)
        · rw [sumInt_split_right_zero (C.rank (n + 2) + C.rank (n + 2)) (C.rank (n + 1)) _ (fun j => by
            have hnot1 : ¬ (C.rank (n + 2) + C.rank (n + 2) + j.1 < C.rank (n + 2)) := by omega
            have hnot2 : ¬ (C.rank (n + 2) + C.rank (n + 2) + j.1 < C.rank (n + 2) + C.rank (n + 2)) := by omega
            simp [hi0, hi1, hnot1, hnot2])]
          rw [sumInt_split_left_zero (C.rank (n + 2)) (C.rank (n + 2)) _ (fun j => by simp [hi0, hi1, j.2])]
          by_cases hk0 : k.1 < C.rank (n + 1)
          · exact sumInt_eq_zero_of_forall (fun j => by
              have hnot1 : ¬ (C.rank (n + 2) + j.1 < C.rank (n + 2)) := by omega
              have hlt2 : C.rank (n + 2) + j.1 < C.rank (n + 2) + C.rank (n + 2) := by omega
              simp [hi0, hi1, hnot1, hlt2, hk0])
          · by_cases hk1 : k.1 < C.rank (n + 1) + C.rank (n + 1)
            · rw [sumInt_congr (C.rank (n + 2)) _
                (fun j => C.d (n + 2) ⟨i.1 - C.rank (n + 3), Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi0) hi1⟩ j *
                  C.d (n + 1) j ⟨k.1 - C.rank (n + 1), Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hk0) hk1⟩)
                (fun j => by
                  have hnot1 : ¬ (C.rank (n + 2) + j.1 < C.rank (n + 2)) := by omega
                  have hlt2 : C.rank (n + 2) + j.1 < C.rank (n + 2) + C.rank (n + 2) := by omega
                  simp [hi0, hi1, hnot1, hlt2, hk0, hk1])]
              exact hC (n + 1) _ _
            · exact sumInt_eq_zero_of_forall (fun j => by
                have hnot1 : ¬ (C.rank (n + 2) + j.1 < C.rank (n + 2)) := by omega
                have hlt2 : C.rank (n + 2) + j.1 < C.rank (n + 2) + C.rank (n + 2) := by omega
                simp [hi0, hi1, hnot1, hlt2, hk0, hk1])
        · -- 3rd block for i
          have hilt : i.1 - (C.rank (n + 3) + C.rank (n + 3)) < C.rank (n + 2) :=
            Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi1) i.2
          let i' : Fin (C.rank (n + 2)) := ⟨i.1 - (C.rank (n + 3) + C.rank (n + 3)), hilt⟩
          rw [sumInt_split (C.rank (n + 2) + C.rank (n + 2)) (C.rank (n + 1))]
          by_cases hk0 : k.1 < C.rank (n + 1)
          · rw [sumInt_split_right_zero (C.rank (n + 2)) (C.rank (n + 2)) _ (fun j => by
              have hnot1 : ¬ (C.rank (n + 2) + j.1 < C.rank (n + 2)) := by omega
              have hlt2 : C.rank (n + 2) + j.1 < C.rank (n + 2) + C.rank (n + 2) := by omega
              simp [hi0, hi1, hnot1, hlt2, hk0])]
            rw [sumInt_single (C.rank (n + 2)) i' _ (fun j hj => by
              have hne : ¬ (i.1 - (C.rank (n + 3) + C.rank (n + 3)) = j.1) := fun h => hj (Fin.ext h.symm)
              simp [hi0, hi1, j.2, hne])]
            rw [sumInt_single (C.rank (n + 1)) ⟨k.1, hk0⟩ _ (fun j hj => by
              have hnot1 : ¬ (C.rank (n + 2) + C.rank (n + 2) + j.1 < C.rank (n + 2)) := by omega
              have hnot2 : ¬ (C.rank (n + 2) + C.rank (n + 2) + j.1 < C.rank (n + 2) + C.rank (n + 2)) := by omega
              have hne : ¬ (j.1 = k.1) := fun h => hj (Fin.ext h)
              simp [hi0, hi1, hnot1, hnot2, hk0, hne])]
            have hnot1 : ¬ (C.rank (n + 2) + C.rank (n + 2) + k.1 < C.rank (n + 2)) := by omega
            have hnot2 : ¬ (C.rank (n + 2) + C.rank (n + 2) + k.1 < C.rank (n + 2) + C.rank (n + 2)) := by omega
            simp only [hi0, hi1, i'.2, hk0, hnot1, hnot2, ↓reduceDIte, ↓reduceIte,
              Nat.add_sub_cancel_left]
            have hs : -altSign (n + 2) * C.d (n + 1) i' ⟨k.1, hk0⟩ +
                C.d (n + 1) i' ⟨k.1, hk0⟩ * -altSign (n + 1) =
                -(altSign (n + 2) + altSign (n + 1)) * C.d (n + 1) i' ⟨k.1, hk0⟩ := by
              rw [Int.mul_comm (C.d (n + 1) i' ⟨k.1, hk0⟩), ← Int.add_mul, Int.neg_add]
            dsimp [i'] at hs ⊢
            simp only [↓reduceIte]
            rw [hs, altSign_succ_add (n + 1), Int.neg_zero, Int.zero_mul]
          · by_cases hk1 : k.1 < C.rank (n + 1) + C.rank (n + 1)
            · rw [sumInt_split_left_zero (C.rank (n + 2)) (C.rank (n + 2)) _ (fun j => by simp [hi0, hi1, j.2, hk0])]
              have hklt : k.1 - C.rank (n + 1) < C.rank (n + 1) :=
                Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hk0) hk1
              let k' : Fin (C.rank (n + 1)) := ⟨k.1 - C.rank (n + 1), hklt⟩
              rw [sumInt_single (C.rank (n + 2)) i' _ (fun j hj => by
                have hnot1 : ¬ (C.rank (n + 2) + j.1 < C.rank (n + 2)) := by omega
                have hlt2 : C.rank (n + 2) + j.1 < C.rank (n + 2) + C.rank (n + 2) := by omega
                have hne : ¬ (i.1 - (C.rank (n + 3) + C.rank (n + 3)) = j.1) := fun h => hj (Fin.ext h.symm)
                simp [hi0, hi1, hnot1, hlt2, hne])]
              rw [sumInt_single (C.rank (n + 1)) k' _ (fun j hj => by
                have hnot1 : ¬ (C.rank (n + 2) + C.rank (n + 2) + j.1 < C.rank (n + 2)) := by omega
                have hnot2 : ¬ (C.rank (n + 2) + C.rank (n + 2) + j.1 < C.rank (n + 2) + C.rank (n + 2)) := by omega
                have hne : ¬ (j.1 = k.1 - C.rank (n + 1)) := fun h => hj (Fin.ext h)
                simp [hi0, hi1, hnot1, hnot2, hk0, hk1, hne])]
              have hnot1a : ¬ (C.rank (n + 2) + i'.1 < C.rank (n + 2)) := by omega
              have hlt2a : C.rank (n + 2) + i'.1 < C.rank (n + 2) + C.rank (n + 2) := by omega
              have hnot1b : ¬ (C.rank (n + 2) + C.rank (n + 2) + k'.1 < C.rank (n + 2)) := by omega
              have hnot2b : ¬ (C.rank (n + 2) + C.rank (n + 2) + k'.1 < C.rank (n + 2) + C.rank (n + 2)) := by omega
              simp only [hi0, hi1, hk0, hk1, hnot1a, hlt2a, hnot1b, hnot2b, ↓reduceDIte, ↓reduceIte,
                Nat.add_sub_cancel_left]
              have hs : altSign (n + 2) * C.d (n + 1) i' k' +
                  C.d (n + 1) i' k' * altSign (n + 1) =
                  (altSign (n + 2) + altSign (n + 1)) * C.d (n + 1) i' k' := by
                rw [Int.mul_comm (C.d (n + 1) i' k'), ← Int.add_mul]
              dsimp [i', k'] at hs ⊢
              simp only [↓reduceIte]
              rw [hs, altSign_succ_add (n + 1), Int.zero_mul]
            · rw [sumInt_split_left_zero (C.rank (n + 2)) (C.rank (n + 2)) _ (fun j => by simp [hi0, hi1, j.2, hk0])]
              rw [sumInt_eq_zero_of_forall (m := C.rank (n + 2)) (fun j => by
                have hnot1 : ¬ (C.rank (n + 2) + j.1 < C.rank (n + 2)) := by omega
                have hlt2 : C.rank (n + 2) + j.1 < C.rank (n + 2) + C.rank (n + 2) := by omega
                simp [hi0, hi1, hnot1, hlt2, hk0, hk1]), Int.zero_add]
              rw [sumInt_congr (C.rank (n + 1)) _
                (fun j => C.d (n + 1) i' j *
                  C.d n j ⟨k.1 - (C.rank (n + 1) + C.rank (n + 1)),
                    Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hk1) k.2⟩)
                (fun j => by
                  have hnot1 : ¬ (C.rank (n + 2) + C.rank (n + 2) + j.1 < C.rank (n + 2)) := by omega
                  have hnot2 : ¬ (C.rank (n + 2) + C.rank (n + 2) + j.1 < C.rank (n + 2) + C.rank (n + 2)) := by omega
                  simp [hi0, hi1, hnot1, hnot2, hk0, hk1, i'])]
              exact hC n i' _

private lemma int1_isRetraction (C : RawComplex) :
    IsRetractionPair (int1ProjMat C) (int1SectMat C) := by
  refine ⟨?_, ?_, ?_⟩
  · -- IsCochainMap (int1ProjMat C)
    intro n i k
    cases n with
    | zero =>
        simp only [tensorInterval1]
        by_cases hi0 : i.1 < C.rank 1
        · rw [sumInt_split_right_zero (C.rank 0) (C.rank 0) _ (fun j => by
            have hnot : ¬ (C.rank 0 + j.1 < C.rank 0) := by omega
            simp [hi0, hnot])]
          rw [sumInt_single (C.rank 1) ⟨i.1, hi0⟩ _ (fun j hj => by
            have hne : ¬ (i.1 = j.1) := fun h => hj (Fin.ext h.symm)
            simp [int1ProjMat, hi0, hne])]
          rw [sumInt_single (C.rank 0) k _ (fun j hj => by
            have hne : ¬ (j.1 = k.1) := fun h => hj (Fin.ext h)
            simp [int1ProjMat, j.2, hne])]
          simp [int1ProjMat, hi0, k.2]
        · by_cases hi1 : i.1 < C.rank 1 + C.rank 1
          · rw [sumInt_split_left_zero (C.rank 0) (C.rank 0) _ (fun j => by simp [hi0, hi1, j.2])]
            have hilt : i.1 - C.rank 1 < C.rank 1 := Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi0) hi1
            rw [sumInt_single (C.rank 1) ⟨i.1 - C.rank 1, hilt⟩ _ (fun j hj => by
              have hne : ¬ (i.1 - C.rank 1 = j.1) := fun h => hj (Fin.ext h.symm)
              simp [int1ProjMat, hi0, hi1, hne])]
            rw [sumInt_single (C.rank 0) k _ (fun j hj => by
              have hnot : ¬ (C.rank 0 + j.1 < C.rank 0) := by omega
              have hne : ¬ (j.1 = k.1) := fun h => hj (Fin.ext h)
              simp [int1ProjMat, hnot, hne])]
            have hnot : ¬ (C.rank 0 + k.1 < C.rank 0) := by omega
            simp [int1ProjMat, hi0, hi1, hnot]
          · rw [sumInt_split (C.rank 0) (C.rank 0)]
            rw [sumInt_eq_zero_of_forall (fun j => by simp [int1ProjMat, hi0, hi1])]
            rw [sumInt_single (C.rank 0) k _ (fun j hj => by
              have hne : ¬ (j.1 = k.1) := fun h => hj (Fin.ext h)
              simp [int1ProjMat, j.2, hne])]
            rw [sumInt_single (C.rank 0) k _ (fun j hj => by
              have hnot : ¬ (C.rank 0 + j.1 < C.rank 0) := by omega
              have hne : ¬ (j.1 = k.1) := fun h => hj (Fin.ext h)
              simp [int1ProjMat, hnot, hne])]
            have hnot : ¬ (C.rank 0 + k.1 < C.rank 0) := by omega
            simp only [int1ProjMat, hi0, hi1, k.2, hnot, ↓reduceDIte, ↓reduceIte,
              Nat.add_sub_cancel_left, Int.mul_one]
            by_cases heq : i.1 - (C.rank 1 + C.rank 1) = k.1
            · simp [heq, altSign]
            · simp [heq]
    | succ n =>
        simp only [tensorInterval1]
        rw [sumInt_split_right_zero (C.rank (n + 1) + C.rank (n + 1)) (C.rank n) _ (fun j => by
          have hnot1 : ¬ (C.rank (n + 1) + C.rank (n + 1) + j.1 < C.rank (n + 1)) := by omega
          have hnot2 : ¬ (C.rank (n + 1) + C.rank (n + 1) + j.1 < C.rank (n + 1) + C.rank (n + 1)) := by omega
          simp [int1ProjMat, hnot1, hnot2])]
        by_cases hi0 : i.1 < C.rank (n + 2)
        · rw [sumInt_split_right_zero (C.rank (n + 1)) (C.rank (n + 1)) _ (fun j => by
            have hnot : ¬ (C.rank (n + 1) + j.1 < C.rank (n + 1)) := by omega
            simp [hi0, hnot])]
          rw [sumInt_single (C.rank (n + 2)) ⟨i.1, hi0⟩ _ (fun j hj => by
            have hne : ¬ (i.1 = j.1) := fun h => hj (Fin.ext h.symm)
            simp [int1ProjMat, hi0, hne])]
          rw [sumInt_single (C.rank (n + 1)) k _ (fun j hj => by
            have hne : ¬ (j.1 = k.1) := fun h => hj (Fin.ext h)
            simp [int1ProjMat, j.2, hne])]
          simp [int1ProjMat, hi0, k.2]
        · by_cases hi1 : i.1 < C.rank (n + 2) + C.rank (n + 2)
          · rw [sumInt_split_left_zero (C.rank (n + 1)) (C.rank (n + 1)) _ (fun j => by simp [hi0, hi1, j.2])]
            have hilt : i.1 - C.rank (n + 2) < C.rank (n + 2) :=
              Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi0) hi1
            rw [sumInt_single (C.rank (n + 2)) ⟨i.1 - C.rank (n + 2), hilt⟩ _ (fun j hj => by
              have hne : ¬ (i.1 - C.rank (n + 2) = j.1) := fun h => hj (Fin.ext h.symm)
              simp [int1ProjMat, hi0, hi1, hne])]
            rw [sumInt_single (C.rank (n + 1)) k _ (fun j hj => by
              have hnot : ¬ (C.rank (n + 1) + j.1 < C.rank (n + 1)) := by omega
              have hlt : C.rank (n + 1) + j.1 < C.rank (n + 1) + C.rank (n + 1) := by omega
              have hne : ¬ (j.1 = k.1) := fun h => hj (Fin.ext h)
              simp [int1ProjMat, hnot, hlt, hne])]
            have hnot : ¬ (C.rank (n + 1) + k.1 < C.rank (n + 1)) := by omega
            have hlt : C.rank (n + 1) + k.1 < C.rank (n + 1) + C.rank (n + 1) := by omega
            simp [int1ProjMat, hi0, hi1, hnot, hlt]
          · rw [sumInt_split (C.rank (n + 1)) (C.rank (n + 1))]
            rw [sumInt_eq_zero_of_forall (fun j => by simp [int1ProjMat, hi0, hi1])]
            rw [sumInt_single (C.rank (n + 1)) k _ (fun j hj => by
              have hne : ¬ (j.1 = k.1) := fun h => hj (Fin.ext h)
              simp [int1ProjMat, j.2, hne])]
            rw [sumInt_single (C.rank (n + 1)) k _ (fun j hj => by
              have hnot : ¬ (C.rank (n + 1) + j.1 < C.rank (n + 1)) := by omega
              have hlt : C.rank (n + 1) + j.1 < C.rank (n + 1) + C.rank (n + 1) := by omega
              have hne : ¬ (j.1 = k.1) := fun h => hj (Fin.ext h)
              simp [int1ProjMat, hnot, hlt, hne])]
            have hnot : ¬ (C.rank (n + 1) + k.1 < C.rank (n + 1)) := by omega
            have hlt : C.rank (n + 1) + k.1 < C.rank (n + 1) + C.rank (n + 1) := by omega
            simp only [int1ProjMat, hi0, hi1, k.2, hnot, hlt, ↓reduceDIte, ↓reduceIte,
              Nat.add_sub_cancel_left, Int.mul_one]
            by_cases heq : i.1 - (C.rank (n + 2) + C.rank (n + 2)) = k.1
            · simp [heq, Int.add_left_neg]
            · simp [heq]
  · -- IsCochainMap (int1SectMat C)
    intro n i k
    cases n with
    | zero =>
        simp only [tensorInterval1]
        rw [sumInt_split_right_zero (C.rank 1 + C.rank 1) (C.rank 0) _ (fun j => by
          have hnot : ¬ (C.rank 1 + C.rank 1 + j.1 < C.rank 1) := by omega
          simp [int1SectMat, hnot])]
        rw [sumInt_split_right_zero (C.rank 1) (C.rank 1) _ (fun j => by
          have hnot : ¬ (C.rank 1 + j.1 < C.rank 1) := by omega
          simp [int1SectMat, hnot])]
        rw [sumInt_single (C.rank 1) i _ (fun j hj => by
          have hne : ¬ (i.1 = j.1) := fun h => hj (Fin.ext h.symm)
          simp [int1SectMat, hne])]
        by_cases hk0 : k.1 < C.rank 0
        · rw [sumInt_single (C.rank 0) ⟨k.1, hk0⟩ _ (fun j hj => by
            have hne : ¬ (j.1 = k.1) := fun h => hj (Fin.ext h)
            simp [int1SectMat, hne])]
          simp [int1SectMat, i.2, hk0]
        · rw [sumInt_eq_zero_of_forall (fun j => by simp [int1SectMat, hk0])]
          simp [int1SectMat, i.2, hk0]
    | succ n =>
        simp only [tensorInterval1]
        rw [sumInt_split_right_zero (C.rank (n + 2) + C.rank (n + 2)) (C.rank (n + 1)) _ (fun j => by
          have hnot : ¬ (C.rank (n + 2) + C.rank (n + 2) + j.1 < C.rank (n + 2)) := by omega
          simp [int1SectMat, hnot])]
        rw [sumInt_split_right_zero (C.rank (n + 2)) (C.rank (n + 2)) _ (fun j => by
          have hnot : ¬ (C.rank (n + 2) + j.1 < C.rank (n + 2)) := by omega
          simp [int1SectMat, hnot])]
        rw [sumInt_single (C.rank (n + 2)) i _ (fun j hj => by
          have hne : ¬ (i.1 = j.1) := fun h => hj (Fin.ext h.symm)
          simp [int1SectMat, hne])]
        by_cases hk0 : k.1 < C.rank (n + 1)
        · rw [sumInt_single (C.rank (n + 1)) ⟨k.1, hk0⟩ _ (fun j hj => by
            have hne : ¬ (j.1 = k.1) := fun h => hj (Fin.ext h)
            simp [int1SectMat, hne])]
          simp [int1SectMat, i.2, hk0]
        · rw [sumInt_eq_zero_of_forall (fun j => by simp [int1SectMat, hk0])]
          simp [int1SectMat, i.2, hk0]
  · -- s ∘ p = id
    intro n i k
    cases n with
    | zero =>
        simp only [tensorInterval1]
        rw [sumInt_split_right_zero (C.rank 0) (C.rank 0) _ (fun j => by
          have hnot : ¬ (C.rank 0 + j.1 < C.rank 0) := by omega
          simp [int1SectMat, hnot])]
        rw [sumInt_single (C.rank 0) i _ (fun j hj => by
          have hne : ¬ (i.1 = j.1) := fun h => hj (Fin.ext h.symm)
          simp [int1SectMat, hne])]
        by_cases hik : i = k
        · subst hik; simp [int1SectMat, int1ProjMat, i.2]
        · have hne : ¬ (i.1 = k.1) := fun h => hik (Fin.ext h)
          simp [int1SectMat, int1ProjMat, hik, hne, i.2]
    | succ n =>
        simp only [tensorInterval1]
        rw [sumInt_split_right_zero (C.rank (n + 1) + C.rank (n + 1)) (C.rank n) _ (fun j => by
          have hnot : ¬ (C.rank (n + 1) + C.rank (n + 1) + j.1 < C.rank (n + 1)) := by omega
          simp [int1SectMat, hnot])]
        rw [sumInt_split_right_zero (C.rank (n + 1)) (C.rank (n + 1)) _ (fun j => by
          have hnot : ¬ (C.rank (n + 1) + j.1 < C.rank (n + 1)) := by omega
          simp [int1SectMat, hnot])]
        rw [sumInt_single (C.rank (n + 1)) i _ (fun j hj => by
          have hne : ¬ (i.1 = j.1) := fun h => hj (Fin.ext h.symm)
          simp [int1SectMat, hne])]
        by_cases hik : i = k
        · subst hik; simp [int1SectMat, int1ProjMat, i.2]
        · have hne : ¬ (i.1 = k.1) := fun h => hik (Fin.ext h)
          simp [int1SectMat, int1ProjMat, hik, hne, i.2]

private theorem part3 (C : RawComplex) (k : Nat) (hC : IsFreeComplex C) :
    IsFreeComplex (tensorTorus C k) ∧
    IsRetractionPair (torusProjMat C k) (torusSectMat C k) ∧
    IsFreeComplex (tensorInterval C k) ∧
    IsRetractionPair (intervalProjMat C k) (intervalSectMat C k) ∧
    IsFreeComplex (tensorEuclid C k) ∧
    IsRetractionPair (euclidProjMat C k) (euclidSectMat C k) := by
  have htorus : IsFreeComplex (tensorTorus C k) ∧
      IsRetractionPair (torusProjMat C k) (torusSectMat C k) := by
    induction k with
    | zero => exact ⟨hC, idRawMap_isRetraction C⟩
    | succ k ih =>
        exact ⟨tensorS1_isFree _ ih.1, compRawMap_isRetraction ih.2 (s1_isRetraction _)⟩
  have hint : IsFreeComplex (tensorInterval C k) ∧
      IsRetractionPair (intervalProjMat C k) (intervalSectMat C k) := by
    clear htorus
    induction k with
    | zero => exact ⟨hC, idRawMap_isRetraction C⟩
    | succ k ih =>
        exact ⟨tensorInterval1_isFree _ ih.1, compRawMap_isRetraction ih.2 (int1_isRetraction _)⟩
  exact ⟨htorus.1, htorus.2, hint.1, hint.2, hC, idRawMap_isRetraction C⟩

/-! ### 6. Part 4: Manolescu 5-manifold complex -/

private theorem part4 :
    IsFreeComplex manolescuComplex ∧
    IsCocycle manolescuComplex z2Group 4 delta5 ∧
    ¬ Cohomologous manolescuComplex z2Group 4 delta5 (fun _ => false) ∧
    (∀ S : ShortExactZ2, CohomologyLiftsToTheta S manolescuComplex delta5 ↔ HasOrderTwoLift S) ∧
    (∀ (S : ShortExactZ2) (k : Nat), ¬ HasOrderTwoLift S →
      ¬ CohomologyLiftsToTheta S (tensorTorus manolescuComplex k)
          (pullback (torusProjMat manolescuComplex k) z2Group 4 delta5) ∧
      ¬ CohomologyLiftsToTheta S (tensorInterval manolescuComplex k)
          (pullback (intervalProjMat manolescuComplex k) z2Group 4 delta5) ∧
      ¬ CohomologyLiftsToTheta S (tensorEuclid manolescuComplex k)
          (pullback (euclidProjMat manolescuComplex k) z2Group 4 delta5)) := by
  have hfree : IsFreeComplex manolescuComplex := by
    intro n i k
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 =>
      first | exact Fin.elim0 i | exact Fin.elim0 k
  have hcoc : IsCocycle manolescuComplex z2Group 4 delta5 := by
    funext i
    rfl
  have hncoh : ¬ Cohomologous manolescuComplex z2Group 4 delta5 (fun _ => false) := by
    rintro ⟨β, hβ⟩
    have h0 := congrFun hβ ⟨0, Nat.zero_lt_one⟩
    exact Bool.noConfusion h0
  have hlifts : ∀ S : ShortExactZ2,
      CohomologyLiftsToTheta S manolescuComplex delta5 ↔ HasOrderTwoLift S := by
    intro S
    constructor
    · rintro ⟨γ, hγ, β, hβ⟩
      refine ⟨γ ⟨0, Nat.zero_lt_one⟩, ?_, ?_⟩
      · have h0 := congrFun hβ ⟨0, Nat.zero_lt_one⟩
        change false = xor (S.mu (γ ⟨0, Nat.zero_lt_one⟩)) true at h0
        cases hmu : S.mu (γ ⟨0, Nat.zero_lt_one⟩)
        · rw [hmu] at h0; cases h0
        · rfl
      · have h0 := congrFun hγ ⟨0, Nat.zero_lt_one⟩
        change S.Theta.add S.Theta.zero (S.Theta.add (S.Theta.add S.Theta.zero (γ ⟨0, Nat.zero_lt_one⟩))
          (γ ⟨0, Nat.zero_lt_one⟩)) = S.Theta.zero at h0
        rw [S.Theta.zero_add, S.Theta.zero_add] at h0
        exact h0
    · rintro ⟨x, hmu, h2⟩
      refine ⟨fun _ => x, ?_, fun j => Fin.elim0 j, ?_⟩
      · funext i
        change S.Theta.add S.Theta.zero (S.Theta.add (S.Theta.add S.Theta.zero x) x) = S.Theta.zero
        rw [S.Theta.zero_add, S.Theta.zero_add, h2]
      · funext i
        change false = xor (S.mu x) true
        rw [hmu]; rfl
  refine ⟨hfree, hcoc, hncoh, hlifts, fun S k hno => ?_⟩
  have hp3 := part3 manolescuComplex k hfree
  have hno_base : ¬ CohomologyLiftsToTheta S manolescuComplex delta5 :=
    fun h => hno ((hlifts S).mp h)
  have ht := (part2.2 S manolescuComplex (tensorTorus manolescuComplex k)
    (torusProjMat manolescuComplex k) (torusSectMat manolescuComplex k) delta5
    hfree hp3.1 hp3.2.1 hcoc).2
  have hi := (part2.2 S manolescuComplex (tensorInterval manolescuComplex k)
    (intervalProjMat manolescuComplex k) (intervalSectMat manolescuComplex k) delta5
    hfree hp3.2.2.1 hp3.2.2.2.1 hcoc).2
  have he := (part2.2 S manolescuComplex (tensorEuclid manolescuComplex k)
    (euclidProjMat manolescuComplex k) (euclidSectMat manolescuComplex k) delta5
    hfree hp3.2.2.2.2.1 hp3.2.2.2.2.2 hcoc).2
  exact ⟨fun h => hno_base (ht.mp h), fun h => hno_base (hi.mp h), fun h => hno_base (he.mp h)⟩

/-! ### 7. Part 5: Freedman's `E_8` 4-manifold complex -/

private theorem part5 :
    IsFreeComplex e8Complex ∧
    IsCocycle e8Complex z2Group 4 delta4 ∧
    ¬ Cohomologous e8Complex z2Group 4 delta4 (fun _ => false) ∧
    (∀ (S : ShortExactZ2) (k : Nat), k ≥ 1 →
      4 + k ≥ 5 ∧
      ¬ Cohomologous (tensorTorus e8Complex k) z2Group 4
          (pullback (torusProjMat e8Complex k) z2Group 4 delta4) (fun _ => false) ∧
      CohomologyLiftsToTheta S (tensorTorus e8Complex k)
        (pullback (torusProjMat e8Complex k) z2Group 4 delta4) ∧
      ¬ Cohomologous (tensorInterval e8Complex k) z2Group 4
          (pullback (intervalProjMat e8Complex k) z2Group 4 delta4) (fun _ => false) ∧
      CohomologyLiftsToTheta S (tensorInterval e8Complex k)
        (pullback (intervalProjMat e8Complex k) z2Group 4 delta4) ∧
      ¬ Cohomologous (tensorEuclid e8Complex k) z2Group 4
          (pullback (euclidProjMat e8Complex k) z2Group 4 delta4) (fun _ => false) ∧
      CohomologyLiftsToTheta S (tensorEuclid e8Complex k)
        (pullback (euclidProjMat e8Complex k) z2Group 4 delta4)) := by
  have hfree : IsFreeComplex e8Complex := by
    intro n i k
    simp only [e8Complex, Int.mul_zero]
    exact sumInt_zero _
  have hcoc : IsCocycle e8Complex z2Group 4 delta4 := by
    funext i
    exact Fin.elim0 i
  have hncoh : ¬ Cohomologous e8Complex z2Group 4 delta4 (fun _ => false) := by
    rintro ⟨β, hβ⟩
    have h0 := congrFun hβ ⟨0, Nat.zero_lt_one⟩
    exact Bool.noConfusion h0
  have hlifts : ∀ S : ShortExactZ2, CohomologyLiftsToTheta S e8Complex delta4 := by
    intro S
    rcases S.mu_surj with ⟨x, hmu⟩
    refine ⟨fun _ => x, funext (fun i => Fin.elim0 i), fun j => Fin.elim0 j, ?_⟩
    funext i
    change false = xor (S.mu x) true
    rw [hmu]; rfl
  refine ⟨hfree, hcoc, hncoh, fun S k hk => ?_⟩
  have hp3 := part3 e8Complex k hfree
  have ht := part2.2 S e8Complex (tensorTorus e8Complex k)
    (torusProjMat e8Complex k) (torusSectMat e8Complex k) delta4
    hfree hp3.1 hp3.2.1 hcoc
  have hi := part2.2 S e8Complex (tensorInterval e8Complex k)
    (intervalProjMat e8Complex k) (intervalSectMat e8Complex k) delta4
    hfree hp3.2.2.1 hp3.2.2.2.1 hcoc
  have he := part2.2 S e8Complex (tensorEuclid e8Complex k)
    (euclidProjMat e8Complex k) (euclidSectMat e8Complex k) delta4
    hfree hp3.2.2.2.2.1 hp3.2.2.2.2.2 hcoc
  exact ⟨by omega,
    fun h => hncoh (ht.1.mp h), ht.2.mpr (hlifts S),
    fun h => hncoh (hi.1.mp h), hi.2.mpr (hlifts S),
    fun h => hncoh (he.1.mp h), he.2.mpr (hlifts S)⟩

end OMA_mo_385189_Proof

theorem OMA.solution : type_of% @OMA.S_mo_385189.main :=
  ⟨OMA_mo_385189_Proof.part1,
   OMA_mo_385189_Proof.part2,
   OMA_mo_385189_Proof.part3,
   OMA_mo_385189_Proof.part4,
   OMA_mo_385189_Proof.part5⟩
