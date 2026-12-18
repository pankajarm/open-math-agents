import OMAStatements.S_mo_194924

namespace OMA.S_mo_194924_Proof

open OMA.S_mo_194924

private lemma part1 (p1 p2 p3 q1 q2 q3 : Int) :
    hirzebruchL1 (p1 + q1) = hirzebruchL1 p1 + hirzebruchL1 q1 ∧
    hirzebruchL2 (p1 + q1) (p2 + p1 * q1 + q2) =
      hirzebruchL2 p1 p2 + 5 * hirzebruchL1 p1 * hirzebruchL1 q1 + hirzebruchL2 q1 q2 ∧
    hirzebruchL3 (p1 + q1) (p2 + p1 * q1 + q2) (p3 + p2 * q1 + p1 * q2 + q3) =
      hirzebruchL3 p1 p2 p3 + 7 * hirzebruchL2 p1 p2 * hirzebruchL1 q1 +
      7 * hirzebruchL1 p1 * hirzebruchL2 q1 q2 + hirzebruchL3 q1 q2 q3 := by
  unfold hirzebruchL1 hirzebruchL2 hirzebruchL3
  refine ⟨by grind, by grind, by grind⟩

private lemma posCount_append (xs ys : List Int) :
    posCount (xs ++ ys) = posCount xs + posCount ys := by
  induction xs with
  | nil => simp [posCount]
  | cons x xs ih =>
    simp [posCount, ih]
    omega

private lemma negCount_append (xs ys : List Int) :
    negCount (xs ++ ys) = negCount xs + negCount ys := by
  induction xs with
  | nil => simp [negCount]
  | cons x xs ih =>
    simp [negCount, ih]
    omega

private lemma signature_append (xs ys : List Int) :
    signature (xs ++ ys) = signature xs + signature ys := by
  unfold signature
  rw [posCount_append, negCount_append]
  omega

private lemma posCount_negForm (xs : List Int) :
    posCount (negForm xs) = negCount xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [negForm, posCount, negCount]
    exact ih

private lemma negCount_negForm (xs : List Int) :
    negCount (negForm xs) = posCount xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [negForm, posCount, negCount]
    exact ih

private lemma signature_negForm_pair (xs : List Int) :
    signature (xs ++ negForm xs) = 0 := by
  rw [signature_append]
  unfold signature
  rw [posCount_negForm, negCount_negForm]
  omega

private lemma signature_scale (x : Int) (ys : List Int) :
    signature (ys.map (fun y => x * y)) =
      (if 0 < x then (1 : Int) else if x < 0 then -1 else 0) * signature ys := by
  induction ys with
  | nil =>
    simp [signature, posCount, negCount]
  | cons y ys ih =>
    have hcons : signature ((x * y) :: ys.map (fun y => x * y)) =
        (if 0 < x * y then (1 : Int) else 0) - (if x * y < 0 then (1 : Int) else 0) +
        signature (ys.map (fun y => x * y)) := by
      simp only [signature, posCount, negCount]
      split <;> split <;> omega
    have hcons_y : signature (y :: ys) =
        (if 0 < y then (1 : Int) else 0) - (if y < 0 then (1 : Int) else 0) + signature ys := by
      simp only [signature, posCount, negCount]
      split <;> split <;> omega
    simp only [List.map_cons]
    rw [hcons, hcons_y, ih]
    by_cases hxpos : 0 < x
    · rw [if_pos hxpos]
      have h1 : (0 < x * y) ↔ (0 < y) := by
        constructor
        · intro h
          by_cases hy : 0 < y
          · exact hy
          · have := Int.mul_nonneg (by omega : 0 ≤ x) (by omega : 0 ≤ -y)
            grind
        · intro h; exact Int.mul_pos hxpos h
      have h2 : (x * y < 0) ↔ (y < 0) := by
        constructor
        · intro h
          by_cases hy : y < 0
          · exact hy
          · have := Int.mul_nonneg (by omega : 0 ≤ x) (by omega : 0 ≤ y)
            omega
        · intro h; have := Int.mul_pos hxpos (by omega : 0 < -y); grind
      simp only [h1, h2]
      grind
    · rw [if_neg hxpos]
      by_cases hxneg : x < 0
      · rw [if_pos hxneg]
        have h1 : (0 < x * y) ↔ (y < 0) := by
          constructor
          · intro h
            by_cases hy : y < 0
            · exact hy
            · have := Int.mul_nonneg (by omega : 0 ≤ -x) (by omega : 0 ≤ y)
              grind
          · intro h; have := Int.mul_pos (by omega : 0 < -x) (by omega : 0 < -y); grind
        have h2 : (x * y < 0) ↔ (0 < y) := by
          constructor
          · intro h
            by_cases hy : 0 < y
            · exact hy
            · have := Int.mul_nonneg (by omega : 0 ≤ -x) (by omega : 0 ≤ -y)
              grind
          · intro h; have := Int.mul_pos (by omega : 0 < -x) h; grind
        simp only [h1, h2]
        grind
      · rw [if_neg hxneg]
        have hx0 : x = 0 := by omega
        subst hx0
        simp

private lemma signature_tensorForm (xs ys : List Int) :
    signature (tensorForm xs ys) = signature xs * signature ys := by
  induction xs with
  | nil =>
    simp [tensorForm, signature, posCount, negCount]
  | cons x xs ih =>
    unfold tensorForm
    rw [signature_append, signature_scale, ih]
    have hcons : signature (x :: xs) =
        (if 0 < x then (1 : Int) else if x < 0 then -1 else 0) + signature xs := by
      simp only [signature, posCount, negCount]
      split <;> split <;> omega
    rw [hcons]
    grind

private lemma part2 (xs ys : List Int) :
    signature (xs ++ ys) = signature xs + signature ys ∧
    signature (xs ++ negForm xs) = 0 ∧
    signature (tensorForm xs ys) = signature xs * signature ys :=
  ⟨signature_append xs ys, signature_negForm_pair xs, signature_tensorForm xs ys⟩

private lemma sumFin_congr {n : Nat} (F G : Fin n → Int) (h : ∀ i, F i = G i) :
    sumFin F = sumFin G := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold sumFin
    rw [ih _ _ (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨n, Nat.lt_succ_self n⟩]

private lemma sumFin_zero {n : Nat} (F : Fin n → Int) (h : ∀ i, F i = 0) :
    sumFin F = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold sumFin
    rw [ih _ (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨n, Nat.lt_succ_self n⟩]
    rfl

private lemma sumFin_delta {n : Nat} (i : Fin n) (F : Fin n → Int) :
    sumFin (fun k => if k = i then F k else 0) = F i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    unfold sumFin
    dsimp only
    by_cases hi : i.val < n
    · have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ i := by
        intro h; have h1 : n = i.val := congrArg Fin.val h; omega
      rw [if_neg hne, Int.add_zero]
      let i' : Fin n := ⟨i.val, hi⟩
      have hcongr :
          sumFin (fun k : Fin n => if (⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ : Fin (n + 1)) = i then
            F ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ else 0) =
          sumFin (fun k : Fin n => if k = i' then F ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ else 0) := by
        apply sumFin_congr
        intro k
        by_cases hk : k = i'
        · subst hk; rw [if_pos rfl, if_pos (Fin.ext rfl)]
        · have hne' : (⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ : Fin (n + 1)) ≠ i := by
            intro h; apply hk; have h1 : k.val = i.val := congrArg Fin.val h; exact Fin.ext h1
          rw [if_neg hk, if_neg hne']
      rw [hcongr, ih i']
    · have heq : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = i :=
        Fin.ext (show n = i.val by omega)
      rw [if_pos heq]
      have hz : sumFin (fun k : Fin n =>
          if (⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ : Fin (n + 1)) = i then
            F ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ else 0) = 0 := by
        apply sumFin_zero
        intro k
        have hne : (⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ : Fin (n + 1)) ≠ i := by
          intro h; have h1 : k.val = i.val := congrArg Fin.val h; omega
        rw [if_neg hne]
      rw [hz, Int.zero_add, heq]

private lemma sumFin_mul_left {n : Nat} (c : Int) (F : Fin n → Int) :
    sumFin (fun i => c * F i) = c * sumFin F := by
  induction n with
  | zero =>
    unfold sumFin
    omega
  | succ n ih =>
    unfold sumFin
    rw [ih]
    grind

private lemma sumFin_mul_right {n : Nat} (F : Fin n → Int) (c : Int) :
    sumFin (fun i => F i * c) = sumFin F * c := by
  induction n with
  | zero =>
    unfold sumFin
    omega
  | succ n ih =>
    unfold sumFin
    rw [ih]
    grind

private lemma kroneckerProd_basis {m n : Nat} (c : Fin m → Fin n → Int) (i : Fin m) (j : Fin n) :
    kroneckerProd c (fun k => if k = i then 1 else 0) (fun l => if l = j then 1 else 0) = c i j := by
  unfold kroneckerProd
  have hinner : ∀ k : Fin m,
      sumFin (fun l => c k l * ((if k = i then (1 : Int) else 0) * (if l = j then 1 else 0))) =
      if k = i then c k j else 0 := by
    intro k
    by_cases hk : k = i
    · simp only [if_pos hk]
      have h1 : sumFin (fun l => c k l * ((1 : Int) * (if l = j then 1 else 0))) =
          sumFin (fun l => if l = j then c k l else 0) := by
        apply sumFin_congr
        intro l
        by_cases hl : l = j
        · rw [if_pos hl]; omega
        · rw [if_neg hl]; omega
      rw [h1, sumFin_delta j]
    · simp only [if_neg hk]
      apply sumFin_zero
      intro l
      omega
  rw [sumFin_congr _ _ hinner, sumFin_delta i]

private lemma part3 (m n : Nat) (c1 c2 : Fin m → Fin n → Int)
    (h : ∀ (a : Fin m → Int) (b : Fin n → Int), kroneckerProd c1 a b = kroneckerProd c2 a b)
    (i : Fin m) (j : Fin n) : c1 i j = c2 i j := by
  have h1 := h (fun k => if k = i then 1 else 0) (fun l => if l = j then 1 else 0)
  rw [kroneckerProd_basis, kroneckerProd_basis] at h1
  exact h1

private lemma part4 (m n : Nat) (lM : Fin m → Int) (lN : Fin n → Int) (lMN : Fin m → Fin n → Int)
    (formM : Fin m → List Int) (formN : Fin n → List Int) (offDiag : Fin m → Fin n → List Int)
    (hM : ∀ i : Fin m, lM i = signature (formM i))
    (hN : ∀ j : Fin n, lN j = signature (formN j))
    (hMN : ∀ (i : Fin m) (j : Fin n),
      lMN i j = signature (tensorForm (formM i) (formN j) ++ (offDiag i j ++ negForm (offDiag i j)))) :
    (∀ (a : Fin m → Int) (b : Fin n → Int),
      kroneckerProd lMN a b = kronecker lM a * kronecker lN b) ∧
    (∀ (i : Fin m) (j : Fin n), lMN i j = crossProd lM lN i j) := by
  have hpt : ∀ (i : Fin m) (j : Fin n), lMN i j = crossProd lM lN i j := by
    intro i j
    rw [hMN i j, signature_append, signature_tensorForm, signature_negForm_pair, Int.add_zero,
      ← hM i, ← hN j]
    rfl
  refine ⟨fun a b => ?_, hpt⟩
  unfold kroneckerProd kronecker
  have h1 : ∀ i : Fin m,
      sumFin (fun j => lMN i j * (a i * b j)) = (lM i * a i) * sumFin (fun j => lN j * b j) := by
    intro i
    have h2 : sumFin (fun j => lMN i j * (a i * b j)) =
        sumFin (fun j => (lM i * a i) * (lN j * b j)) := by
      apply sumFin_congr
      intro j
      rw [hpt i j]
      unfold crossProd
      grind
    rw [h2, sumFin_mul_left]
  rw [sumFin_congr _ _ h1, sumFin_mul_right]

end OMA.S_mo_194924_Proof

theorem OMA.solution : type_of% @OMA.S_mo_194924.main :=
  ⟨OMA.S_mo_194924_Proof.part1, OMA.S_mo_194924_Proof.part2,
   OMA.S_mo_194924_Proof.part3, OMA.S_mo_194924_Proof.part4⟩
