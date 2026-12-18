import OMAStatements.S_mo_404857

namespace OMA.P_mo_404857

open OMA.S_mo_404857

-- ============================================================================
-- Part 1: Lexicographic Order and Coprime Monomials
-- ============================================================================

private lemma lexLt_irrefl {n : Nat} (a : Monom n) : ¬ lexLt a a := by
  rintro ⟨i, hi, _⟩
  omega

private lemma lexLt_trans {n : Nat} {a b c : Monom n} (hab : lexLt a b) (hbc : lexLt b c) :
    lexLt a c := by
  rcases hab with ⟨i, hi, hia⟩
  rcases hbc with ⟨j, hj, hjb⟩
  by_cases hij : i.val < j.val
  · refine ⟨i, ?_, ?_⟩
    · rw [← hjb i hij]; exact hi
    · intro k hk
      rw [hia k hk, hjb k (by omega)]
  · by_cases hji : j.val < i.val
    · refine ⟨j, ?_, ?_⟩
      · rw [hia j hji]; exact hj
      · intro k hk
        rw [hia k (by omega), hjb k hk]
    · have heq : i = j := Fin.ext (by omega)
      subst heq
      refine ⟨i, by omega, ?_⟩
      intro k hk
      rw [hia k hk, hjb k hk]

private lemma exists_least_ne {n : Nat} (a b : Monom n) :
    ∀ m : Nat, m ≤ n →
      (∀ j : Fin n, j.val < m → a j = b j) ∨
      (∃ i : Fin n, i.val < m ∧ a i ≠ b i ∧ ∀ j : Fin n, j.val < i.val → a j = b j) := by
  intro m
  induction m with
  | zero =>
    intro _
    left; intro j hj; omega
  | succ m ih =>
    intro hm
    rcases ih (by omega) with hall | hex
    · by_cases h : a ⟨m, hm⟩ = b ⟨m, hm⟩
      · left
        intro j hj
        by_cases hjm : j.val < m
        · exact hall j hjm
        · have : j = ⟨m, hm⟩ := Fin.ext (by dsimp only; omega)
          rw [this]; exact h
      · right
        exact ⟨⟨m, hm⟩, by dsimp only; omega, h, hall⟩
    · right
      rcases hex with ⟨i, hi, hne, hleast⟩
      exact ⟨i, by omega, hne, hleast⟩

private lemma lexLt_trichotomy {n : Nat} (a b : Monom n) :
    lexLt a b ∨ a = b ∨ lexLt b a := by
  rcases exists_least_ne a b n (Nat.le_refl n) with hall | ⟨i, _, hne, hleast⟩
  · right; left
    funext j
    exact hall j j.isLt
  · by_cases hlt : a i < b i
    · left; exact ⟨i, hlt, hleast⟩
    · right; right
      exact ⟨i, by omega, fun j hj => (hleast j hj).symm⟩

private lemma lexLt_add {n : Nat} {a b c : Monom n} (hab : lexLt a b) :
    lexLt (monomAdd a c) (monomAdd b c) := by
  rcases hab with ⟨i, hi, hia⟩
  refine ⟨i, ?_, ?_⟩
  · unfold monomAdd; omega
  · intro j hj; unfold monomAdd; rw [hia j hj]

private lemma monomCoprime_iff {n : Nat} (a b : Monom n) :
    monomCoprime a b ↔ monomLcm a b = monomAdd a b := by
  constructor
  · intro h
    funext i
    unfold monomLcm monomAdd
    rcases h i with hi | hi <;> omega
  · intro h i
    have hi := congrFun h i
    unfold monomLcm monomAdd at hi
    omega

-- ============================================================================
-- Part 2: Buchberger's First (Product) Criterion
-- ============================================================================

private lemma evalMonom_add : ∀ {n : Nat} (a b : Monom n) (x : Fin n → Int),
    evalMonom (monomAdd a b) x = evalMonom a x * evalMonom b x
  | 0, _, _, _ => by simp [evalMonom]
  | _ + 1, a, b, x => by
    simp only [evalMonom]
    have h0 : monomAdd a b 0 = a 0 + b 0 := rfl
    have hrec : (fun i => monomAdd a b i.succ) = monomAdd (fun i => a i.succ) (fun i => b i.succ) := rfl
    rw [h0, hrec, Int.pow_add, evalMonom_add (fun i => a i.succ) (fun i => b i.succ) (fun i => x i.succ)]
    calc x 0 ^ a 0 * x 0 ^ b 0 * (evalMonom (fun i => a i.succ) (fun i => x i.succ) *
            evalMonom (fun i => b i.succ) (fun i => x i.succ))
        = x 0 ^ a 0 * (x 0 ^ b 0 * (evalMonom (fun i => a i.succ) (fun i => x i.succ) *
            evalMonom (fun i => b i.succ) (fun i => x i.succ))) := Int.mul_assoc _ _ _
      _ = x 0 ^ a 0 * (evalMonom (fun i => a i.succ) (fun i => x i.succ) *
            (x 0 ^ b 0 * evalMonom (fun i => b i.succ) (fun i => x i.succ))) := by
          rw [← Int.mul_assoc (x 0 ^ b 0), Int.mul_comm (x 0 ^ b 0), Int.mul_assoc]
      _ = (x 0 ^ a 0 * evalMonom (fun i => a i.succ) (fun i => x i.succ)) *
            (x 0 ^ b 0 * evalMonom (fun i => b i.succ) (fun i => x i.succ)) := (Int.mul_assoc _ _ _).symm

private lemma evalSPoly_append {n : Nat} (p q : SPoly n) (x : Fin n → Int) :
    evalSPoly (p ++ q) x = evalSPoly p x + evalSPoly q x := by
  induction p with
  | nil => simp [evalSPoly]
  | cons hd tl ih =>
    rcases hd with ⟨m, c⟩
    simp only [List.cons_append, evalSPoly, ih, Int.add_assoc]

private lemma evalSPoly_mulMonom {n : Nat} (m : Monom n) (p : SPoly n) (x : Fin n → Int) :
    evalSPoly (spMulMonom m p) x = evalMonom m x * evalSPoly p x := by
  induction p with
  | nil => simp [spMulMonom, evalSPoly]
  | cons hd tl ih =>
    rcases hd with ⟨m', c⟩
    simp only [spMulMonom, List.map_cons, evalSPoly] at ih ⊢
    rw [evalMonom_add, ih, Int.mul_add, ← Int.mul_assoc, Int.mul_comm c (evalMonom m x), Int.mul_assoc]

private lemma evalSPoly_neg {n : Nat} (p : SPoly n) (x : Fin n → Int) :
    evalSPoly (spNeg p) x = -evalSPoly p x := by
  induction p with
  | nil => simp [spNeg, evalSPoly]
  | cons hd tl ih =>
    rcases hd with ⟨m, c⟩
    simp only [spNeg, List.map_cons, evalSPoly] at ih ⊢
    rw [ih, Int.neg_mul, Int.neg_add]

private lemma part2 {n : Nat} (α β : Monom n) (ftail gtail : SPoly n) (x : Fin n → Int)
    (hcop : monomCoprime α β) :
    evalSPoly (sPoly α β ((α, 1) :: ftail) ((β, 1) :: gtail)) x =
      evalSPoly ftail x * evalSPoly ((β, 1) :: gtail) x -
        evalSPoly gtail x * evalSPoly ((α, 1) :: ftail) x := by
  have hsub1 : monomSub (monomLcm α β) α = β := by
    funext i; unfold monomSub monomLcm; rcases hcop i with hi | hi <;> omega
  have hsub2 : monomSub (monomLcm α β) β = α := by
    funext i; unfold monomSub monomLcm; rcases hcop i with hi | hi <;> omega
  unfold sPoly
  rw [hsub1, hsub2, evalSPoly_append, evalSPoly_neg, evalSPoly_mulMonom, evalSPoly_mulMonom]
  simp only [evalSPoly, Int.one_mul]
  rw [Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
  rw [Int.mul_comm (evalMonom β x) (evalMonom α x),
      Int.mul_comm (evalMonom β x) (evalSPoly ftail x),
      Int.mul_comm (evalMonom α x) (evalSPoly gtail x),
      Int.mul_comm (evalSPoly ftail x) (evalSPoly gtail x)]
  omega

-- ============================================================================
-- Part 3 & 4: Complexity Separation
-- ============================================================================

private lemma lt_two_pow (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    omega

private lemma pow_le_pow_left {a b : Nat} (hab : a ≤ b) (n : Nat) : a ^ n ≤ b ^ n := by
  induction n with
  | zero => exact Nat.le_refl 1
  | succ n ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul ih hab

private lemma pow_lt_pow_right {d a b : Nat} (hd : 2 ≤ d) (hab : a < b) : d ^ a < d ^ b := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases h : a = b
    · subst h
      rw [Nat.pow_succ]
      have hpos : 0 < d ^ a := Nat.pow_pos (by omega)
      have : d ^ a * 2 ≤ d ^ a * d := Nat.mul_le_mul_left (d ^ a) hd
      omega
    · have h1 : d ^ a < d ^ b := ih (by omega)
      have h2 : d ^ b < d ^ (b + 1) := by
        rw [Nat.pow_succ]
        have hpos : 0 < d ^ b := Nat.pow_pos (by omega)
        have : d ^ b * 2 ≤ d ^ b * d := Nat.mul_le_mul_left (d ^ b) hd
        omega
      omega

private lemma sq_le_two_pow (n : Nat) (hn : 4 ≤ n) : n * n ≤ 2 ^ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h4 : n = 3
    · subst h4; decide
    · have hle : n * n ≤ 2 ^ n := ih (by omega)
      rw [Nat.pow_succ]
      have h1 : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      have h2 : 2 * n + 1 ≤ n * n := by
        have : 4 * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
        omega
      omega

end OMA.P_mo_404857

open OMA.S_mo_404857 OMA.P_mo_404857 in
theorem OMA.solution : type_of% @OMA.S_mo_404857.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n a b c
    exact ⟨lexLt_irrefl a, lexLt_trans, lexLt_trichotomy a b, lexLt_add, monomCoprime_iff a b⟩
  · intro n α β ftail gtail x hcop
    exact part2 α β ftail gtail x hcop
  · intro d n hd _
    unfold bezoutBound mayrMeyerBound
    refine ⟨?_, pow_lt_pow_right hd (lt_two_pow n)⟩
    have h1 := lt_two_pow n
    have h2 := pow_le_pow_left hd n
    omega
  · intro d k hd _
    refine ⟨max 4 (k + 1), ?_⟩
    intro n hn
    unfold bezoutBound mayrMeyerBound
    rw [← Nat.pow_mul]
    apply pow_lt_pow_right hd
    have h4 : 4 ≤ n := by omega
    have hk : k < n := by omega
    have h1 : n * k < n * n := Nat.mul_lt_mul_of_pos_left hk (by omega)
    have h2 : n * n ≤ 2 ^ n := sq_le_two_pow n h4
    omega
