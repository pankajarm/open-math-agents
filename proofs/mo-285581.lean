import OMAStatements.S_mo_285581
import Mathlib.Tactic

namespace OMA_mo_285581

-- ============================================================================
-- Local definitions matching the `let`-bindings in `OMA.S_mo_285581.main`
-- ============================================================================

private def sumQ (n : ℕ) (f : ℕ → ℚ) : ℚ :=
  Nat.rec 0 (fun k acc => acc + f k) n

private def prodQ (n : ℕ) (f : ℕ → ℚ) : ℚ :=
  Nat.rec 1 (fun k acc => acc * f k) n

private def iter {α : Type} (n : ℕ) (f : α → α) (x : α) : α :=
  Nat.rec x (fun _ acc => f acc) n

private def X (F : ℕ → ℚ) (n : ℕ) : ℚ :=
  match n with
  | 0 => 0
  | n + 1 => F n

private def D (F : ℕ → ℚ) (n : ℕ) : ℚ :=
  ((n + 1 : ℕ) : ℚ) * F (n + 1)

private def weylAct (k : ℕ) (P : ℕ → ℕ → ℚ) (F : ℕ → ℚ) (n : ℕ) : ℚ :=
  sumQ (k + 1) (fun i =>
    sumQ (k + 1 - i) (fun j =>
      P i j * (iter i X (iter j D F)) n))

private def inBernstein (k : ℕ) (P : ℕ → ℕ → ℚ) : Prop :=
  ∀ i j, k < i + j → P i j = 0

private def isNonzeroOp (k : ℕ) (P : ℕ → ℕ → ℚ) : Prop :=
  ∃ i j, i + j ≤ k ∧ P i j ≠ 0

private def weylMul (a b : ℕ) (P Q : ℕ → ℕ → ℚ) (u v : ℕ) : ℚ :=
  sumQ (a + 1) (fun i =>
    sumQ (a + 1 - i) (fun j =>
      sumQ (j + 1) (fun s =>
        if i ≤ u ∧ j ≤ v + s ∧ (u + s - i) + (v + s - j) ≤ b then
          ((Nat.factorial s * Nat.choose j s *
              Nat.choose (u + s - i) s : ℕ) : ℚ) *
            P i j * Q (u + s - i) (v + s - j)
        else 0)))

private def linDep (m : ℕ) (v : ℕ → ℕ → ℚ) : Prop :=
  ∃ c : ℕ → ℚ, (∃ idx, idx < m ∧ c idx ≠ 0) ∧
    ∀ n : ℕ, sumQ m (fun idx => c idx * v idx n) = 0

private def dimLe (k : ℕ) (F : ℕ → ℚ) (B : ℕ) : Prop :=
  ∀ Ps : ℕ → ℕ → ℕ → ℚ, linDep (B + 1) (fun idx => weylAct k (Ps idx) F)

-- ============================================================================
-- Section 1: Basic lemmas for `sumQ`, `prodQ`, `iter`, `X`, `D`
-- ============================================================================

private lemma sumQ_zero (f : ℕ → ℚ) : sumQ 0 f = 0 := rfl

private lemma sumQ_succ (n : ℕ) (f : ℕ → ℚ) : sumQ (n + 1) f = sumQ n f + f n := rfl

private lemma sumQ_congr {n : ℕ} {f g : ℕ → ℚ} (h : ∀ k < n, f k = g k) :
    sumQ n f = sumQ n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumQ_succ]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

private lemma sumQ_zero_of_eq_zero {n : ℕ} {f : ℕ → ℚ} (h : ∀ k < n, f k = 0) :
    sumQ n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumQ_succ]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n), add_zero]

private lemma sumQ_add (n : ℕ) (f g : ℕ → ℚ) :
    sumQ n (fun k => f k + g k) = sumQ n f + sumQ n g := by
  induction n with
  | zero => simp [sumQ_zero]
  | succ n ih => simp only [sumQ_succ, ih]; ring

private lemma sumQ_mul_left (n : ℕ) (c : ℚ) (f : ℕ → ℚ) :
    sumQ n (fun k => c * f k) = c * sumQ n f := by
  induction n with
  | zero => simp [sumQ_zero]
  | succ n ih => simp only [sumQ_succ, ih]; ring

private lemma sumQ_mul_right (n : ℕ) (f : ℕ → ℚ) (c : ℚ) :
    sumQ n (fun k => f k * c) = sumQ n f * c := by
  induction n with
  | zero => simp [sumQ_zero]
  | succ n ih => simp only [sumQ_succ, ih]; ring

private lemma sumQ_swap (m n : ℕ) (f : ℕ → ℕ → ℚ) :
    sumQ m (fun i => sumQ n (fun j => f i j)) = sumQ n (fun j => sumQ m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumQ_zero]
    symm
    exact sumQ_zero_of_eq_zero (fun _ _ => rfl)
  | succ m ih =>
    simp only [sumQ_succ, ih]
    rw [← sumQ_add]

private lemma sumQ_single {n k0 : ℕ} (hk0 : k0 < n) (f : ℕ → ℚ)
    (h : ∀ k < n, k ≠ k0 → f k = 0) : sumQ n f = f k0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumQ_succ]
    by_cases hkn : k0 = n
    · subst hkn
      rw [sumQ_zero_of_eq_zero (fun k hk => h k (Nat.lt_succ_of_lt hk) (Nat.ne_of_lt hk)), zero_add]
    · have hlt : k0 < n := by omega
      rw [ih hlt (fun k hk hne => h k (Nat.lt_succ_of_lt hk) hne), h n (Nat.lt_succ_self n) (Ne.symm hkn), add_zero]

private lemma sumQ_extend {m n : ℕ} (hmn : m ≤ n) (f : ℕ → ℚ)
    (h : ∀ k, m ≤ k → k < n → f k = 0) : sumQ m f = sumQ n f := by
  induction n with
  | zero =>
    have : m = 0 := by omega
    subst this; rfl
  | succ n ih =>
    by_cases hle : m ≤ n
    · simp only [sumQ_succ]
      rw [← ih hle (fun k hk1 hk2 => h k hk1 (Nat.lt_succ_of_lt hk2)),
          h n hle (Nat.lt_succ_self n), add_zero]
    · have : m = n + 1 := by omega
      subst this; rfl

private lemma prodQ_zero (f : ℕ → ℚ) : prodQ 0 f = 1 := rfl
private lemma prodQ_succ (n : ℕ) (f : ℕ → ℚ) : prodQ (n + 1) f = prodQ n f * f n := rfl

private lemma prodQ_const (n : ℕ) (c : ℚ) : prodQ n (fun _ => c) = c ^ n := by
  induction n with
  | zero => simp [prodQ_zero]
  | succ n ih => simp [prodQ_succ, ih, pow_succ]

private lemma iter_zero {α : Type} (f : α → α) (x : α) : iter 0 f x = x := rfl
private lemma iter_succ {α : Type} (n : ℕ) (f : α → α) (x : α) :
    iter (n + 1) f x = f (iter n f x) := rfl

private lemma iter_add {α : Type} (m n : ℕ) (f : α → α) (x : α) :
    iter (m + n) f x = iter m f (iter n f x) := by
  induction m with
  | zero => simp [iter_zero]
  | succ m ih =>
    rw [Nat.succ_add, iter_succ, iter_succ, ih]

-- Linearity of X and D
private lemma X_zero_fn (n : ℕ) : X (fun _ => 0) n = 0 := by
  cases n <;> rfl

private lemma X_add (F G : ℕ → ℚ) (n : ℕ) : X (fun k => F k + G k) n = X F n + X G n := by
  cases n <;> simp [X]

private lemma X_smul (c : ℚ) (F : ℕ → ℚ) (n : ℕ) : X (fun k => c * F k) n = c * X F n := by
  cases n <;> simp [X]

private lemma X_sumQ (m : ℕ) (F : ℕ → ℕ → ℚ) (n : ℕ) :
    X (fun k => sumQ m (fun i => F i k)) n = sumQ m (fun i => X (F i) n) := by
  induction m with
  | zero => simp [sumQ_zero, X_zero_fn]
  | succ m ih =>
    have : (fun k => sumQ (m + 1) (fun i => F i k)) =
        (fun k => sumQ m (fun i => F i k) + F m k) := rfl
    rw [this, X_add, ih, sumQ_succ]

private lemma D_zero_fn (n : ℕ) : D (fun _ => 0) n = 0 := by
  simp [D]

private lemma D_add (F G : ℕ → ℚ) (n : ℕ) : D (fun k => F k + G k) n = D F n + D G n := by
  simp [D]; ring

private lemma D_smul (c : ℚ) (F : ℕ → ℚ) (n : ℕ) : D (fun k => c * F k) n = c * D F n := by
  simp [D]; ring

private lemma D_sumQ (m : ℕ) (F : ℕ → ℕ → ℚ) (n : ℕ) :
    D (fun k => sumQ m (fun i => F i k)) n = sumQ m (fun i => D (F i) n) := by
  induction m with
  | zero => simp [sumQ_zero, D_zero_fn]
  | succ m ih =>
    have : (fun k => sumQ (m + 1) (fun i => F i k)) =
        (fun k => sumQ m (fun i => F i k) + F m k) := rfl
    rw [this, D_add, ih, sumQ_succ]

private lemma iter_X_zero_fn (k n : ℕ) : iter k X (fun _ => 0) n = 0 := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [iter_succ]
    cases n with
    | zero => rfl
    | succ n => exact ih n

private lemma iter_X_add (k : ℕ) (F G : ℕ → ℚ) (n : ℕ) :
    iter k X (fun m => F m + G m) n = iter k X F n + iter k X G n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [iter_succ, iter_succ, iter_succ]
    cases n with
    | zero => simp [X]
    | succ n => exact ih n

private lemma iter_X_smul (k : ℕ) (c : ℚ) (F : ℕ → ℚ) (n : ℕ) :
    iter k X (fun m => c * F m) n = c * iter k X F n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [iter_succ, iter_succ]
    cases n with
    | zero => simp [X]
    | succ n => exact ih n

private lemma iter_X_sumQ (k m : ℕ) (F : ℕ → ℕ → ℚ) (n : ℕ) :
    iter k X (fun t => sumQ m (fun i => F i t)) n = sumQ m (fun i => iter k X (F i) n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [iter_succ]
    have h1 : iter k X (fun t' => sumQ m (fun i => F i t')) =
        (fun t => sumQ m (fun i => iter k X (F i) t)) := funext ih
    rw [h1, X_sumQ]
    rfl

private lemma iter_D_add (k : ℕ) (F G : ℕ → ℚ) (n : ℕ) :
    iter k D (fun m => F m + G m) n = iter k D F n + iter k D G n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [iter_succ, iter_succ, iter_succ]
    have h1 : iter k D (fun m => F m + G m) = fun t => iter k D F t + iter k D G t := funext ih
    rw [h1, D_add]

private lemma iter_D_smul (k : ℕ) (c : ℚ) (F : ℕ → ℚ) (n : ℕ) :
    iter k D (fun m => c * F m) n = c * iter k D F n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [iter_succ, iter_succ]
    have h1 : iter k D (fun m => c * F m) = fun t => c * iter k D F t := funext ih
    rw [h1, D_smul]

private lemma iter_D_sumQ (k m : ℕ) (F : ℕ → ℕ → ℚ) (n : ℕ) :
    iter k D (fun t => sumQ m (fun i => F i t)) n = sumQ m (fun i => iter k D (F i) n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [iter_succ]
    have h1 : iter k D (fun t => sumQ m (fun i => F i t)) =
        fun t => sumQ m (fun i => iter k D (F i) t) := funext ih
    rw [h1, D_sumQ]
    rfl

private lemma iter_X_apply (k : ℕ) (F : ℕ → ℚ) (n : ℕ) :
    iter k X F n = if n < k then 0 else F (n - k) := by
  induction k generalizing n with
  | zero => simp [iter_zero]
  | succ k ih =>
    rw [iter_succ]
    cases n with
    | zero => simp [X]
    | succ n =>
      simp only [X, ih]
      split_ifs <;> first | rfl | omega | rw [Nat.add_sub_add_right]

-- ============================================================================
-- Section 2: Part 1 — Weyl algebra commutation, filtration, action, domain
-- ============================================================================

private lemma part1_comm (F : ℕ → ℚ) (n : ℕ) : D (X F) n - X (D F) n = F n := by
  cases n with
  | zero => simp [D, X]
  | succ n => simp [D, X]; ring

private lemma D_iter_X (k : ℕ) (F : ℕ → ℚ) (n : ℕ) :
    D (iter k X F) n =
      iter k X (D F) n + (k : ℚ) * (if k = 0 then 0 else iter (k - 1) X F n) := by
  induction k generalizing n with
  | zero => simp [iter_zero]
  | succ k ih =>
    rw [iter_succ]
    have h1 := part1_comm (iter k X F) n
    have h2 : D (X (iter k X F)) n = X (D (iter k X F)) n + iter k X F n := by linarith
    rw [h2]
    cases n with
    | zero =>
      simp [X, iter_succ]
      cases k with
      | zero => simp [iter_zero]
      | succ k => simp [iter_succ, X]
    | succ n =>
      simp only [X, ih n, iter_succ]
      cases k with
      | zero =>
        simp [iter_zero]
      | succ k =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        have hstep : iter (k + 1) X F (n + 1) = iter k X F n := rfl
        rw [hstep]
        ring

private lemma iter_D_iter_X (j k : ℕ) (F : ℕ → ℚ) (n : ℕ) :
    iter j D (iter k X F) n =
      sumQ (j + 1) (fun s =>
        if s ≤ k then
          ((Nat.factorial s * Nat.choose j s * Nat.choose k s : ℕ) : ℚ) *
            iter (k - s) X (iter (j - s) D F) n
        else 0) := by
  induction j generalizing F n with
  | zero =>
    simp [iter_zero, sumQ_succ, sumQ_zero]
  | succ j ih =>
    rw [iter_succ]
    have hfun : iter j D (iter k X F) = fun t =>
        sumQ (j + 1) (fun s =>
          if s ≤ k then
            ((Nat.factorial s * Nat.choose j s * Nat.choose k s : ℕ) : ℚ) *
              iter (k - s) X (iter (j - s) D F) t
          else 0) := funext (ih F)
    rw [hfun, D_sumQ]
    -- Apply D to each term s ≤ j:
    have hterm : ∀ s < j + 1,
        D (fun t =>
          if s ≤ k then
            ((Nat.factorial s * Nat.choose j s * Nat.choose k s : ℕ) : ℚ) *
              iter (k - s) X (iter (j - s) D F) t
          else 0) n =
        (if s ≤ k then
          ((Nat.factorial s * Nat.choose j s * Nat.choose k s : ℕ) : ℚ) *
            iter (k - s) X (iter (j + 1 - s) D F) n
         else 0) +
        (if s + 1 ≤ k then
          (((Nat.factorial s * Nat.choose j s * Nat.choose k s : ℕ) : ℚ) * ((k - s : ℕ) : ℚ)) *
            iter (k - (s + 1)) X (iter (j - s) D F) n
         else 0) := by
      intro s hs
      by_cases hsk : s ≤ k
      · simp only [hsk, ↓reduceIte, D_smul]
        rw [D_iter_X (k - s) (iter (j - s) D F) n]
        have hjs : j + 1 - s = (j - s) + 1 := by omega
        rw [hjs, iter_succ]
        by_cases hsk1 : s + 1 ≤ k
        · have hne : k - s ≠ 0 := by omega
          have hsub : k - s - 1 = k - (s + 1) := by omega
          simp only [hsk1, hne, ↓reduceIte, hsub]
          ring
        · have hzero : k - s = 0 := by omega
          simp only [hsk1, hzero, ↓reduceIte, Nat.cast_zero, mul_zero, add_zero]
      · have hsk1 : ¬ (s + 1 ≤ k) := by omega
        simp only [hsk, hsk1, ↓reduceIte, D_zero_fn, add_zero]
    rw [sumQ_congr hterm, sumQ_add]
    -- Reindex the second sum from s to s' = s + 1
    let g1 : ℕ → ℚ := fun s =>
      if s ≤ k then
        ((Nat.factorial s * Nat.choose j s * Nat.choose k s : ℕ) : ℚ) *
          iter (k - s) X (iter (j + 1 - s) D F) n
      else 0
    let g2 : ℕ → ℚ := fun s =>
      if s = 0 then 0
      else if s ≤ k then
        (((Nat.factorial (s - 1) * Nat.choose j (s - 1) * Nat.choose k (s - 1) : ℕ) : ℚ) *
          ((k - (s - 1) : ℕ) : ℚ)) *
          iter (k - s) X (iter (j + 1 - s) D F) n
      else 0
    have hsum1 : sumQ (j + 1) g1 = sumQ (j + 2) (fun s => if s ≤ j then g1 s else 0) := by
      rw [sumQ_succ (j + 1)]
      have h0 : ¬ (j + 1 ≤ j) := by omega
      simp only [h0, ↓reduceIte, add_zero]
      exact sumQ_congr (fun s hs => (if_pos (Nat.lt_succ_iff.mp hs)).symm)
    have hsum2 : sumQ (j + 1) (fun s =>
        if s + 1 ≤ k then
          (((Nat.factorial s * Nat.choose j s * Nat.choose k s : ℕ) : ℚ) * ((k - s : ℕ) : ℚ)) *
            iter (k - (s + 1)) X (iter (j - s) D F) n
        else 0) = sumQ (j + 2) g2 := by
      have hsh : ∀ m, sumQ m (fun s =>
          if s + 1 ≤ k then
            (((Nat.factorial s * Nat.choose j s * Nat.choose k s : ℕ) : ℚ) * ((k - s : ℕ) : ℚ)) *
              iter (k - (s + 1)) X (iter (j - s) D F) n
          else 0) = sumQ (m + 1) g2 := by
        intro m
        induction m with
        | zero => simp [sumQ_succ, sumQ_zero, g2]
        | succ m ihm =>
          rw [sumQ_succ m, ihm, sumQ_succ (m + 1)]
          simp [g2]
      exact hsh (j + 1)
    change sumQ (j + 1) g1 + _ = _
    rw [hsum1, hsum2, ← sumQ_add]
    refine sumQ_congr (fun s hs => ?_)
    by_cases hsk : s ≤ k
    · cases s with
      | zero =>
        simp [g1, g2, hsk]
      | succ s =>
        simp only [g1, g2, hsk, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        by_cases hsj : s + 1 ≤ j
        · simp only [hsj, ↓reduceIte]
          -- Pascal + factorial identity:
          -- (s+1)! * C(j+1, s+1) * C(k, s+1) = (s+1)! * C(j, s+1) * C(k, s+1) + s! * C(j, s) * C(k, s) * (k - s)
          have hchoose_k : (s + 1) * Nat.choose k (s + 1) = Nat.choose k s * (k - s) := by
            have := Nat.choose_succ_right_eq k s
            linarith
          have hnat : Nat.factorial (s + 1) * Nat.choose (j + 1) (s + 1) * Nat.choose k (s + 1) =
              Nat.factorial (s + 1) * Nat.choose j (s + 1) * Nat.choose k (s + 1) +
              Nat.factorial s * Nat.choose j s * Nat.choose k s * (k - s) := by
            rw [Nat.choose_succ_succ j s, Nat.mul_add, Nat.add_mul]
            have h2 : Nat.factorial (s + 1) * Nat.choose j s * Nat.choose k (s + 1) =
                Nat.factorial s * Nat.choose j s * Nat.choose k s * (k - s) := by
              rw [Nat.factorial_succ]
              calc (s + 1) * Nat.factorial s * Nat.choose j s * Nat.choose k (s + 1)
                  = Nat.factorial s * Nat.choose j s * ((s + 1) * Nat.choose k (s + 1)) := by ring
                _ = Nat.factorial s * Nat.choose j s * (Nat.choose k s * (k - s)) := by rw [hchoose_k]
                _ = Nat.factorial s * Nat.choose j s * Nat.choose k s * (k - s) := by ring
            rw [h2]; ring
          have hq : ((Nat.factorial (s + 1) * Nat.choose (j + 1) (s + 1) * Nat.choose k (s + 1) : ℕ) : ℚ) =
              ((Nat.factorial (s + 1) * Nat.choose j (s + 1) * Nat.choose k (s + 1) : ℕ) : ℚ) +
              ((Nat.factorial s * Nat.choose j s * Nat.choose k s : ℕ) : ℚ) * ((k - s : ℕ) : ℚ) := by
            exact_mod_cast hnat
          rw [hq]; ring
        · have hs_eq : s = j := by omega
          subst hs_eq
          simp only [hsj, ↓reduceIte, zero_add]
          have hchoose_k : (s + 1) * Nat.choose k (s + 1) = Nat.choose k s * (k - s) := by
            have := Nat.choose_succ_right_eq k s
            linarith
          have hnat : Nat.factorial (s + 1) * Nat.choose (s + 1) (s + 1) * Nat.choose k (s + 1) =
              Nat.factorial s * Nat.choose s s * Nat.choose k s * (k - s) := by
            rw [Nat.choose_self, Nat.choose_self, Nat.factorial_succ]
            calc (s + 1) * Nat.factorial s * 1 * Nat.choose k (s + 1)
                = Nat.factorial s * ((s + 1) * Nat.choose k (s + 1)) := by ring
              _ = Nat.factorial s * (Nat.choose k s * (k - s)) := by rw [hchoose_k]
              _ = Nat.factorial s * 1 * Nat.choose k s * (k - s) := by ring
          have hq : ((Nat.factorial (s + 1) * Nat.choose (s + 1) (s + 1) * Nat.choose k (s + 1) : ℕ) : ℚ) =
              ((Nat.factorial s * Nat.choose s s * Nat.choose k s : ℕ) : ℚ) * ((k - s : ℕ) : ℚ) := by
            exact_mod_cast hnat
          rw [hq]
    · simp [g1, g2, hsk]

private lemma part1_bernstein (a b : ℕ) (P Q : ℕ → ℕ → ℚ) :
    inBernstein (a + b) (weylMul a b P Q) := by
  intro u v huv
  unfold weylMul
  refine sumQ_zero_of_eq_zero (fun i hi => ?_)
  refine sumQ_zero_of_eq_zero (fun j hj => ?_)
  refine sumQ_zero_of_eq_zero (fun s hs => ?_)
  split_ifs with h
  · omega
  · rfl

private lemma part1_act (a b : ℕ) (P Q : ℕ → ℕ → ℚ) (F : ℕ → ℚ) (n : ℕ) :
    weylAct (a + b) (weylMul a b P Q) F n = weylAct a P (weylAct b Q F) n := by
  -- Expand RHS first:
  -- weylAct a P (weylAct b Q F) n
  -- = ∑_{i ≤ a} ∑_{j ≤ a - i} P i j * (X^i D^j (∑_{p ≤ b} ∑_{q ≤ b - p} Q p q * X^p D^q F)) n
  -- = ∑_{i ≤ a} ∑_{j ≤ a - i} ∑_{p ≤ b} ∑_{q ≤ b - p} ∑_{s ≤ j}
  --     [s ≤ p] * (s! C(j,s) C(p,s)) * P i j * Q p q * (X^{i+p-s} D^{j+q-s} F) n
  have hrhs : weylAct a P (weylAct b Q F) n =
      sumQ (a + 1) (fun i =>
        sumQ (a + 1 - i) (fun j =>
          sumQ (j + 1) (fun s =>
            sumQ (b + 1) (fun p =>
              sumQ (b + 1 - p) (fun q =>
                if s ≤ p then
                  ((Nat.factorial s * Nat.choose j s * Nat.choose p s : ℕ) : ℚ) *
                    P i j * Q p q * iter (i + (p - s)) X (iter ((j - s) + q) D F) n
                else 0))))) := by
    unfold weylAct
    refine sumQ_congr (fun i _ => sumQ_congr (fun j _ => ?_))
    have hD1 : iter j D (fun t => sumQ (b + 1) (fun p => sumQ (b + 1 - p) (fun q => Q p q * iter p X (iter q D F) t))) =
        fun t => sumQ (b + 1) (fun p => iter j D (fun t' => sumQ (b + 1 - p) (fun q => Q p q * iter p X (iter q D F) t')) t) :=
      funext (iter_D_sumQ j (b + 1) _)
    rw [hD1, iter_X_sumQ, ← sumQ_mul_left]
    have hp_step : ∀ p < b + 1,
        P i j * iter i X (iter j D (fun t' => sumQ (b + 1 - p) (fun q => Q p q * iter p X (iter q D F) t'))) n =
        sumQ (b + 1 - p) (fun q => sumQ (j + 1) (fun s =>
          if s ≤ p then
            ((Nat.factorial s * Nat.choose j s * Nat.choose p s : ℕ) : ℚ) *
              P i j * Q p q * iter (i + (p - s)) X (iter ((j - s) + q) D F) n
          else 0)) := by
      intro p _
      have hD2 : iter j D (fun t' => sumQ (b + 1 - p) (fun q => Q p q * iter p X (iter q D F) t')) =
          fun t' => sumQ (b + 1 - p) (fun q => iter j D (fun t'' => Q p q * iter p X (iter q D F) t'') t') :=
        funext (iter_D_sumQ j (b + 1 - p) _)
      rw [hD2, iter_X_sumQ, ← sumQ_mul_left]
      refine sumQ_congr (fun q _ => ?_)
      have hD3 : iter j D (fun t'' => Q p q * iter p X (iter q D F) t'') =
          fun t'' => Q p q * iter j D (iter p X (iter q D F)) t'' :=
        funext (iter_D_smul j (Q p q) _)
      have hDX : iter j D (iter p X (iter q D F)) = fun t =>
          sumQ (j + 1) (fun s =>
            if s ≤ p then
              ((Nat.factorial s * Nat.choose j s * Nat.choose p s : ℕ) : ℚ) *
                iter (p - s) X (iter (j - s) D (iter q D F)) t
            else 0) := funext (iter_D_iter_X j p (iter q D F))
      rw [hD3, iter_X_smul, hDX, iter_X_sumQ, ← sumQ_mul_left, ← sumQ_mul_left]
      refine sumQ_congr (fun s _ => ?_)
      by_cases hsp : s ≤ p
      · simp only [hsp, ↓reduceIte, iter_X_smul, ← iter_add]
        ring
      · simp only [hsp, ↓reduceIte, iter_X_zero_fn, mul_zero]
    rw [sumQ_congr hp_step]
    rw [sumQ_congr (fun p _ => sumQ_swap (b + 1 - p) (j + 1) _)]
    exact sumQ_swap (b + 1) (j + 1) _
  -- Expand LHS and swap sums to put (i, j, s) on the outside:
  have hlhs : weylAct (a + b) (weylMul a b P Q) F n =
      sumQ (a + 1) (fun i =>
        sumQ (a + 1 - i) (fun j =>
          sumQ (j + 1) (fun s =>
            sumQ (a + b + 1) (fun u =>
              sumQ (a + b + 1 - u) (fun v =>
                if i ≤ u ∧ j ≤ v + s ∧ (u + s - i) + (v + s - j) ≤ b then
                  ((Nat.factorial s * Nat.choose j s * Nat.choose (u + s - i) s : ℕ) : ℚ) *
                    P i j * Q (u + s - i) (v + s - j) * iter u X (iter v D F) n
                else 0))))) := by
    unfold weylAct weylMul
    -- Push * iter u X (iter v D F) n inside the (i, j, s) sums, then swap (u, v) past (i, j, s)
    have h1 : ∀ u < a + b + 1,
        sumQ (a + b + 1 - u) (fun v =>
          sumQ (a + 1) (fun i =>
            sumQ (a + 1 - i) (fun j =>
              sumQ (j + 1) (fun s =>
                if i ≤ u ∧ j ≤ v + s ∧ (u + s - i) + (v + s - j) ≤ b then
                  ((Nat.factorial s * Nat.choose j s * Nat.choose (u + s - i) s : ℕ) : ℚ) *
                    P i j * Q (u + s - i) (v + s - j)
                else 0))) * iter u X (iter v D F) n) =
        sumQ (a + 1) (fun i =>
          sumQ (a + 1 - i) (fun j =>
            sumQ (j + 1) (fun s =>
              sumQ (a + b + 1 - u) (fun v =>
                if i ≤ u ∧ j ≤ v + s ∧ (u + s - i) + (v + s - j) ≤ b then
                  ((Nat.factorial s * Nat.choose j s * Nat.choose (u + s - i) s : ℕ) : ℚ) *
                    P i j * Q (u + s - i) (v + s - j) * iter u X (iter v D F) n
                else 0)))) := by
      intro u _
      have hpush : ∀ v < a + b + 1 - u,
          sumQ (a + 1) (fun i =>
            sumQ (a + 1 - i) (fun j =>
              sumQ (j + 1) (fun s =>
                if i ≤ u ∧ j ≤ v + s ∧ (u + s - i) + (v + s - j) ≤ b then
                  ((Nat.factorial s * Nat.choose j s * Nat.choose (u + s - i) s : ℕ) : ℚ) *
                    P i j * Q (u + s - i) (v + s - j)
                else 0))) * iter u X (iter v D F) n =
          sumQ (a + 1) (fun i =>
            sumQ (a + 1 - i) (fun j =>
              sumQ (j + 1) (fun s =>
                if i ≤ u ∧ j ≤ v + s ∧ (u + s - i) + (v + s - j) ≤ b then
                  ((Nat.factorial s * Nat.choose j s * Nat.choose (u + s - i) s : ℕ) : ℚ) *
                    P i j * Q (u + s - i) (v + s - j) * iter u X (iter v D F) n
                else 0))) := by
        intro v _
        rw [← sumQ_mul_right]
        refine sumQ_congr (fun i _ => ?_)
        rw [← sumQ_mul_right]
        refine sumQ_congr (fun j _ => ?_)
        rw [← sumQ_mul_right]
        refine sumQ_congr (fun s _ => ?_)
        split_ifs <;> simp
      rw [sumQ_congr hpush]
      rw [sumQ_swap (a + b + 1 - u) (a + 1)]
      refine sumQ_congr (fun i _ => ?_)
      rw [sumQ_swap (a + b + 1 - u) (a + 1 - i)]
      refine sumQ_congr (fun j _ => ?_)
      exact sumQ_swap (a + b + 1 - u) (j + 1) _
    rw [sumQ_congr h1]
    rw [sumQ_swap (a + b + 1) (a + 1)]
    refine sumQ_congr (fun i _ => ?_)
    rw [sumQ_swap (a + b + 1) (a + 1 - i)]
    refine sumQ_congr (fun j _ => ?_)
    exact sumQ_swap (a + b + 1) (j + 1) _
  rw [hlhs, hrhs]
  -- Now compare inner (u, v) sum with inner (p, q) sum for fixed i ≤ a, j ≤ a - i, s ≤ j!
  refine sumQ_congr (fun i hi => sumQ_congr (fun j hj => sumQ_congr (fun s hs => ?_)))
  -- Bijection: u = i + (p - s), v = (j - s) + q  <=>  p = u + s - i, q = v + s - j
  -- Rewrite the (u, v) sum by extending v to a + b + 1 (terms with u + v > a + b are 0 anyway)
  -- and similarly extending q to b + 1.
  let fUV : ℕ → ℕ → ℚ := fun u v =>
    if i ≤ u ∧ j ≤ v + s ∧ (u + s - i) + (v + s - j) ≤ b then
      ((Nat.factorial s * Nat.choose j s * Nat.choose (u + s - i) s : ℕ) : ℚ) *
        P i j * Q (u + s - i) (v + s - j) * iter u X (iter v D F) n
    else 0
  let fPQ : ℕ → ℕ → ℚ := fun p q =>
    if s ≤ p ∧ p + q ≤ b then
      ((Nat.factorial s * Nat.choose j s * Nat.choose p s : ℕ) : ℚ) *
        P i j * Q p q * iter (i + (p - s)) X (iter ((j - s) + q) D F) n
    else 0
  have hL_ext : sumQ (a + b + 1) (fun u => sumQ (a + b + 1 - u) (fun v => fUV u v)) =
      sumQ (a + b + 1) (fun u => sumQ (a + b + 1) (fun v => fUV u v)) := by
    refine sumQ_congr (fun u hu => sumQ_extend (by omega) _ (fun v hv1 _ => ?_))
    dsimp only [fUV]; split_ifs with h <;> [omega; rfl]
  have hR_ext : sumQ (b + 1) (fun p => sumQ (b + 1 - p) (fun q =>
      if s ≤ p then
        ((Nat.factorial s * Nat.choose j s * Nat.choose p s : ℕ) : ℚ) *
          P i j * Q p q * iter (i + (p - s)) X (iter ((j - s) + q) D F) n
      else 0)) =
      sumQ (b + 1) (fun p => sumQ (b + 1) (fun q => fPQ p q)) := by
    refine sumQ_congr (fun p hp => ?_)
    rw [sumQ_congr (g := fun q => fPQ p q) (fun q hq => by
      have hpq : p + q ≤ b := by omega
      simp [fPQ, hpq])]
    exact sumQ_extend (by omega) _ (fun q hq1 _ => by
      have : ¬ (p + q ≤ b) := by omega
      simp [fPQ, this])
  change sumQ (a + b + 1) (fun u => sumQ (a + b + 1 - u) (fun v => fUV u v)) = _
  rw [hL_ext, hR_ext]
  -- Now prove sum_{u < a+b+1} sum_{v < a+b+1} fUV u v = sum_{p < b+1} sum_{q < b+1} fPQ p q
  -- First, for each fixed u, relate v = (j - s) + q:
  have hinner : ∀ u < a + b + 1,
      sumQ (a + b + 1) (fun v => fUV u v) =
        if i ≤ u ∧ u + s - i ≤ b then sumQ (b + 1) (fun q => fPQ (u + s - i) q) else 0 := by
    intro u hu
    by_cases hiu : i ≤ u ∧ u + s - i ≤ b
    · simp only [hiu, and_self, ↓reduceIte]
      -- v ranges over 0..a+b, nonzero only when j - s ≤ v and v - (j - s) ≤ b
      -- Shift by j - s:
      have hshift : ∀ m : ℕ,
          sumQ (m + (j - s)) (fun v => fUV u v) = sumQ m (fun q => fUV u ((j - s) + q)) := by
        intro m
        induction m with
        | zero =>
          simp only [zero_add, sumQ_zero]
          refine sumQ_zero_of_eq_zero (fun v hv => ?_)
          dsimp only [fUV]; split_ifs with h <;> [omega; rfl]
        | succ m ihm =>
          rw [Nat.succ_add, sumQ_succ, ihm, sumQ_succ]
          congr 2; omega
      have hpad : sumQ (a + b + 1) (fun v => fUV u v) =
          sumQ ((b + 1) + (j - s)) (fun v => fUV u v) := by
        symm
        refine sumQ_extend (by omega) _ (fun v hv1 _ => ?_)
        dsimp only [fUV]; split_ifs with h <;> [omega; rfl]
      rw [hpad, hshift (b + 1)]
      refine sumQ_congr (fun q hq => ?_)
      dsimp only [fUV, fPQ]
      have h1 : j ≤ (j - s) + q + s := by omega
      have h2 : (j - s) + q + s - j = q := by omega
      have h3 : s ≤ u + s - i := by omega
      have h4 : i + (u + s - i - s) = u := by omega
      simp only [hiu.1, h1, h2, h3, h4, true_and]
    · simp only [hiu, ↓reduceIte]
      refine sumQ_zero_of_eq_zero (fun v _ => ?_)
      dsimp only [fUV]; split_ifs with h <;> [omega; rfl]
  rw [sumQ_congr hinner]
  -- Now shift u = i + (p - s) (equivalently, u = i + r for r = p - s):
  have houter : ∀ m : ℕ,
      sumQ (m + i) (fun u => if i ≤ u ∧ u + s - i ≤ b then sumQ (b + 1) (fun q => fPQ (u + s - i) q) else 0) =
      sumQ m (fun r => if r + s ≤ b then sumQ (b + 1) (fun q => fPQ (r + s) q) else 0) := by
    intro m
    induction m with
    | zero =>
      simp only [zero_add, sumQ_zero]
      refine sumQ_zero_of_eq_zero (fun u hu => ?_)
      split_ifs with h <;> [omega; rfl]
    | succ m ihm =>
      rw [Nat.succ_add, sumQ_succ (m + i), ihm, sumQ_succ m]
      have h1 : i ≤ m + i := by omega
      have h2 : m + i + s - i = m + s := by omega
      simp only [h1, h2, true_and]
  have hpad2 : sumQ (a + b + 1) (fun u =>
      if i ≤ u ∧ u + s - i ≤ b then sumQ (b + 1) (fun q => fPQ (u + s - i) q) else 0) =
      sumQ ((b + 1 - s) + i) (fun u =>
      if i ≤ u ∧ u + s - i ≤ b then sumQ (b + 1) (fun q => fPQ (u + s - i) q) else 0) := by
    symm
    refine sumQ_extend (by omega) _ (fun u hu1 _ => ?_)
    split_ifs with h <;> [omega; rfl]
  rw [hpad2, houter (b + 1 - s)]
  -- Finally shift p = r + s in the RHS:
  have hshift_p : ∀ m : ℕ,
      sumQ (m + s) (fun p => sumQ (b + 1) (fun q => fPQ p q)) =
      sumQ m (fun r => sumQ (b + 1) (fun q => fPQ (r + s) q)) := by
    intro m
    induction m with
    | zero =>
      simp only [zero_add, sumQ_zero]
      refine sumQ_zero_of_eq_zero (fun p hp => sumQ_zero_of_eq_zero (fun q _ => ?_))
      dsimp only [fPQ]; split_ifs with h <;> [omega; rfl]
    | succ m ihm =>
      rw [Nat.succ_add, sumQ_succ (m + s), ihm, sumQ_succ m]
  by_cases hsb : s ≤ b
  · have hR_shift : sumQ (b + 1) (fun p => sumQ (b + 1) (fun q => fPQ p q)) =
        sumQ (b + 1 - s) (fun r => sumQ (b + 1) (fun q => fPQ (r + s) q)) := by
      have h := hshift_p (b + 1 - s)
      rwa [show b + 1 - s + s = b + 1 by omega] at h
    rw [hR_shift]
    refine sumQ_congr (fun r hr => ?_)
    have : r + s ≤ b := by omega
    simp only [this, ↓reduceIte]
  · have h0 : b + 1 - s = 0 := by omega
    rw [h0, sumQ_zero]
    symm
    refine sumQ_zero_of_eq_zero (fun p hp => sumQ_zero_of_eq_zero (fun q _ => ?_))
    dsimp only [fPQ]; split_ifs with h <;> [omega; rfl]

-- Leading term helper for integral domain & linear independence of multiples
private lemma exists_max_pair (k : ℕ) (P : ℕ → ℕ → ℚ) (hP : isNonzeroOp k P) :
    ∃ i0 j0, i0 + j0 ≤ k ∧ P i0 j0 ≠ 0 ∧
      ∀ i j, i + j ≤ k → P i j ≠ 0 →
        i + j < i0 + j0 ∨ (i + j = i0 + j0 ∧ i ≤ i0) := by
  -- Maximize key(i, j) = (i + j) * (k + 1) + i over i + j ≤ k with P i j ≠ 0
  have hex : ∃ M : ℕ, ∃ i j, i + j ≤ k ∧ P i j ≠ 0 ∧ (i + j) * (k + 1) + i = M := by
    rcases hP with ⟨i, j, hij, hne⟩
    exact ⟨(i + j) * (k + 1) + i, i, j, hij, hne, rfl⟩
  have hbdd : ∀ M, (∃ i j, i + j ≤ k ∧ P i j ≠ 0 ∧ (i + j) * (k + 1) + i = M) →
      M ≤ k * (k + 1) + k := by
    rintro M ⟨i, j, hij, _, rfl⟩
    nlinarith
  -- Find maximum M ≤ k * (k + 1) + k by induction on bound
  have hmax : ∀ B : ℕ, (∃ M ≤ B, ∃ i j, i + j ≤ k ∧ P i j ≠ 0 ∧ (i + j) * (k + 1) + i = M) →
      ∃ M0, (∃ i0 j0, i0 + j0 ≤ k ∧ P i0 j0 ≠ 0 ∧ (i0 + j0) * (k + 1) + i0 = M0) ∧
        ∀ M ≤ B, (∃ i j, i + j ≤ k ∧ P i j ≠ 0 ∧ (i + j) * (k + 1) + i = M) → M ≤ M0 := by
    intro B
    induction B with
    | zero =>
      rintro ⟨M, hM, h⟩
      have : M = 0 := by omega
      subst this
      exact ⟨0, h, fun M' hM' _ => by omega⟩
    | succ B ih =>
      rintro ⟨M, hM, h⟩
      by_cases htop : ∃ i j, i + j ≤ k ∧ P i j ≠ 0 ∧ (i + j) * (k + 1) + i = B + 1
      · exact ⟨B + 1, htop, fun M' hM' _ => hM'⟩
      · have hle : M ≤ B := by
          by_contra hgt
          have : M = B + 1 := by omega
          subst this; exact htop h
        rcases ih ⟨M, hle, h⟩ with ⟨M0, hM0, hmax0⟩
        refine ⟨M0, hM0, fun M' hM' h' => ?_⟩
        by_cases hEq : M' = B + 1
        · subst hEq; exact absurd h' htop
        · exact hmax0 M' (by omega) h'
  rcases hex with ⟨M, hM⟩
  rcases hmax (k * (k + 1) + k) ⟨M, hbdd M hM, hM⟩ with ⟨M0, ⟨i0, j0, hij0, hne0, hkey0⟩, hmax0⟩
  refine ⟨i0, j0, hij0, hne0, fun i j hij hne => ?_⟩
  have hle : (i + j) * (k + 1) + i ≤ (i0 + j0) * (k + 1) + i0 := by
    rw [hkey0]
    exact hmax0 _ (hbdd _ ⟨i, j, hij, hne, rfl⟩) ⟨i, j, hij, hne, rfl⟩
  by_cases hlt : i + j < i0 + j0
  · exact Or.inl hlt
  · right
    have heq : i + j = i0 + j0 := by nlinarith
    exact ⟨heq, by nlinarith⟩

private lemma weylMul_leading (a b : ℕ) (P Q : ℕ → ℕ → ℚ)
    {i0 j0 u0 v0 : ℕ}
    (hP0 : i0 + j0 ≤ a) (hPmax : ∀ i j, i + j ≤ a → P i j ≠ 0 → i + j < i0 + j0 ∨ (i + j = i0 + j0 ∧ i ≤ i0))
    (hQ0 : u0 + v0 ≤ b) (hQmax : ∀ u v, u + v ≤ b → Q u v ≠ 0 → u + v < u0 + v0 ∨ (u + v = u0 + v0 ∧ u ≤ u0)) :
    weylMul a b P Q (i0 + u0) (j0 + v0) = P i0 j0 * Q u0 v0 := by
  unfold weylMul
  rw [sumQ_single (k0 := i0) (by omega)]
  · rw [sumQ_single (k0 := j0) (by omega)]
    · rw [sumQ_single (k0 := 0) (by omega)]
      · have h1 : i0 ≤ i0 + u0 := by omega
        have h2 : j0 ≤ j0 + v0 + 0 := by omega
        have h3 : i0 + u0 + 0 - i0 = u0 := by omega
        have h4 : j0 + v0 + 0 - j0 = v0 := by omega
        simp [h1, hQ0]
      · intro s hs hne
        split_ifs with h
        · by_contra hterm
          have hPne : P i0 j0 ≠ 0 := by intro h0; simp [h0] at hterm
          have hQne : Q (i0 + u0 + s - i0) (j0 + v0 + s - j0) ≠ 0 := by intro h0; simp [h0] at hterm
          have hQle := hQmax _ _ h.2.2 hQne
          omega
        · rfl
    · intro j hj hne
      refine sumQ_zero_of_eq_zero (fun s hs => ?_)
      split_ifs with h
      · by_contra hterm
        have hPne : P i0 j ≠ 0 := by intro h0; simp [h0] at hterm
        have hQne : Q (i0 + u0 + s - i0) (j0 + v0 + s - j) ≠ 0 := by intro h0; simp [h0] at hterm
        have hPle := hPmax i0 j (by omega) hPne
        have hQle := hQmax _ _ h.2.2 hQne
        omega
      · rfl
  · intro i hi hne
    refine sumQ_zero_of_eq_zero (fun j hj => sumQ_zero_of_eq_zero (fun s hs => ?_))
    split_ifs with h
    · by_contra hterm
      have hPne : P i j ≠ 0 := by intro h0; simp [h0] at hterm
      have hQne : Q (i0 + u0 + s - i) (j0 + v0 + s - j) ≠ 0 := by intro h0; simp [h0] at hterm
      have hPle := hPmax i j (by omega) hPne
      have hQle := hQmax _ _ h.2.2 hQne
      omega
    · rfl

private lemma part1_domain (a b : ℕ) (P Q : ℕ → ℕ → ℚ)
    (hP : isNonzeroOp a P) (hQ : isNonzeroOp b Q) :
    isNonzeroOp (a + b) (weylMul a b P Q) := by
  rcases exists_max_pair a P hP with ⟨i0, j0, hP0, hPne, hPmax⟩
  rcases exists_max_pair b Q hQ with ⟨u0, v0, hQ0, hQne, hQmax⟩
  refine ⟨i0 + u0, j0 + v0, by omega, ?_⟩
  rw [weylMul_leading a b P Q hP0 hPmax hQ0 hQmax]
  exact mul_ne_zero hPne hQne

-- ============================================================================
-- Section 3: Elementary linear algebra over ℚ (Gaussian elimination)
-- ============================================================================

private lemma linDep_of_dim_lt (d : ℕ) :
    ∀ (m : ℕ) (v : ℕ → ℕ → ℚ), d < m →
      (∀ idx < m, ∀ n, d ≤ n → v idx n = 0) →
      linDep m v := by
  induction d with
  | zero =>
    intro m v hm hv
    refine ⟨fun idx => if idx = 0 then 1 else 0, ⟨0, hm, by simp⟩, fun n => ?_⟩
    refine sumQ_zero_of_eq_zero (fun idx hidx => ?_)
    rw [hv idx hidx n (Nat.zero_le n), mul_zero]
  | succ d ih =>
    intro m v hm hv
    by_cases hall : ∀ idx < m, v idx d = 0
    · exact ih m v (by omega) (fun idx hidx n hn => by
        by_cases hnd : n = d
        · subst hnd; exact hall idx hidx
        · exact hv idx hidx n (by omega))
    · push Not at hall
      rcases hall with ⟨p, hp, hvp⟩
      -- Swap p to the end or eliminate coordinate d from all other vectors
      -- Define m - 1 vectors w : ℕ → ℕ → ℚ skipping p:
      let skip : ℕ → ℕ := fun idx => if idx < p then idx else idx + 1
      have hskip_lt : ∀ idx < m - 1, skip idx < m := by
        intro idx hidx; dsimp only [skip]; split_ifs <;> omega
      have hskip_ne : ∀ idx < m - 1, skip idx ≠ p := by
        intro idx hidx; dsimp only [skip]; split_ifs <;> omega
      let w : ℕ → ℕ → ℚ := fun idx n =>
        v (skip idx) n - (v (skip idx) d / v p d) * v p n
      have hw_zero : ∀ idx < m - 1, ∀ n, d ≤ n → w idx n = 0 := by
        intro idx hidx n hn
        dsimp only [w]
        by_cases hnd : n = d
        · subst hnd; field_simp [hvp]; ring
        · rw [hv (skip idx) (hskip_lt idx hidx) n (by omega),
              hv p hp n (by omega), mul_zero, sub_zero]
      rcases ih (m - 1) w (by omega) hw_zero with ⟨c, ⟨idx0, hidx0, hc0⟩, hsum⟩
      -- Construct coefficients c' on 0..m-1:
      let c' : ℕ → ℚ := fun j =>
        if j = p then -sumQ (m - 1) (fun idx => c idx * (v (skip idx) d / v p d))
        else if j < p then c j
        else c (j - 1)
      refine ⟨c', ⟨skip idx0, hskip_lt idx0 hidx0, ?_⟩, fun n => ?_⟩
      · dsimp only [c', skip]
        split_ifs <;> first | omega | simpa using hc0
      · -- Show ∑_{j < m} c' j * v j n = ∑_{idx < m - 1} c idx * w idx n = 0
        have hsplit : ∀ k ≤ m,
            sumQ k (fun j => c' j * v j n) =
              (if p < k then c' p * v p n else 0) +
              sumQ (if p < k then k - 1 else k) (fun idx => c idx * v (skip idx) n) := by
          intro k hk
          induction k with
          | zero => simp [sumQ_zero]
          | succ k ihk =>
            rw [sumQ_succ, ihk (by omega)]
            by_cases hpk : p < k
            · have hpk1 : p < k + 1 := by omega
              have hne : k ≠ p := by omega
              have hnotlt : ¬ (k < p) := by omega
              simp only [hpk, hpk1, ↓reduceIte]
              have hsub : k + 1 - 1 = (k - 1) + 1 := by omega
              rw [hsub, sumQ_succ]
              have hc'k : c' k = c (k - 1) := by simp [c', hne, hnotlt]
              have hskipk : skip (k - 1) = k := by
                dsimp only [skip]
                have : ¬ (k - 1 < p) := by omega
                simp [this]; omega
              rw [hc'k, hskipk]; ring
            · by_cases heq : k = p
              · subst heq
                have hpk1 : k < k + 1 := Nat.lt_succ_self k
                simp only [hpk, hpk1, ↓reduceIte, zero_add, Nat.add_sub_cancel]
                ring
              · have hlt : k < p := by omega
                have hpk1 : ¬ (p < k + 1) := by omega
                simp only [hpk, hpk1, ↓reduceIte, zero_add, sumQ_succ]
                have hc'k : c' k = c k := by simp [c', heq, hlt]
                have hskipk : skip k = k := by simp [skip, hlt]
                rw [hc'k, hskipk]
        rw [hsplit m (le_refl m)]
        simp only [hp, ↓reduceIte]
        have hc'p : c' p = -sumQ (m - 1) (fun idx => c idx * (v (skip idx) d / v p d)) := by
          simp [c']
        rw [hc'p]
        have hcalc : (-sumQ (m - 1) (fun idx => c idx * (v (skip idx) d / v p d))) * v p n +
            sumQ (m - 1) (fun idx => c idx * v (skip idx) n) =
            sumQ (m - 1) (fun idx => c idx * w idx n) := by
          rw [neg_mul, ← sumQ_mul_right]
          have hneg : ∀ k (f g : ℕ → ℚ), -sumQ k f + sumQ k g = sumQ k (fun i => g i - f i) := by
            intro k f g
            induction k with
            | zero => simp [sumQ_zero]
            | succ k ihk => simp only [sumQ_succ]; linarith
          rw [hneg]
          refine sumQ_congr (fun idx _ => ?_)
          dsimp only [w]; ring
        rw [hcalc, hsum n]

-- ============================================================================
-- Section 4: Part 2 — Bernstein inequality & D-finite ↔ Holonomic
-- ============================================================================

private lemma part2_bernstein_lower (F : ℕ → ℚ) (hF : ∃ n, F n ≠ 0) (k : ℕ) :
    ¬ linDep (k + 1) (fun idx => iter idx X F) := by
  rintro ⟨c, hc, hsum⟩
  -- Minimal n0 with F n0 ≠ 0
  have hn0_ex : ∃ n0, F n0 ≠ 0 ∧ ∀ m < n0, F m = 0 := by
    classical
    refine ⟨Nat.find hF, Nat.find_spec hF, fun m hm => ?_⟩
    by_contra hne
    exact Nat.find_min hF hm hne
  rcases hn0_ex with ⟨n0, hFn0, hFmin⟩
  -- Minimal idx0 < k + 1 with c idx0 ≠ 0
  have hidx0_ex : ∃ idx0, idx0 < k + 1 ∧ c idx0 ≠ 0 ∧ ∀ j < idx0, c j = 0 := by
    classical
    refine ⟨Nat.find hc, (Nat.find_spec hc).1, (Nat.find_spec hc).2, fun j hj => ?_⟩
    by_contra hne
    exact Nat.find_min hc hj ⟨lt_trans hj (Nat.find_spec hc).1, hne⟩
  rcases hidx0_ex with ⟨idx0, hidx0_lt, hc0, hcmin⟩
  have hval := hsum (n0 + idx0)
  rw [sumQ_single (k0 := idx0) hidx0_lt] at hval
  · dsimp only at hval
    rw [iter_X_apply] at hval
    have hnotlt : ¬ (n0 + idx0 < idx0) := by omega
    simp only [hnotlt, ↓reduceIte, Nat.add_sub_cancel] at hval
    exact mul_ne_zero hc0 hFn0 hval
  · intro idx hidx hne
    dsimp only
    by_cases hlt : idx < idx0
    · rw [hcmin idx hlt, zero_mul]
    · have hgt : idx0 < idx := by omega
      rw [iter_X_apply]
      split_ifs with h1
      · simp
      · rw [hFmin (n0 + idx0 - idx) (by omega), mul_zero]

-- Triangular bijection between {(i, j) | i + j ≤ k} and Fin ((k+1)*(k+2)/2)
private def tri (m : ℕ) : ℕ := m * (m + 1) / 2

private lemma tri_succ (m : ℕ) : tri (m + 1) = tri m + (m + 1) := by
  unfold tri
  have h2 : 2 ∣ m * (m + 1) := Nat.even_mul_succ_self m |>.two_dvd
  rcases h2 with ⟨q, hq⟩
  have h1 : (m + 1) * (m + 2) = 2 * (q + (m + 1)) := by linarith
  rw [hq, h1]
  omega

private def pairIdx (i j : ℕ) : ℕ := tri (i + j) + i

private lemma pairIdx_lt {k i j : ℕ} (hij : i + j ≤ k) : pairIdx i j < tri (k + 1) := by
  unfold pairIdx
  have hmono : ∀ a b, a ≤ b → tri a ≤ tri b := by
    intro a b hab
    induction hab with
    | refl => exact le_refl _
    | step _ ih => rw [tri_succ]; omega
  have h1 : tri (i + j + 1) ≤ tri (k + 1) := hmono (i + j + 1) (k + 1) (by omega)
  rw [tri_succ] at h1
  omega

private lemma pairIdx_inj {i1 j1 i2 j2 : ℕ} (h : pairIdx i1 j1 = pairIdx i2 j2) :
    i1 = i2 ∧ j1 = j2 := by
  unfold pairIdx at h
  have hd : i1 + j1 = i2 + j2 := by
    by_contra hne
    have hlt : ∀ a b, a < b → tri a + a < tri b := by
      intro a b hab
      have h1 : tri (a + 1) ≤ tri b := by
        have hmono : ∀ x y, x ≤ y → tri x ≤ tri y := by
          intro x y hxy
          induction hxy with
          | refl => exact le_refl _
          | step _ ih => rw [tri_succ]; omega
        exact hmono (a + 1) b hab
      rw [tri_succ] at h1; omega
    rcases lt_or_gt_of_ne hne with h1 | h1
    · have := hlt (i1 + j1) (i2 + j2) h1; omega
    · have := hlt (i2 + j2) (i1 + j1) h1; omega
  rw [hd] at h
  omega

private lemma exists_pair_of_idx (n : ℕ) : ∃ i j, pairIdx i j = n := by
  induction n with
  | zero => exact ⟨0, 0, rfl⟩
  | succ n ih =>
    rcases ih with ⟨i, j, hij⟩
    by_cases hj : j = 0
    · subst hj
      refine ⟨0, i + 1, ?_⟩
      unfold pairIdx at hij ⊢
      rw [zero_add, tri_succ]
      rw [add_zero] at hij
      omega
    · refine ⟨i + 1, j - 1, ?_⟩
      unfold pairIdx at hij ⊢
      have : i + 1 + (j - 1) = i + j := by omega
      rw [this]; omega

private noncomputable def idxToPair (n : ℕ) : ℕ × ℕ :=
  let i := Classical.choose (exists_pair_of_idx n)
  let j := Classical.choose (Classical.choose_spec (exists_pair_of_idx n))
  (i, j)

private lemma pairIdx_idxToPair (n : ℕ) : pairIdx (idxToPair n).1 (idxToPair n).2 = n :=
  Classical.choose_spec (Classical.choose_spec (exists_pair_of_idx n))

private lemma idxToPair_sum_le {k n : ℕ} (hn : n < tri (k + 1)) :
    (idxToPair n).1 + (idxToPair n).2 ≤ k := by
  have heq := pairIdx_idxToPair n
  by_contra hgt
  have h1 : k + 1 ≤ (idxToPair n).1 + (idxToPair n).2 := by omega
  have hmono : ∀ a b, a ≤ b → tri a ≤ tri b := by
    intro a b hab
    induction hab with
    | refl => exact le_refl _
    | step _ ih => rw [tri_succ]; omega
  have h2 := hmono (k + 1) ((idxToPair n).1 + (idxToPair n).2) h1
  unfold pairIdx at heq
  omega

private lemma weylAct_linear_comb (k m : ℕ) (c : ℕ → ℚ) (Ps : ℕ → ℕ → ℕ → ℚ) (F : ℕ → ℚ) (n : ℕ) :
    sumQ m (fun idx => c idx * weylAct k (Ps idx) F n) =
      weylAct k (fun i j => sumQ m (fun idx => c idx * Ps idx i j)) F n := by
  unfold weylAct
  rw [sumQ_congr (fun idx _ => (sumQ_mul_left (k + 1) (c idx) _).symm)]
  rw [sumQ_swap m (k + 1)]
  refine sumQ_congr (fun i _ => ?_)
  rw [sumQ_congr (fun idx _ => (sumQ_mul_left (k + 1 - i) (c idx) _).symm)]
  rw [sumQ_swap m (k + 1 - i)]
  refine sumQ_congr (fun j _ => ?_)
  dsimp only
  rw [← sumQ_mul_right]
  refine sumQ_congr (fun idx _ => by ring)

private lemma weylMul_linear_comb_left (a b m : ℕ) (c : ℕ → ℚ) (Qs : ℕ → ℕ → ℕ → ℚ)
    (P : ℕ → ℕ → ℚ) (u v : ℕ) :
    sumQ m (fun idx => c idx * weylMul a b (Qs idx) P u v) =
      weylMul a b (fun i j => sumQ m (fun idx => c idx * Qs idx i j)) P u v := by
  unfold weylMul
  rw [sumQ_congr (fun idx _ => (sumQ_mul_left (a + 1) (c idx) _).symm)]
  rw [sumQ_swap m (a + 1)]
  refine sumQ_congr (fun i _ => ?_)
  rw [sumQ_congr (fun idx _ => (sumQ_mul_left (a + 1 - i) (c idx) _).symm)]
  rw [sumQ_swap m (a + 1 - i)]
  refine sumQ_congr (fun j _ => ?_)
  rw [sumQ_congr (fun idx _ => (sumQ_mul_left (j + 1) (c idx) _).symm)]
  rw [sumQ_swap m (j + 1)]
  refine sumQ_congr (fun s _ => ?_)
  split_ifs with h
  · dsimp only
    rw [← sumQ_mul_left, ← sumQ_mul_right]
    refine sumQ_congr (fun idx _ => by ring)
  · exact sumQ_zero_of_eq_zero (fun _ _ => mul_zero _)

private lemma part2_dfinite_to_holonomic (F : ℕ → ℚ) (e : ℕ) (he : 1 ≤ e) (P : ℕ → ℕ → ℚ)
    (hPnz : isNonzeroOp e P) (hPann : ∀ n, weylAct e P F n = 0)
    (k : ℕ) (hk : e ≤ k) :
    dimLe k F (((k + 1) * (k + 2)) / 2 - ((k - e + 1) * (k - e + 2)) / 2) := by
  intro Ps
  let N := tri (k + 1)
  let M := tri (k - e + 1)
  have hMN : M ≤ N := by
    have hmono : ∀ a b, a ≤ b → tri a ≤ tri b := by
      intro a b hab
      induction hab with
      | refl => exact le_refl _
      | step _ ih => rw [tri_succ]; omega
    exact hmono (k - e + 1) (k + 1) (by omega)
  let B := N - M
  change linDep (B + 1) (fun idx => weylAct k (Ps idx) F)
  -- Basis monomials for Q ∈ F_{k - e}: E_m = x^u ∂^v where (u, v) = idxToPair m
  let E : ℕ → ℕ → ℕ → ℚ := fun m i j =>
    if i = (idxToPair m).1 ∧ j = (idxToPair m).2 then 1 else 0
  -- Annihilators in F_k: R_m = weylMul (k - e) e (E m) P
  let R : ℕ → ℕ → ℕ → ℚ := fun m => weylMul (k - e) e (E m) P
  have hke : (k - e) + e = k := by omega
  -- Pack B + 1 vectors Ps and M vectors R into N + 1 vectors in ℚ^N:
  let allOp : ℕ → ℕ → ℕ → ℚ := fun idx =>
    if idx < B + 1 then Ps idx else R (idx - (B + 1))
  let vec : ℕ → ℕ → ℚ := fun idx coord =>
    if coord < N then allOp idx (idxToPair coord).1 (idxToPair coord).2 else 0
  have hdep := linDep_of_dim_lt N (N + 1) vec (Nat.lt_succ_self N) (fun idx _ coord hc => by
    have : ¬ (coord < N) := by omega
    simp [vec, this])
  rcases hdep with ⟨c, ⟨idx0, hidx0, hc0⟩, hvec_sum⟩
  -- For every (i, j) with i + j ≤ k, ∑_{idx < N + 1} c idx * allOp idx i j = 0:
  have hop_zero : ∀ i j, i + j ≤ k → sumQ (N + 1) (fun idx => c idx * allOp idx i j) = 0 := by
    intro i j hij
    have hlt : pairIdx i j < N := pairIdx_lt hij
    have h1 := hvec_sum (pairIdx i j)
    have hp : idxToPair (pairIdx i j) = (i, j) := by
      have := pairIdx_inj (pairIdx_idxToPair (pairIdx i j))
      exact Prod.ext this.1 this.2
    refine Eq.trans ?_ h1
    refine sumQ_congr (fun idx _ => ?_)
    simp [vec, hlt, hp]
  -- Split sumQ (N + 1) into first B + 1 terms and last M terms:
  have hBM : (B + 1) + M = N + 1 := by omega
  have hsplit : ∀ (f : ℕ → ℚ),
      sumQ (N + 1) f = sumQ (B + 1) f + sumQ M (fun m => f ((B + 1) + m)) := by
    intro f
    rw [← hBM]
    have hadd : ∀ p q, sumQ (p + q) f = sumQ p f + sumQ q (fun m => f (p + m)) := by
      intro p q
      induction q with
      | zero => simp [sumQ_zero]
      | succ q ihq => rw [Nat.add_succ, sumQ_succ, ihq, sumQ_succ]; ring
    exact hadd (B + 1) M
  -- Check that some idx < B + 1 has c idx ≠ 0 (otherwise ∑_{m < M} c (B+1+m) * R m = 0 contradicts part1_domain!)
  have hfirst_nz : ∃ idx, idx < B + 1 ∧ c idx ≠ 0 := by
    by_contra hall
    push Not at hall
    have hM_nz : ∃ m, m < M ∧ c ((B + 1) + m) ≠ 0 := by
      refine ⟨idx0 - (B + 1), ?_, ?_⟩
      · by_contra hle
        have : idx0 < B + 1 := by omega
        exact hc0 (hall idx0 this)
      · have : idx0 ≥ B + 1 := by
          by_contra hlt
          exact hc0 (hall idx0 (by omega))
        have heq : (B + 1) + (idx0 - (B + 1)) = idx0 := by omega
        rw [heq]; exact hc0
    let Qcomb : ℕ → ℕ → ℚ := fun i j => sumQ M (fun m => c ((B + 1) + m) * E m i j)
    have hQnz : isNonzeroOp (k - e) Qcomb := by
      rcases hM_nz with ⟨m0, hm0, hcm0⟩
      refine ⟨(idxToPair m0).1, (idxToPair m0).2, idxToPair_sum_le hm0, ?_⟩
      dsimp only [Qcomb]
      rw [sumQ_single (k0 := m0) hm0]
      · simp [E, hcm0]
      · intro m hm hne
        have : ¬ ((idxToPair m0).1 = (idxToPair m).1 ∧ (idxToPair m0).2 = (idxToPair m).2) := by
          rintro ⟨h1, h2⟩
          have heq1 : pairIdx (idxToPair m0).1 (idxToPair m0).2 = pairIdx (idxToPair m).1 (idxToPair m).2 := by
            rw [h1, h2]
          rw [pairIdx_idxToPair, pairIdx_idxToPair] at heq1
          exact hne heq1.symm
        simp [E, this]
    have hmul_nz := part1_domain (k - e) e Qcomb P hQnz hPnz
    rcases hmul_nz with ⟨i, j, hij, hne⟩
    apply hne
    rw [← weylMul_linear_comb_left]
    have h0 := hop_zero i j (by omega)
    rw [hsplit] at h0
    have h1 : sumQ (B + 1) (fun idx => c idx * allOp idx i j) = 0 :=
      sumQ_zero_of_eq_zero (fun idx hidx => by rw [hall idx hidx, zero_mul])
    rw [h1, zero_add] at h0
    refine Eq.trans ?_ h0
    refine sumQ_congr (fun m _ => ?_)
    have : ¬ ((B + 1) + m < B + 1) := by omega
    dsimp only [allOp]
    rw [if_neg this]
    simp [R]
  -- Now apply weylAct k _ F n to the zero operator ∑ c_idx Ps_idx + ∑ c_{B+1+m} R_m = 0:
  refine ⟨c, hfirst_nz, fun n => ?_⟩
  rw [weylAct_linear_comb]
  have hR_ann : ∀ m < M, weylAct k (R m) F n = 0 := by
    intro m _
    rw [← hke]
    dsimp only [R]
    rw [part1_act (k - e) e (E m) P F n]
    have hF0 : weylAct e P F = fun _ => 0 := funext hPann
    rw [hF0]
    unfold weylAct
    refine sumQ_zero_of_eq_zero (fun i _ => sumQ_zero_of_eq_zero (fun j _ => ?_))
    have hD0 : ∀ j' t, iter j' D (fun _ => 0) t = 0 := by
      intro j'
      induction j' with
      | zero => intro _; rfl
      | succ j' ihj =>
        intro t
        rw [iter_succ]
        have : iter j' D (fun _ => 0) = fun _ => 0 := funext ihj
        rw [this, D_zero_fn]
    have hD0' : iter j D (fun _ => 0) = fun _ => 0 := funext (hD0 j)
    rw [hD0', iter_X_zero_fn, mul_zero]
  have hsum_all : weylAct k (fun i j => sumQ (N + 1) (fun idx => c idx * allOp idx i j)) F n = 0 := by
    unfold weylAct
    refine sumQ_zero_of_eq_zero (fun i hi => sumQ_zero_of_eq_zero (fun j hj => ?_))
    dsimp only
    rw [hop_zero i j (by omega), zero_mul]
  rw [← weylAct_linear_comb, hsplit] at hsum_all
  have hpart2 : sumQ M (fun m => c ((B + 1) + m) * weylAct k (allOp ((B + 1) + m)) F n) = 0 := by
    refine sumQ_zero_of_eq_zero (fun m hm => ?_)
    have : ¬ ((B + 1) + m < B + 1) := by omega
    simp only [allOp, this, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [hR_ann m hm, mul_zero]
  rw [hpart2, add_zero] at hsum_all
  rw [← weylAct_linear_comb]
  refine Eq.trans ?_ hsum_all
  refine sumQ_congr (fun idx hidx => ?_)
  dsimp only [allOp]
  rw [if_pos hidx]

private lemma part2_holonomic_to_dfinite (F : ℕ → ℚ)
    (hhol : ∃ c c0 : ℕ, ∀ k : ℕ, dimLe k F (c * k + c0)) :
    ∃ e : ℕ, 1 ≤ e ∧ ∃ P : ℕ → ℕ → ℚ,
      inBernstein e P ∧ isNonzeroOp e P ∧ ∀ n, weylAct e P F n = 0 := by
  rcases hhol with ⟨c, c0, hdim⟩
  let e := 2 * c + c0 + 1
  have he : 1 ≤ e := by omega
  have hbound : c * e + c0 + 1 ≤ tri (e + 1) := by
    unfold tri
    have h2 : 2 ∣ (e + 1) * (e + 2) := Nat.even_mul_succ_self (e + 1) |>.two_dvd
    rcases h2 with ⟨q, hq⟩
    rw [hq, Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
    dsimp only [e] at hq ⊢
    nlinarith
  let E : ℕ → ℕ → ℕ → ℚ := fun m i j =>
    if i = (idxToPair m).1 ∧ j = (idxToPair m).2 then 1 else 0
  rcases hdim e E with ⟨coeff, ⟨idx0, hidx0, hc0⟩, hsum⟩
  let P : ℕ → ℕ → ℚ := fun i j => sumQ (c * e + c0 + 1) (fun idx => coeff idx * E idx i j)
  refine ⟨e, he, P, ?_, ?_, ?_⟩
  · intro i j hij
    dsimp only [P]
    refine sumQ_zero_of_eq_zero (fun idx hidx => ?_)
    have hle : (idxToPair idx).1 + (idxToPair idx).2 ≤ e :=
      idxToPair_sum_le (lt_of_lt_of_le hidx hbound)
    have hne : ¬ (i = (idxToPair idx).1 ∧ j = (idxToPair idx).2) := by omega
    simp [E, hne]
  · refine ⟨(idxToPair idx0).1, (idxToPair idx0).2, idxToPair_sum_le (lt_of_lt_of_le hidx0 hbound), ?_⟩
    dsimp only [P]
    rw [sumQ_single (k0 := idx0) hidx0]
    · simp [E, hc0]
    · intro idx hidx hne
      have : ¬ ((idxToPair idx0).1 = (idxToPair idx).1 ∧ (idxToPair idx0).2 = (idxToPair idx).2) := by
        rintro ⟨h1, h2⟩
        have heq : pairIdx (idxToPair idx0).1 (idxToPair idx0).2 = pairIdx (idxToPair idx).1 (idxToPair idx).2 := by
          rw [h1, h2]
        rw [pairIdx_idxToPair, pairIdx_idxToPair] at heq
        exact hne heq.symm
      simp [E, this]
  · intro n
    rw [← weylAct_linear_comb]
    exact hsum n

-- ============================================================================
-- Section 5: Part 3 — Multiplicity-to-(Order, Degree) trade-off bounds
-- ============================================================================

private lemma part3_tradeoff (F : ℕ → ℚ) (c c0 : ℕ) (hdim : ∀ k : ℕ, dimLe k F (c * k + c0))
    (r d : ℕ) (hlt : c * (r + d) + c0 < (r + 1) * (d + 1)) :
    ∃ P : ℕ → ℕ → ℚ,
      (∀ i j, d < i → P i j = 0) ∧
      (∀ i j, r < j → P i j = 0) ∧
      (∃ i j, i ≤ d ∧ j ≤ r ∧ P i j ≠ 0) ∧
      (∀ n, weylAct (r + d) P F n = 0) := by
  let E : ℕ → ℕ → ℕ → ℚ := fun idx i j =>
    if i = idx % (d + 1) ∧ j = idx / (d + 1) then 1 else 0
  rcases hdim (r + d) E with ⟨coeff, ⟨idx0, hidx0, hc0⟩, hsum⟩
  let P : ℕ → ℕ → ℚ := fun i j =>
    sumQ (c * (r + d) + c0 + 1) (fun idx => coeff idx * E idx i j)
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · intro i j hi
    dsimp only [P]
    refine sumQ_zero_of_eq_zero (fun idx _ => ?_)
    have hmod : idx % (d + 1) < d + 1 := Nat.mod_lt idx (Nat.succ_pos d)
    have hne : ¬ (i = idx % (d + 1) ∧ j = idx / (d + 1)) := by omega
    simp [E, hne]
  · intro i j hj
    dsimp only [P]
    refine sumQ_zero_of_eq_zero (fun idx hidx => ?_)
    have hlt_prod : idx < (r + 1) * (d + 1) := by omega
    have hdiv : idx / (d + 1) < r + 1 := Nat.div_lt_of_lt_mul (by linarith)
    have hne : ¬ (i = idx % (d + 1) ∧ j = idx / (d + 1)) := by omega
    simp [E, hne]
  · have hlt_prod : idx0 < (r + 1) * (d + 1) := by omega
    refine ⟨idx0 % (d + 1), idx0 / (d + 1),
      Nat.lt_succ_iff.mp (Nat.mod_lt idx0 (Nat.succ_pos d)),
      Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by linarith)), ?_⟩
    dsimp only [P]
    rw [sumQ_single (k0 := idx0) hidx0]
    · simp [E, hc0]
    · intro idx _ hne
      have : ¬ (idx0 % (d + 1) = idx % (d + 1) ∧ idx0 / (d + 1) = idx / (d + 1)) := by
        rintro ⟨h1, h2⟩
        have heq : idx0 = idx := by
          rw [← Nat.div_add_mod idx0 (d + 1), ← Nat.div_add_mod idx (d + 1), h1, h2]
        exact hne heq.symm
      simp [E, this]
  · intro n
    rw [← weylAct_linear_comb]
    exact hsum n

private lemma part3_fixed_r (F : ℕ → ℚ) (c c0 : ℕ) (hdim : ∀ k : ℕ, dimLe k F (c * k + c0))
    (r : ℕ) (hr : c ≤ r) :
    let d := (c * r + c0) / (r + 1 - c)
    ∃ P : ℕ → ℕ → ℚ,
      (∀ i j, d < i → P i j = 0) ∧
      (∀ i j, r < j → P i j = 0) ∧
      (∃ i j, i ≤ d ∧ j ≤ r ∧ P i j ≠ 0) ∧
      (∀ n, weylAct (r + d) P F n = 0) := by
  intro d
  refine part3_tradeoff F c c0 hdim r d ?_
  have hpos : 0 < r + 1 - c := by omega
  have hdiv : (c * r + c0) < (r + 1 - c) * (d + 1) := by
    have h1 := Nat.div_add_mod (c * r + c0) (r + 1 - c)
    have h2 := Nat.mod_lt (c * r + c0) hpos
    dsimp only [d]
    nlinarith
  have hmul : (r + 1 - c) * (d + 1) + c * (d + 1) = (r + 1) * (d + 1) := by
    rw [← Nat.add_mul]
    congr 1; omega
  nlinarith

private lemma part3_fixed_d (F : ℕ → ℚ) (c c0 : ℕ) (hdim : ∀ k : ℕ, dimLe k F (c * k + c0))
    (d : ℕ) (hd : c ≤ d) :
    let r := (c * d + c0) / (d + 1 - c)
    ∃ P : ℕ → ℕ → ℚ,
      (∀ i j, d < i → P i j = 0) ∧
      (∀ i j, r < j → P i j = 0) ∧
      (∃ i j, i ≤ d ∧ j ≤ r ∧ P i j ≠ 0) ∧
      (∀ n, weylAct (r + d) P F n = 0) := by
  intro r
  refine part3_tradeoff F c c0 hdim r d ?_
  have hpos : 0 < d + 1 - c := by omega
  have hdiv : (c * d + c0) < (d + 1 - c) * (r + 1) := by
    have h1 := Nat.div_add_mod (c * d + c0) (d + 1 - c)
    have h2 := Nat.mod_lt (c * d + c0) hpos
    dsimp only [r]
    nlinarith
  have hmul : (d + 1 - c) * (r + 1) + c * (r + 1) = (d + 1) * (r + 1) := by
    rw [← Nat.add_mul]
    congr 1; omega
  nlinarith

-- ============================================================================
-- Section 6: Part 4 — Concrete verification on exp(x) and f_d(h)
-- ============================================================================

private lemma part4_exp :
    let expSeries : ℕ → ℚ := fun n => 1 / ((Nat.factorial n : ℕ) : ℚ)
    let Pexp : ℕ → ℕ → ℚ := fun i j =>
      if i = 0 ∧ j = 1 then 1 else if i = 0 ∧ j = 0 then -1 else 0
    (∃ n, expSeries n ≠ 0) ∧
    (∀ n, weylAct 1 Pexp expSeries n = 0) ∧
    (∀ k : ℕ, ¬ linDep (k + 1) (fun idx => iter idx X expSeries) ∧
              dimLe k expSeries (k + 1)) := by
  intro expSeries Pexp
  have hnz : ∃ n, expSeries n ≠ 0 := ⟨0, by simp [expSeries]⟩
  have hann : ∀ n, weylAct 1 Pexp expSeries n = 0 := by
    intro n
    simp only [weylAct, sumQ_succ, sumQ_zero, iter_zero, iter_succ, Pexp, D, expSeries,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hfac : ((Nat.factorial n : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
    field_simp [hfac, hn1]
    norm_num
  refine ⟨hnz, hann, fun k => ⟨part2_bernstein_lower expSeries hnz k, ?_⟩⟩
  cases k with
  | zero =>
    intro Ps
    -- dimLe 0 expSeries 1: 2 vectors in F_0 (dim 1) are linearly dependent
    have hdep := linDep_of_dim_lt 1 2 (fun idx coord => if coord = 0 then Ps idx 0 0 else 0)
      (by omega) (fun _ _ coord hc => by
        have : coord ≠ 0 := by omega
        simp [this])
    rcases hdep with ⟨c, hc, hsum⟩
    refine ⟨c, hc, fun n => ?_⟩
    have h0 := hsum 0
    simp only [↓reduceIte] at h0
    simp only [weylAct, sumQ_succ, sumQ_zero, iter_zero, zero_add] at h0 ⊢
    calc c 0 * (Ps 0 0 0 * expSeries n) + c 1 * (Ps 1 0 0 * expSeries n)
        = (c 0 * Ps 0 0 0 + c 1 * Ps 1 0 0) * expSeries n := by ring
      _ = 0 * expSeries n := by rw [h0]
      _ = 0 := zero_mul _
  | succ k =>
    have hPnz : isNonzeroOp 1 Pexp := ⟨0, 1, by omega, by simp [Pexp]⟩
    have hdim := part2_dfinite_to_holonomic expSeries 1 (le_refl 1) Pexp hPnz hann (k + 1) (by omega)
    have htri : ((k + 1 + 1) * (k + 1 + 2)) / 2 - ((k + 1 - 1 + 1) * (k + 1 - 1 + 2)) / 2 = k + 1 + 1 := by
      have h1 : (k + 1 + 1) * (k + 1 + 2) / 2 = tri (k + 2) := rfl
      have h2 : (k + 1 - 1 + 1) * (k + 1 - 1 + 2) / 2 = tri (k + 1) := by simp [tri]
      rw [h1, h2, tri_succ]; omega
    rwa [htri] at hdim

private lemma alt_choose_sum_zero (m : ℕ) (hm : 1 ≤ m) :
    sumQ (m + 1) (fun k0 =>
      (if (k0 + 1) % 2 = 0 then (1 : ℚ) else (-1 : ℚ)) * ((Nat.choose m k0 : ℕ) : ℚ)) = 0 := by
  -- Proof by induction on m ≥ 1 using Pascal's rule C(m+1, k) = C(m, k) + C(m, k-1)
  cases m with
  | zero => omega
  | succ m =>
    -- ∑_{k=0}^{m+1} (-1)^{k+1} C(m+1, k)
    -- = ∑_{k=0}^{m} (-1)^{k+1} C(m, k) + ∑_{k=1}^{m+1} (-1)^{k+1} C(m, k-1)
    -- = ∑_{k=0}^{m} (-1)^{k+1} C(m, k) - ∑_{k=0}^{m} (-1)^{k+1} C(m, k) = 0
    let sgn : ℕ → ℚ := fun k => if (k + 1) % 2 = 0 then 1 else -1
    have hsgn_succ : ∀ k, sgn (k + 1) = -sgn k := by
      intro k; dsimp only [sgn]; split_ifs <;> first | rfl | omega
    change sumQ (m + 2) (fun k => sgn k * ((Nat.choose (m + 1) k : ℕ) : ℚ)) = 0
    have hsplit : ∀ k < m + 2,
        sgn k * ((Nat.choose (m + 1) k : ℕ) : ℚ) =
          (if k ≤ m then sgn k * ((Nat.choose m k : ℕ) : ℚ) else 0) +
          (if k = 0 then 0 else sgn k * ((Nat.choose m (k - 1) : ℕ) : ℚ)) := by
      intro k hk
      cases k with
      | zero => simp
      | succ k =>
        by_cases hkm : k + 1 ≤ m
        · simp only [hkm, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
            Nat.choose_succ_succ, Nat.cast_add]
          ring
        · have heq : k = m := by omega
          subst heq
          simp [hkm]
    rw [sumQ_congr hsplit, sumQ_add]
    have h1 : sumQ (m + 2) (fun k => if k ≤ m then sgn k * ((Nat.choose m k : ℕ) : ℚ) else 0) =
        sumQ (m + 1) (fun k => sgn k * ((Nat.choose m k : ℕ) : ℚ)) := by
      rw [sumQ_succ]
      have : ¬ (m + 1 ≤ m) := by omega
      simp only [this, ↓reduceIte, add_zero]
      exact sumQ_congr (fun k hk => by simp [Nat.lt_succ_iff.mp hk])
    have h2 : sumQ (m + 2) (fun k => if k = 0 then 0 else sgn k * ((Nat.choose m (k - 1) : ℕ) : ℚ)) =
        -sumQ (m + 1) (fun k => sgn k * ((Nat.choose m k : ℕ) : ℚ)) := by
      have hshift : ∀ n,
          sumQ (n + 1) (fun k => if k = 0 then 0 else sgn k * ((Nat.choose m (k - 1) : ℕ) : ℚ)) =
          -sumQ n (fun k => sgn k * ((Nat.choose m k : ℕ) : ℚ)) := by
        intro n
        induction n with
        | zero => simp [sumQ_succ, sumQ_zero]
        | succ n ihn =>
          rw [sumQ_succ, ihn, sumQ_succ]
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hsgn_succ]
          ring
      exact hshift (m + 1)
    rw [h1, h2, add_neg_cancel]

private lemma part4_egf (cG h : ℚ) (hcG : cG ≠ 0) :
    let G : ℚ → ℚ := fun _ => cG
    let f_coeff : ℕ → ℚ := fun d =>
      sumQ d (fun k0 =>
        (if (k0 + 1) % 2 = 0 then (1 : ℚ) else (-1 : ℚ)) *
          ((Nat.choose (d - 1) k0 : ℕ) : ℚ) *
          prodQ d (fun i0 => G ((((i0 + 1 : ℕ) : ℚ) - ((k0 + 1 : ℕ) : ℚ)) * h)))
    let F_egf : ℕ → ℚ := fun d =>
      match d with
      | 0 => 0
      | d + 1 => f_coeff (d + 1) / ((Nat.factorial (d + 1) : ℕ) : ℚ)
    let P_egf : ℕ → ℕ → ℚ := fun i j =>
      if i = 1 ∧ j = 1 then 1 else if i = 0 ∧ j = 0 then -1 else 0
    f_coeff 1 = -cG ∧
    (∀ d : ℕ, 2 ≤ d → f_coeff d = 0) ∧
    (∃ n, F_egf n ≠ 0) ∧
    (∀ n, weylAct 2 P_egf F_egf n = 0) := by
  intro G f_coeff F_egf P_egf
  have hf1 : f_coeff 1 = -cG := by
    simp [f_coeff, sumQ_succ, sumQ_zero, prodQ_succ, prodQ_zero, G]
  have hf2 : ∀ d : ℕ, 2 ≤ d → f_coeff d = 0 := by
    intro d hd
    dsimp only [f_coeff, G]
    have hprod : ∀ k0 < d,
        (if (k0 + 1) % 2 = 0 then (1 : ℚ) else (-1 : ℚ)) * ((Nat.choose (d - 1) k0 : ℕ) : ℚ) *
          prodQ d (fun _ => cG) =
        ((if (k0 + 1) % 2 = 0 then (1 : ℚ) else (-1 : ℚ)) * ((Nat.choose (d - 1) k0 : ℕ) : ℚ)) * cG ^ d := by
      intro k0 _; rw [prodQ_const]
    rw [sumQ_congr hprod, sumQ_mul_right]
    have hsum0 := alt_choose_sum_zero (d - 1) (by omega)
    rw [show (d - 1) + 1 = d by omega] at hsum0
    rw [hsum0, zero_mul]
  have hF_nz : ∃ n, F_egf n ≠ 0 := by
    refine ⟨1, ?_⟩
    simp [F_egf, hf1, hcG]
  have hF_ann : ∀ n, weylAct 2 P_egf F_egf n = 0 := by
    intro n
    simp only [weylAct, sumQ_succ, sumQ_zero, iter_zero, iter_succ, P_egf]
    -- Simplifies to -F_egf n + X (D F_egf) n = 0
    cases n with
    | zero =>
      simp [X, F_egf]
    | succ n =>
      cases n with
      | zero =>
        simp [X, D, F_egf, hf1]
      | succ n =>
        simp [X, D, F_egf, hf2 (n + 2) (by omega)]
  exact ⟨hf1, hf2, hF_nz, hF_ann⟩

end OMA_mo_285581

theorem OMA.solution : type_of% @OMA.S_mo_285581.main := by
  exact ⟨⟨OMA_mo_285581.part1_comm,
          OMA_mo_285581.part1_bernstein,
          OMA_mo_285581.part1_act,
          OMA_mo_285581.part1_domain⟩,
         ⟨OMA_mo_285581.part2_bernstein_lower,
          OMA_mo_285581.part2_dfinite_to_holonomic,
          OMA_mo_285581.part2_holonomic_to_dfinite⟩,
         ⟨OMA_mo_285581.part3_tradeoff,
          OMA_mo_285581.part3_fixed_r,
          OMA_mo_285581.part3_fixed_d⟩,
         ⟨OMA_mo_285581.part4_exp,
          OMA_mo_285581.part4_egf⟩⟩
