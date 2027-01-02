import OMAStatements.S_oeis_a355401_c2
import Mathlib

/-!
Part (i) is the proof now on upstream main (proofs/oeis-a355401.lean, from the shorter-proofs
batch PR #354703, first proved by @timlantin), with the namespace renamed. Its idea, in the
words of that file, is to write x_0 = 0 and x_j = q^(j-1); then M(n, k) = h_{n-k}(x_0..x_k)
(complete homogeneous), I(n, k) = (-1)^(n-k) e_{n-k}(x_0..x_{n-1}), and the e/h convolution
telescopes.
Part (ii) follows the sketch of Lien-Hung Su in the entry. M(q; n+1, k+1) is the Gaussian
binomial [n, k]_q, and the product rule [a, b][b, c] = [a, c][a-c, b-c] is proved over the
polynomial ring through q-factorials, then evaluated at q. The entries of T_q R_q then reduce
to the q-binomial convolution of g with h(d) = q^(d*(d-1)), which the recurrence for g makes
the unit.
-/

namespace P355401c2
open OMA.S_oeis_a355401_c2 Finset

def xq (q : ℤ) (j : ℕ) : ℤ := if j = 0 then 0 else q ^ (j - 1)

variable (q : ℤ)

lemma xq_succ (j : ℕ) : xq q (j + 1) = q ^ j := by simp [xq]

def Jg (q : ℤ) : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, 0 => -(xq q m * Jg q m 0)
  | m + 1, i + 1 => Jg q m i - xq q m * Jg q m (i + 1)

def Hg (q : ℤ) (a : ℕ) : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | k + 1, m + 1 => Hg q a k (m + 1) + xq q (a + k) * Hg q a (k + 1) m

lemma Hg_zero_succ (a m : ℕ) : Hg q a 0 (m + 1) = 0 := by rw [Hg]

lemma Hg_succ_zero (a k : ℕ) : Hg q a (k + 1) 0 = 1 := by rw [Hg]

lemma Hg_succ_succ (a k m : ℕ) :
    Hg q a (k + 1) (m + 1) = Hg q a k (m + 1) + xq q (a + k) * Hg q a (k + 1) m := by
  rw [Hg]

lemma Jg_zero_of_lt : ∀ m i : ℕ, m < i → Jg q m i = 0 := by
  intro m
  induction m with
  | zero => intro i hi; cases i <;> simp_all [Jg]
  | succ m ih => intro i hi; cases i with
    | zero => omega
    | succ i => simp [Jg, ih i (by omega), ih (i + 1) (by omega)]

lemma M_zero_of_lt : ∀ n k : ℕ, n < k → M q n k = 0 := by
  intro n
  induction n with
  | zero => intro k hk; cases k <;> simp_all [M]
  | succ n ih => intro k hk; cases k with
    | zero => omega
    | succ k => simp [M, ih k (by omega), ih (k + 1) (by omega)]

lemma M_self (n : ℕ) : M q n n = 1 := by
  induction n <;> simp_all [M, M_zero_of_lt]

lemma Hg_bottom (a : ℕ) : ∀ k j : ℕ,
    Hg q a (k + 1) (j + 1) = Hg q (a + 1) k (j + 1) + xq q a * Hg q a (k + 1) j := by
  intro k
  induction k with
  | zero => intro j; rw [Hg_succ_succ, Hg_zero_succ, Hg_zero_succ]; simp
  | succ k ih =>
    intro j
    have e : a + 1 + k = a + (k + 1) := by omega
    induction j with
    | zero =>
      have e1 := Hg_succ_succ q a (k + 1) 0
      have e2 := ih 0
      have e3 := Hg_succ_succ q (a + 1) k 0
      rw [Hg_succ_zero] at e1 e2 e3
      rw [e] at e3
      rw [Hg_succ_zero]
      linear_combination e1 + e2 - e3
    | succ j ihj =>
      have e1 := Hg_succ_succ q a (k + 1) (j + 1)
      have e2 := ih (j + 1)
      have e3 := Hg_succ_succ q (a + 1) k (j + 1)
      have e4 := Hg_succ_succ q a (k + 1) j
      rw [e] at e3
      linear_combination e1 + e2 - e3 + xq q (a + (k + 1)) * ihj - xq q a * e4

lemma Jg_row (m : ℕ) (v : ℕ → ℤ) :
    ∑ i ∈ range (m + 2), Jg q (m + 1) i * v i =
      ∑ i ∈ range (m + 1), Jg q m i * v (i + 1) -
        xq q m * ∑ i ∈ range (m + 1), Jg q m i * v i := by
  have h1 : ∑ i ∈ range (m + 1), Jg q m (i + 1) * v (i + 1) =
      ∑ i ∈ range m, Jg q m (i + 1) * v (i + 1) := by
    rw [sum_range_succ, Jg_zero_of_lt q m (m + 1) (by omega)]; ring
  have h3 : ∑ i ∈ range (m + 1), Jg q (m + 1) (i + 1) * v (i + 1) =
      ∑ i ∈ range (m + 1), Jg q m i * v (i + 1) -
        xq q m * ∑ i ∈ range (m + 1), Jg q m (i + 1) * v (i + 1) := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by rw [Jg]; ring
  rw [sum_range_succ', h3, h1, sum_range_succ' (fun i => Jg q m i * v i) m, Jg]
  ring

lemma Jg_mul_M : ∀ m k : ℕ,
    ∑ i ∈ range (m + 1), Jg q m i * M q i k = if m = k then 1 else 0 := by
  intro m
  induction m with
  | zero => intro k; cases k <;> simp [Jg, M]
  | succ m ih =>
    intro k
    rw [Jg_row q m (fun i => M q i k)]
    cases k with
    | zero =>
      have h0 : ∑ i ∈ range (m + 1), Jg q m i * M q (i + 1) 0 = 0 :=
        sum_eq_zero fun i _ => by simp [M]
      rw [h0, ih 0]
      by_cases hm : m = 0 <;> simp [hm, xq]
    | succ k =>
      have h0 : ∑ i ∈ range (m + 1), Jg q m i * M q (i + 1) (k + 1) =
          ∑ i ∈ range (m + 1), Jg q m i * M q i k +
            q ^ k * ∑ i ∈ range (m + 1), Jg q m i * M q i (k + 1) := by
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun i _ => by simp [M]; ring
      rw [h0, ih k, ih (k + 1)]
      by_cases h1 : m = k
      · subst h1; simp
      · by_cases h2 : m = k + 1
        · subst h2; simp [xq_succ]
        · simp [h1, h2]

lemma M_step (k j : ℕ) : M q (k + 1 + (j + 1)) (k + 1) =
    M q (k + (j + 1)) k + q ^ k * M q (k + 1 + j) (k + 1) := by
  rw [show k + 1 + (j + 1) = k + 1 + j + 1 by omega, M, show k + 1 + j = k + (j + 1) by omega]

lemma M_eq_Hg : ∀ k j : ℕ, M q (k + j) k = Hg q 0 (k + 1) j := by
  intro k
  induction k with
  | zero =>
    intro j
    induction j with
    | zero => simp [M, Hg]
    | succ j _ => rw [Hg_succ_succ, Hg_zero_succ]; simp [M, xq]
  | succ k ih =>
    intro j
    induction j with
    | zero => rw [Hg_succ_zero]; simp [M_self]
    | succ j ihj =>
      rw [M_step, ih (j + 1), ihj, Hg_succ_succ q 0 (k + 1) j]
      simp [xq_succ]

lemma conv : ∀ m k s : ℕ,
    ∑ i ∈ range (m + 1), Jg q m i * M q (m + k + (i + s)) (m + k) =
      Hg q m (k + 1) (m + s) := by
  intro m
  induction m with
  | zero => intro k s; simpa [Jg] using M_eq_Hg q k s
  | succ m ih =>
    intro k s
    rw [Jg_row q m (fun i => M q (m + 1 + k + (i + s)) (m + 1 + k))]
    have h1 : ∑ i ∈ range (m + 1), Jg q m i * M q (m + 1 + k + (i + 1 + s)) (m + 1 + k) =
        Hg q m (k + 2) (m + (s + 1)) := by
      rw [← ih (k + 1) (s + 1)]
      refine sum_congr rfl fun i _ => ?_
      rw [show m + 1 + k + (i + 1 + s) = m + (k + 1) + (i + (s + 1)) by omega,
        show m + 1 + k = m + (k + 1) by omega]
    have h2 : ∑ i ∈ range (m + 1), Jg q m i * M q (m + 1 + k + (i + s)) (m + 1 + k) =
        Hg q m (k + 2) (m + s) := by
      rw [← ih (k + 1) s]
      refine sum_congr rfl fun i _ => ?_
      rw [show m + 1 + k = m + (k + 1) by omega]
    rw [h1, h2]
    have h3 := Hg_bottom q m (k + 1) (m + s)
    rw [show m + 1 + s = m + s + 1 by omega, show m + (s + 1) = m + s + 1 by omega]
    linear_combination h3

lemma M_col_one (n : ℕ) : M q (n + 1) 1 = 1 := by
  induction n <;> simp_all [M]

lemma I_eq_Jg (m i : ℕ) (hi : i ≤ m) : I q m i = Jg q m i := by
  have hmat : (Matrix.of fun a b : Fin (m + 1) => Jg q a b) * Mtrunc q (m + 1) = 1 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h1 : ∑ j : Fin (m + 1), (Matrix.of fun a b : Fin (m + 1) => Jg q a b) a j *
        Mtrunc q (m + 1) j b = ∑ j ∈ range (m + 1), Jg q a j * M q j b := by
      rw [← Fin.sum_univ_eq_sum_range (fun j => Jg q a j * M q j b) (m + 1)]
      exact sum_congr rfl fun j _ => by simp [Mtrunc]
    have h2 : ∑ j ∈ range (m + 1), Jg q a j * M q j b =
        ∑ j ∈ range ((a : ℕ) + 1), Jg q a j * M q j b := by
      symm
      apply sum_subset
      · intro j hj
        have := a.isLt
        simp only [mem_range] at hj ⊢
        omega
      · intro j _ hj
        simp only [mem_range] at hj
        simp [Jg_zero_of_lt q a j (by omega)]
    rw [h1, h2, Jg_mul_M q a b]
    simp [Fin.ext_iff]
  have hinv := Matrix.inv_eq_left_inv hmat
  unfold I
  rw [dif_pos hi, hinv]
  simp

lemma Hg_closed (a : ℕ) : ∀ k j : ℕ, Hg q (a + 1) k j = q ^ (a * j) * M q (k + j) k := by
  intro k
  induction k with
  | zero => intro j; cases j <;> simp [Hg, M]
  | succ k ih =>
    intro j
    induction j with
    | zero => rw [Hg_succ_zero]; simp [M_self]
    | succ j ihj =>
      have e2 : xq q (a + 1 + k) = q ^ (a + k) := by
        rw [show a + 1 + k = a + k + 1 by omega, xq_succ]
      rw [Hg_succ_succ, ih (j + 1), ihj, M_step, e2]
      ring

lemma second (n k : ℕ) (hk : k ≤ n) :
    T q n k = q ^ ((n - k - 1) * (n - k)) * M q n k := by
  cases k with
  | zero => cases n <;> simp [T, M]
  | succ k =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + k + 1 := ⟨n - (k + 1), by omega⟩
    have T_eq : T q (m + k + 1) (k + 1) = Hg q m (k + 1) m := by
      unfold T
      rw [if_neg (by omega)]
      have hc := conv q m k 0
      simp only [add_zero] at hc
      rw [show m + k + 1 - (k + 1) = m by omega, show m + k + 1 - 1 = m + k by omega, ← hc]
      refine sum_congr rfl fun i hi => ?_
      simp only [mem_range] at hi
      rw [I_eq_Jg q m i (by omega)]
    rw [T_eq]
    cases m with
    | zero => simp [Hg_succ_zero, M_self]
    | succ a =>
      rw [Hg_closed, show k + 1 + (a + 1) = a + 1 + k + 1 by omega]
      simp [show a + 1 + k + 1 - (k + 1) = a + 1 by omega]

end P355401c2


open OMA.S_oeis_a355401_c2 in
theorem P355401c2.part_i : ∀ q : ℤ,
    (∀ n : ℕ, T q (n + 1) 1 = q ^ (n * n - n)) ∧
    (∀ n k : ℕ, k ≤ n → T q n k = q ^ ((n - k - 1) * (n - k)) * M q n k) := by
  intro q
  refine ⟨?_, fun n k hk => P355401c2.second q n k hk⟩
  intro n
  rw [P355401c2.second q (n + 1) 1 (by omega), P355401c2.M_col_one]
  have e : (n + 1 - 1 - 1) * (n + 1 - 1) = n * n - n := by
    cases n with
    | zero => rfl
    | succ n => simp [Nat.add_mul]
  rw [e]; ring

namespace P355401c2
open OMA.S_oeis_a355401_c2 Finset
variable (q : ℤ)

/-! ### The third conjecture, following the sketch of Lien-Hung Su in the entry -/

open Polynomial

noncomputable def qbP : ℕ → ℕ → ℤ[X]
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => qbP n k + X ^ (k + 1) * qbP n (k + 1)

lemma qbinom_eval : ∀ n k : ℕ, qbinom q n k = (qbP n k).eval q
  | 0, 0 => by simp [qbinom, qbP]
  | 0, _ + 1 => by simp [qbinom, qbP]
  | _ + 1, 0 => by simp [qbinom, qbP]
  | n + 1, k + 1 => by
    rw [qbinom, qbP, qbinom_eval n k, qbinom_eval n (k + 1)]; simp

lemma qbP_zero_right : ∀ n : ℕ, qbP n 0 = 1
  | 0 => by simp [qbP]
  | _ + 1 => by simp [qbP]

lemma qbP_gt : ∀ n k : ℕ, n < k → qbP n k = 0
  | 0, 0, h => absurd h (by omega)
  | 0, _ + 1, _ => by simp [qbP]
  | _ + 1, 0, h => absurd h (by omega)
  | n + 1, k + 1, h => by
    rw [qbP, qbP_gt n k (by omega), qbP_gt n (k + 1) (by omega)]; simp

lemma M_eval : ∀ n k : ℕ, M q (n + 1) (k + 1) = (qbP n k).eval q
  | 0, 0 => by simp [M, qbP]
  | 0, k + 1 => by simp [M, qbP]
  | n + 1, 0 => by
    rw [M, M_eval n 0, qbP_zero_right, qbP_zero_right]; simp [M]
  | n + 1, k + 1 => by
    rw [M, M_eval n k, M_eval n (k + 1), qbP]; simp

noncomputable def qn (m : ℕ) : ℤ[X] := ∑ t ∈ range m, X ^ t

noncomputable def qf : ℕ → ℤ[X]
  | 0 => 1
  | n + 1 => qf n * qn (n + 1)

lemma qf_succ (n : ℕ) : qf (n + 1) = qf n * qn (n + 1) := rfl

lemma qn_split (n k : ℕ) (hk : k ≤ n) : qn (k + 1) + X ^ (k + 1) * qn (n - k) = qn (n + 1) := by
  unfold qn
  rw [show n + 1 = (k + 1) + (n - k) by omega, sum_range_add (fun t => (X : ℤ[X]) ^ t) (k + 1) (n - k), mul_sum]
  simp only [pow_add]

lemma fact_id : ∀ n k : ℕ, k ≤ n → qbP n k * qf k * qf (n - k) = qf n
  | 0, 0, _ => by simp [qbP, qf]
  | n + 1, 0, _ => by simp [qbP_zero_right, qf]
  | 0, _ + 1, h => absurd h (by omega)
  | n + 1, k + 1, h => by
    have h1 := fact_id n k (by omega)
    have h2 : X ^ (k + 1) * qbP n (k + 1) * (qf k * qn (k + 1)) * qf (n - k) =
        X ^ (k + 1) * qf n * qn (n - k) := by
      rcases Nat.lt_or_ge k n with hkn | hkn
      · have h3 := fact_id n (k + 1) (by omega)
        obtain ⟨r, hr⟩ : ∃ r, n - k = r + 1 := ⟨n - k - 1, by omega⟩
        rw [show n - (k + 1) = r by omega, qf_succ k] at h3
        rw [hr, qf_succ r]
        linear_combination (X ^ (k + 1) * qn (r + 1)) * h3
      · have : k = n := by omega
        subst this
        simp [qbP_gt k (k + 1) (by omega), qn]
    have hs := qn_split n k (by omega)
    rw [qbP, show n + 1 - (k + 1) = n - k by omega, qf_succ n, qf_succ k]
    linear_combination (qn (k + 1)) * h1 + h2 + qf n * hs

lemma qf_eval_one : ∀ n : ℕ, (qf n).eval 1 = (n.factorial : ℤ)
  | 0 => by simp [qf]
  | n + 1 => by
    rw [qf, eval_mul, qf_eval_one n]
    simp [qn, eval_finsetSum, Nat.factorial_succ]; ring

lemma qf_ne (n : ℕ) : qf n ≠ 0 := by
  intro h
  have := qf_eval_one n
  rw [h, eval_zero] at this
  exact (Nat.factorial_pos n).ne' (by exact_mod_cast this.symm)

lemma prod_id (A B C : ℕ) (hCB : C ≤ B) (hBA : B ≤ A) :
    qbP A B * qbP B C = qbP A C * qbP (A - C) (B - C) := by
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (qf_ne C) (qf_ne (B - C))) (qf_ne (A - B)))
  have h1 := fact_id A B hBA
  have h2 := fact_id B C hCB
  have h3 := fact_id A C (by omega)
  have h4 := fact_id (A - C) (B - C) (by omega)
  rw [show A - C - (B - C) = A - B by omega] at h4
  linear_combination (qbP A B * qf (A - B)) * h2 + h1 - (qbP A C * qf C) * h4 - h3

lemma M_prod (c a b : ℕ) (hb : b ≤ a) :
    M q (c + 1 + a) (c + 1 + b) * M q (c + 1 + b) (c + 1) =
      M q (c + 1 + a) (c + 1) * qbinom q a b := by
  rw [show c + 1 + a = (c + a) + 1 by omega, show c + 1 + b = (c + b) + 1 by omega,
    M_eval, M_eval, M_eval, qbinom_eval, ← eval_mul, ← eval_mul,
    prod_id (c + a) (c + b) c (by omega) (by omega)]
  simp

lemma qbinom_self : ∀ n : ℕ, qbinom q n n = 1
  | 0 => by simp [qbinom]
  | n + 1 => by
    rw [qbinom, qbinom_self n, qbinom_eval, qbP_gt n (n + 1) (by omega)]; simp

def hq (d : ℕ) : ℤ := q ^ (d * d - d)

lemma second' (n k : ℕ) (hk : k ≤ n) : T q n k = hq q (n - k) * M q n k := by
  rw [(part_i q).2 n k hk, hq, Nat.sub_one_mul]

lemma first' (d : ℕ) : T q (d + 1) 1 = hq q d := (part_i q).1 d

lemma g_rec (m : ℕ) :
    ∑ i ∈ range (m + 1), qbinom q m i * g q i * hq q (m - i) = if m = 0 then 1 else 0 := by
  cases m with
  | zero => simp [g, qbinom, hq]
  | succ p =>
    rw [sum_range_succ, qbinom_self, Nat.sub_self, g]
    have e : ∑ i : Fin (p + 1), qbinom q (p + 1) i * g q i * T q (p + 1 + 1 - i) 1 =
        ∑ i ∈ range (p + 1), qbinom q (p + 1) i * g q i * hq q (p + 1 - i) := by
      rw [Fin.sum_univ_eq_sum_range (fun i => qbinom q (p + 1) i * g q i * T q (p + 1 + 1 - i) 1)]
      refine sum_congr rfl fun i hi => ?_
      simp only [mem_range] at hi
      rw [show p + 1 + 1 - i = (p + 1 - i) + 1 by omega, first']
    rw [e]
    simp [hq]

lemma core (k m : ℕ) :
    ∑ j ∈ range (k + m + 1), (if j ≤ k + m then T q (k + m) j else 0) * R q j k =
      if m = 0 then 1 else 0 := by
  rw [show k + m + 1 = k + (m + 1) by omega, sum_range_add]
  have z : ∑ j ∈ range k, (if j ≤ k + m then T q (k + m) j else 0) * R q j k = 0 :=
    sum_eq_zero fun j hj => by
      simp only [mem_range] at hj
      simp [R, show ¬ k ≤ j by omega]
  rw [z, zero_add]
  have e : ∀ i ∈ range (m + 1), (if k + i ≤ k + m then T q (k + m) (k + i) else 0) * R q (k + i) k =
      hq q (m - i) * g q i * (M q (k + m) (k + i) * M q (k + i) k) := by
    intro i hi
    simp only [mem_range] at hi
    rw [if_pos (by omega), second' q _ _ (by omega), R, if_pos (by omega),
      show k + m - (k + i) = m - i by omega, show k + i - k = i by omega]
    ring
  rw [sum_congr rfl e]
  cases k with
  | zero =>
    cases m with
    | zero => simp [hq, g, M]
    | succ p =>
      simp only [zero_add]
      refine sum_eq_zero fun i _ => ?_
      cases i <;> simp [M]
  | succ c =>
    have e2 : ∀ i ∈ range (m + 1), hq q (m - i) * g q i * (M q (c + 1 + m) (c + 1 + i) * M q (c + 1 + i) (c + 1)) =
        M q (c + 1 + m) (c + 1) * (qbinom q m i * g q i * hq q (m - i)) := by
      intro i hi
      simp only [mem_range] at hi
      rw [M_prod q c m i (by omega)]
      ring
    rw [sum_congr rfl e2, ← mul_sum, g_rec]
    split_ifs with hm
    · subst hm; simp [M_self]
    · simp

lemma mulR (N : ℕ) : Ttrunc q N * Rtrunc q N = 1 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  have h1 : ∑ j : Fin N, Ttrunc q N a j * Rtrunc q N j b =
      ∑ j ∈ range N, (if j ≤ (a : ℕ) then T q a j else 0) * R q j b := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => (if j ≤ (a : ℕ) then T q a j else 0) * R q j b) N]
    exact sum_congr rfl fun j _ => by simp [Ttrunc, Rtrunc]
  have h2 : ∑ j ∈ range N, (if j ≤ (a : ℕ) then T q a j else 0) * R q j b =
      ∑ j ∈ range ((a : ℕ) + 1), (if j ≤ (a : ℕ) then T q a j else 0) * R q j b := by
    symm
    apply sum_subset
    · intro j hj
      have := a.isLt
      simp only [mem_range] at hj ⊢
      omega
    · intro j _ hj
      simp only [mem_range] at hj
      simp [show ¬ j ≤ (a : ℕ) by omega]
  rw [h1, h2]
  by_cases hba : (b : ℕ) ≤ a
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hba
    rw [hm, core]
    simp [Fin.ext_iff, hm]
  · rw [sum_eq_zero fun j hj => by
      simp only [mem_range] at hj
      simp [R, show ¬ (b : ℕ) ≤ j by omega]]
    have : a ≠ b := fun h => hba (by rw [h])
    simp [this]

lemma part_ii : (∀ N : ℕ, (Ttrunc q N)⁻¹ = Rtrunc q N) ∧ ∀ n : ℕ, g q n = R q (n + 1) 1 := by
  refine ⟨fun N => Matrix.inv_eq_right_inv (mulR q N), fun n => ?_⟩
  rw [R, if_pos (by omega), M_col_one, Nat.add_sub_cancel]
  ring

end P355401c2

theorem OMA.solution : type_of% @OMA.S_oeis_a355401_c2.main :=
  ⟨P355401c2.part_i, P355401c2.part_ii⟩
