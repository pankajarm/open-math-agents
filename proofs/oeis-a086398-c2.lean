import OMAStatements.S_oeis_a086398_c2
import Mathlib

/-
Route. Statement 2 (the bound) is the proof of oeis-a086398 on main by @SulkBash (pull request 43311),
copied with credit and moved into this namespace: every term is odd, so a(n+1) - a(n) = 4 if n is a
term and 2 otherwise; a(n) = 2n - 1 + 2K with K the number of terms below n; a two-state invariant
for the error by strong induction; strictness since sqrt 3 is irrational.
Statement 1 (new): let x(j) = 1 if j is a term and 0 otherwise, and P m = [x 1, ..., x m]. Since
a(N+1) is a term, the numbers strictly between a(N+1) and a(N+2) are not, and
a(N+2) - a(N+1) = 4 or 2 as x(N+1) = 1 or 0, the letters of x at a(N+1), ..., a(N+2) - 1 are
sigma(x(N+1)). Hence sigma(P N) = P (a(N+1) - 1) (the idea of Fokkink and Joshi, Section 2), and by
induction every iterate `iter k` is a prefix P L of x with L > k; so w j = x j.
-/

namespace OMA.P_oeis_a086398_c2

open OMA.S_oeis_a086398_c2

lemma a_one : a 1 = 1 := by rw [a]

lemma a_succ (n : ℕ) : a (n + 2) =
    if ¬ (∃ k : Fin (n + 1), a (k.val + 1) = n + 2) ∧ (∃ k : Fin (n + 1), a (k.val + 1) = n + 1)
    then a (n + 1) + 4 else a (n + 1) + 2 := by
  rw [a]

lemma step (n : ℕ) : a (n + 2) = a (n + 1) + 2 ∨ a (n + 2) = a (n + 1) + 4 := by
  rw [a_succ]; split_ifs <;> simp

lemma odd_a (n : ℕ) : a (n + 1) % 2 = 1 := by
  induction n with
  | zero => simp [a_one]
  | succ n ih => show a (n + 2) % 2 = 1; rcases step n with h | h <;> omega

lemma ge_a (n : ℕ) : 2 * n + 1 ≤ a (n + 1) := by
  induction n with
  | zero => simp [a_one]
  | succ n ih => show 2 * (n + 1) + 1 ≤ a (n + 2); rcases step n with h | h <;> omega

lemma mono : StrictMono fun n => a (n + 1) :=
  strictMono_nat_of_lt_succ fun n => by rcases step n with h | h <;> simp only [h] <;> omega

/-- `m` is a term of the sequence. -/
def S (m : ℕ) : Prop := ∃ k, a (k + 1) = m

lemma S_one : S 1 := ⟨0, a_one⟩

open Classical in
lemma rec_a (n : ℕ) : a (n + 2) = a (n + 1) + if S (n + 1) then 4 else 2 := by
  rw [a_succ]
  by_cases h : S (n + 1)
  · obtain ⟨k, hk⟩ := h
    have hkn : k < n + 1 := by have := ge_a k; omega
    have h1 : ¬ ∃ j : Fin (n + 1), a (j.val + 1) = n + 2 := by
      rintro ⟨j, hj⟩; have := odd_a j; have := odd_a k; omega
    rw [if_pos ⟨h1, ⟨k, hkn⟩, hk⟩, if_pos (show S (n + 1) from ⟨k, hk⟩)]
  · rw [if_neg (fun h' => h (show S (n + 1) from ⟨_, h'.2.choose_spec⟩)), if_neg h]

lemma not_S {j m : ℕ} (h1 : a (j + 1) < m) (h2 : m < a (j + 2)) : ¬ S m := by
  rintro ⟨i, rfl⟩
  have := mono.lt_iff_lt.1 h1
  have := mono.lt_iff_lt.1 h2
  omega

/-- The counting identity: if `a (j+1) ≤ m+1 < a (j+2)` then `a (m+2) = 2m + 2j + 5`. -/
lemma count_eq (m : ℕ) : ∀ j, a (j + 1) ≤ m + 1 → m + 1 < a (j + 2) → a (m + 2) = 2 * m + 2 * j + 5 := by
  induction m with
  | zero =>
    intro j h1 _
    have := ge_a j
    obtain rfl : j = 0 := by omega
    rw [rec_a, if_pos S_one, a_one]
  | succ m ih =>
    intro j h1 h2
    rw [rec_a]
    rcases Nat.lt_or_ge (a (j + 1)) (m + 2) with h | h
    · rw [if_neg (not_S (by omega) h2), ih j (by omega) (by omega)]; ring
    · have hj : a (j + 1) = m + 2 := by omega
      rw [if_pos (show S (m + 2) from ⟨j, hj⟩)]
      obtain _ | j := j
      · rw [a_one] at hj; omega
      · have hlt : a (j + 1) < a (j + 1 + 1) := mono (Nat.lt_succ_self j)
        have h22 : a (j + 2) = a (j + 1 + 1) := rfl
        rw [ih j (by omega) (by omega)]; ring

lemma exists_j (m : ℕ) : ∃ j, j ≤ m ∧ a (j + 1) ≤ m + 1 ∧ m + 1 < a (j + 2) := by
  classical
  have hex : ∃ i, m + 1 < a (i + 1) := ⟨m + 1, by have := ge_a (m + 1); omega⟩
  have h0 : Nat.find hex ≠ 0 := by
    intro h; have := Nat.find_spec hex; rw [h, a_one] at this; omega
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have hlt : ¬ m + 1 < a (j + 1) := Nat.find_min hex (by omega)
  have hsp := Nat.find_spec hex
  rw [hj] at hsp
  have := ge_a j
  exact ⟨j, by omega, by omega, hsp⟩

/-- The error term. -/
noncomputable def e (n : ℕ) : ℝ := (n : ℝ) * (1 + Real.sqrt 3) - (a n : ℝ)

lemma inv (N : ℕ) (hN : 1 ≤ N) :
    (S N → 2 - Real.sqrt 3 ≤ e N ∧ e N ≤ 2 + Real.sqrt 3) ∧
    (¬ S N → -1 ≤ e N ∧ e N ≤ 3) := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs1 : 1 < Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs2 : Real.sqrt 3 < 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  obtain _ | _ | m := N
  · omega
  · refine ⟨fun _ => ?_, fun h => absurd S_one h⟩
    have h1 : e 1 = Real.sqrt 3 := by simp [e, a_one]
    rw [h1]; constructor <;> linarith
  · obtain ⟨j, hjm, h1, h2⟩ := exists_j m
    have hc := count_eq m j h1 h2
    have hr := rec_a j
    obtain ⟨ih1, ih0⟩ := ih (j + 1) (by omega) (by omega)
    obtain ⟨t, ht⟩ : ∃ t, m + 1 = a (j + 1) + t := ⟨m + 1 - a (j + 1), by omega⟩
    have key : e (m + 2) = 1 + (Real.sqrt 3 - 1) * (1 + t) - (Real.sqrt 3 - 1) * e (j + 1) := by
      have hc' : (a (m + 2) : ℝ) = 2 * m + 2 * j + 5 := by exact_mod_cast hc
      have ht' : (m : ℝ) + 1 = a (j + 1) + t := by exact_mod_cast ht
      simp only [e, hc']; push_cast; linear_combination ((j : ℝ) + 1) * hs + (Real.sqrt 3 - 1) * ht'
    by_cases hS : S (j + 1)
    · obtain ⟨u1, u2⟩ := ih1 hS
      rw [if_pos hS] at hr
      have ht3 : t ≤ 3 := by omega
      rcases Nat.lt_or_ge t 3 with htl | htl
      · have hnS : ¬ S (m + 2) := not_S (j := j) (by omega) (by omega)
        refine ⟨fun h => absurd h hnS, fun _ => ?_⟩
        have tr : (t : ℝ) ≤ 2 := by exact_mod_cast (by omega : t ≤ 2)
        have t0 : (0 : ℝ) ≤ t := t.cast_nonneg
        rw [key]
        constructor
        · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Real.sqrt 3 - 1) (by linarith : 0 ≤ 2 + Real.sqrt 3 - e (j + 1)),
            mul_nonneg (by linarith : (0 : ℝ) ≤ Real.sqrt 3 - 1) t0]
        · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Real.sqrt 3 - 1) (by linarith : 0 ≤ e (j + 1) - (2 - Real.sqrt 3)),
            mul_nonneg (by linarith : (0 : ℝ) ≤ Real.sqrt 3 - 1) (by linarith : (0 : ℝ) ≤ 2 - t)]
      · have hS' : S (m + 2) := show ∃ k, _ from ⟨j + 1, by rw [show j + 1 + 1 = j + 2 from rfl]; omega⟩
        refine ⟨fun _ => ?_, fun h => absurd hS' h⟩
        have t3 : (t : ℝ) = 3 := by exact_mod_cast (by omega : t = 3)
        rw [key, t3]
        constructor
        · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Real.sqrt 3 - 1) (by linarith : 0 ≤ 2 + Real.sqrt 3 - e (j + 1))]
        · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Real.sqrt 3 - 1) (by linarith : 0 ≤ e (j + 1) - (2 - Real.sqrt 3))]
    · obtain ⟨u1, u2⟩ := ih0 hS
      rw [if_neg hS] at hr
      rcases Nat.lt_or_ge t 1 with htl | htl
      · have hnS : ¬ S (m + 2) := not_S (j := j) (by omega) (by omega)
        refine ⟨fun h => absurd h hnS, fun _ => ?_⟩
        have t0 : (t : ℝ) = 0 := by exact_mod_cast (by omega : t = 0)
        rw [key, t0]
        constructor
        · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Real.sqrt 3 - 1) (by linarith : 0 ≤ 3 - e (j + 1))]
        · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Real.sqrt 3 - 1) (by linarith : 0 ≤ e (j + 1) + 1)]
      · have hS' : S (m + 2) := show ∃ k, _ from ⟨j + 1, by rw [show j + 1 + 1 = j + 2 from rfl]; omega⟩
        refine ⟨fun _ => ?_, fun h => absurd hS' h⟩
        have t1 : (t : ℝ) = 1 := by exact_mod_cast (by omega : t = 1)
        rw [key, t1]
        constructor
        · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Real.sqrt 3 - 1) (by linarith : 0 ≤ 3 - e (j + 1))]
        · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Real.sqrt 3 - 1) (by linarith : 0 ≤ e (j + 1) + 1)]


theorem bound : ∀ n : ℕ, 1 ≤ n →
      (-1 : ℝ) < (n : ℝ) * (1 + Real.sqrt 3) - (a n : ℝ) ∧
      (n : ℝ) * (1 + Real.sqrt 3) - (a n : ℝ) < 4 := by
  intro n hn
  have hs2 : Real.sqrt 3 < 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hne : e n ≠ -1 := by
    intro h
    have hirr : Irrational (Real.sqrt 3 * n) := by
      have := (Nat.prime_three.irrational_sqrt).mul_natCast (m := n) (by omega)
      simpa using this
    apply hirr.ne_int ((a n : ℤ) - n - 1)
    simp only [e] at h; push_cast; linarith
  obtain ⟨h1, h0⟩ := inv n hn
  by_cases hS : S n
  · obtain ⟨u1, u2⟩ := h1 hS
    simp only [e] at u1 u2 hne
    constructor <;> [skip; linarith]
    have := Real.sqrt_nonneg 3; nlinarith
  · obtain ⟨u1, u2⟩ := h0 hS
    simp only [e] at u1 u2 hne
    exact ⟨lt_of_le_of_ne u1 (Ne.symm hne), by linarith⟩

/-! ### Statement 1: the terms are the positions of 1 in the fixed point -/

open Classical in
/-- Indicator of the terms. -/
noncomputable def x (j : ℕ) : ℕ := if S j then 1 else 0

/-- The prefix `[x 1, ..., x m]`. -/
noncomputable def P (m : ℕ) : List ℕ := (List.range m).map (fun i => x (i + 1))

lemma P_add (m k : ℕ) : P (m + k) = P m ++ (List.range k).map (fun i => x (m + 1 + i)) := by
  unfold P
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp]
  congr 1
  omega

lemma x_term (k : ℕ) : x (a (k + 1)) = 1 := by
  simp [x, show S (a (k + 1)) from ⟨k, rfl⟩]

lemma x_gap {j m : ℕ} (h1 : a (j + 1) < m) (h2 : m < a (j + 2)) : x m = 0 := by
  simp [x, not_S h1 h2]

lemma flat_P (N : ℕ) : (P N).flatMap sigma = P (a (N + 1) - 1) := by
  induction N with
  | zero => simp [P, a_one]
  | succ N ih =>
    have hP : P (N + 1) = P N ++ [x (N + 1)] := by
      rw [P_add]; simp
    rw [hP, List.flatMap_append, ih, rec_a N]
    have hA : 1 ≤ a (N + 1) := by have := ge_a N; omega
    have hx1 : x (a (N + 1)) = 1 := x_term N
    by_cases hS : S (N + 1)
    · rw [if_pos hS, show a (N + 1) + 4 - 1 = (a (N + 1) - 1) + 4 by omega, P_add]
      have hxN : x (N + 1) = 1 := by simp [x, hS]
      have hr : a (N + 2) = a (N + 1) + 4 := by rw [rec_a N, if_pos hS]
      have g1 := x_gap (j := N) (m := a (N + 1) + 1) (by omega) (by omega)
      have g2 := x_gap (j := N) (m := a (N + 1) + 2) (by omega) (by omega)
      have g3 := x_gap (j := N) (m := a (N + 1) + 3) (by omega) (by omega)
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hxN]
      congr 1
      simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons,
        List.map_nil, List.cons_append, List.nil_append]
      rw [show a (N + 1) - 1 + 1 = a (N + 1) by omega, Nat.add_zero, hx1, g1, g2, g3]
      rfl
    · rw [if_neg hS, show a (N + 1) + 2 - 1 = (a (N + 1) - 1) + 2 by omega, P_add]
      have hxN : x (N + 1) = 0 := by simp [x, hS]
      have hr : a (N + 2) = a (N + 1) + 2 := by rw [rec_a N, if_neg hS]
      have g1 := x_gap (j := N) (m := a (N + 1) + 1) (by omega) (by omega)
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hxN]
      congr 1
      simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons,
        List.map_nil, List.cons_append, List.nil_append]
      rw [show a (N + 1) - 1 + 1 = a (N + 1) by omega, Nat.add_zero, hx1, g1]
      rfl

lemma iter_P (k : ℕ) : ∃ L, iter k = P L ∧ k + 1 ≤ L := by
  induction k with
  | zero =>
    refine ⟨1, ?_, le_rfl⟩
    have : x 1 = 1 := by simp [x, S_one]
    simp [iter, P, this]
  | succ k ih =>
    obtain ⟨L, hL, hk⟩ := ih
    refine ⟨a (L + 1) - 1, ?_, ?_⟩
    · have e : iter (k + 1) = (iter k).flatMap sigma := by
        unfold iter
        rw [Function.iterate_succ_apply']
      rw [e, hL, flat_P]
    · have := ge_a L
      omega

theorem positions : ∀ j : ℕ, 1 ≤ j → ((∃ n : ℕ, 1 ≤ n ∧ a n = j) ↔ w j = 1) := by
  intro j hj
  obtain ⟨L, hL, hk⟩ := iter_P j
  have hw : w j = x j := by
    unfold w
    rw [hL, P, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
    simp only [Option.map_some, Option.getD_some]
    congr 1
    omega
  rw [hw]
  constructor
  · rintro ⟨n, hn, rfl⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    exact x_term k
  · intro h
    have hS : S j := by
      by_contra hc
      simp [x, hc] at h
    obtain ⟨k, hk⟩ := hS
    exact ⟨k + 1, by omega, hk⟩

end OMA.P_oeis_a086398_c2

open OMA.P_oeis_a086398_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a086398_c2.main :=
  ⟨positions, bound⟩
