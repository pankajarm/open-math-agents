import OMAStatements.S_oeis_a302689_c2
import Mathlib

namespace OMA.P_oeis_a302689_c2
open OMA.S_oeis_a302689_c2

/-- Left column as a function of a natural row index (0 outside). -/
def P {N : ℕ} (x : Fin N → Fin 2 → Fin 2) (i : ℕ) : ℕ := if h : i < N then (x ⟨i, h⟩ 0 : ℕ) else 0
/-- Right column. -/
def Q {N : ℕ} (x : Fin N → Fin 2 → Fin 2) (i : ℕ) : ℕ := if h : i < N then (x ⟨i, h⟩ 1 : ℕ) else 0

/-- The condition of A258547 for two columns, in terms of the columns. -/
def G {N : ℕ} (x : Fin N → Fin 2 → Fin 2) : Prop :=
  ∀ i : ℕ, i + 2 < N → P x i + Q x (i + 1) ≤ P x (i + 1) + Q x (i + 2)

lemma entry0 {n : ℕ} (x : Fin (n + 1) → Fin 2 → Fin 2) (i : ℕ) : entry x i 0 = (P x i : ℤ) := by
  unfold entry P
  by_cases h : i < n + 1
  · rw [dif_pos ⟨h, by norm_num⟩, dif_pos h]; rfl
  · rw [dif_neg (fun hh => h hh.1), dif_neg h]; rfl

lemma entry1 {n : ℕ} (x : Fin (n + 1) → Fin 2 → Fin 2) (i : ℕ) : entry x i 1 = (Q x i : ℤ) := by
  unfold entry Q
  by_cases h : i < n + 1
  · rw [dif_pos ⟨h, by norm_num⟩, dif_pos h]; rfl
  · rw [dif_neg (fun hh => h hh.1), dif_neg h]; rfl

lemma good_iff {n : ℕ} (x : Fin (n + 1) → Fin 2 → Fin 2) : Good x ↔ G x := by
  unfold G
  constructor
  · rintro ⟨_, h2⟩ i hi
    have := h2 i (by simp; omega) 0 (by simp)
    simp only [zero_add, entry0, entry1] at this
    exact_mod_cast this
  · intro h
    refine ⟨?_, ?_⟩
    · intro i _ j hj; simp at hj
    · intro i hi j hj
      simp at hi hj
      subst hj
      simp only [zero_add, entry0, entry1]
      exact_mod_cast h i (by omega)

lemma P_cons {N : ℕ} (r : Fin 2 → Fin 2) (x : Fin N → Fin 2 → Fin 2) :
    P (Fin.cons r x : Fin (N + 1) → Fin 2 → Fin 2) 0 = (r 0 : ℕ) ∧
    ∀ i, P (Fin.cons r x : Fin (N + 1) → Fin 2 → Fin 2) (i + 1) = P x i := by
  refine ⟨by simp [P], ?_⟩
  intro i
  unfold P
  by_cases h : i < N
  · rw [dif_pos (by omega), dif_pos h]
    have : (⟨i + 1, by omega⟩ : Fin (N + 1)) = Fin.succ ⟨i, h⟩ := rfl
    rw [this, Fin.cons_succ]
  · rw [dif_neg (by omega), dif_neg h]

lemma Q_cons {N : ℕ} (r : Fin 2 → Fin 2) (x : Fin N → Fin 2 → Fin 2) :
    Q (Fin.cons r x : Fin (N + 1) → Fin 2 → Fin 2) 0 = (r 1 : ℕ) ∧
    ∀ i, Q (Fin.cons r x : Fin (N + 1) → Fin 2 → Fin 2) (i + 1) = Q x i := by
  refine ⟨by simp [Q], ?_⟩
  intro i
  unfold Q
  by_cases h : i < N
  · rw [dif_pos (by omega), dif_pos h]
    have : (⟨i + 1, by omega⟩ : Fin (N + 1)) = Fin.succ ⟨i, h⟩ := rfl
    rw [this, Fin.cons_succ]
  · rw [dif_neg (by omega), dif_neg h]

lemma G_cons {N : ℕ} (hN : 2 ≤ N) (r : Fin 2 → Fin 2) (x : Fin N → Fin 2 → Fin 2) :
    G (Fin.cons r x : Fin (N + 1) → Fin 2 → Fin 2) ↔
      (G x ∧ (r 0 : ℕ) + Q x 0 ≤ P x 0 + Q x 1) := by
  obtain ⟨p0, ps⟩ := P_cons r x
  obtain ⟨q0, qs⟩ := Q_cons r x
  unfold G
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro i hi
      have := h (i + 1) (by omega)
      rw [ps, qs, ps, qs] at this
      exact this
    · have := h 0 (by omega)
      rw [p0, qs, ps, qs] at this
      exact this
  · rintro ⟨h1, h2⟩ i hi
    rcases i with _ | i
    · rw [p0, qs, ps, qs]; exact h2
    · rw [ps, qs, ps, qs]; exact h1 i (by omega)

lemma P_le {N : ℕ} (x : Fin N → Fin 2 → Fin 2) (i : ℕ) : P x i ≤ 1 := by
  unfold P; split_ifs <;> omega
lemma Q_le {N : ℕ} (x : Fin N → Fin 2 → Fin 2) (i : ℕ) : Q x i ≤ 1 := by
  unfold Q; split_ifs <;> omega

open Classical in
/-- Number of admissible two-column arrays with N rows, first pair sum s and top right cell q. -/
noncomputable def F (N s q : ℕ) : ℕ :=
  ∑ x : Fin N → Fin 2 → Fin 2, if G x ∧ P x 0 + Q x 1 = s ∧ Q x 0 = q then 1 else 0

open Classical in
lemma pick (A : Prop) (S Qv : ℕ) (hS : S < 3) (hQ : Qv < 2) (f : ℕ → ℕ → ℕ) :
    (∑ s ∈ Finset.range 3, ∑ q ∈ Finset.range 2,
      f s q * (if A ∧ S = s ∧ Qv = q then 1 else 0)) = if A then f S Qv else 0 := by
  by_cases hA : A
  · interval_cases S <;> interval_cases Qv <;> simp [Finset.sum_range_succ, hA]
  · simp [hA]

open Classical in
lemma step (N : ℕ) (hN : 2 ≤ N) (s' q' : ℕ) :
    F (N + 1) s' q' = ∑ a : Fin 2, ∑ b : Fin 2, (if (b : ℕ) = q' then 1 else 0) *
      ∑ s ∈ Finset.range 3, ∑ q ∈ Finset.range 2,
        (if (a : ℕ) + q = s' ∧ s' ≤ s then 1 else 0) * F N s q := by
  unfold F
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (N + 1) => Fin 2 → Fin 2)), Fintype.sum_prod_type]
  rw [← Equiv.sum_comp (finTwoArrowEquiv (Fin 2)).symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have key : ∀ x : Fin N → Fin 2 → Fin 2,
      (if G ((Fin.consEquiv (fun _ : Fin (N + 1) => Fin 2 → Fin 2)) ((finTwoArrowEquiv (Fin 2)).symm (a, b), x)) ∧
          P ((Fin.consEquiv (fun _ : Fin (N + 1) => Fin 2 → Fin 2)) ((finTwoArrowEquiv (Fin 2)).symm (a, b), x)) 0 +
            Q ((Fin.consEquiv (fun _ : Fin (N + 1) => Fin 2 → Fin 2)) ((finTwoArrowEquiv (Fin 2)).symm (a, b), x)) 1 = s' ∧
          Q ((Fin.consEquiv (fun _ : Fin (N + 1) => Fin 2 → Fin 2)) ((finTwoArrowEquiv (Fin 2)).symm (a, b), x)) 0 = q'
        then 1 else 0) =
      (if (b : ℕ) = q' then 1 else 0) * ∑ s ∈ Finset.range 3, ∑ q ∈ Finset.range 2,
        (if (a : ℕ) + q = s' ∧ s' ≤ s then 1 else 0) *
          (if G x ∧ P x 0 + Q x 1 = s ∧ Q x 0 = q then 1 else 0) := by
    intro x
    have hS : P x 0 + Q x 1 < 3 := by have := P_le x 0; have := Q_le x 1; omega
    have hQ : Q x 0 < 2 := by have := Q_le x 0; omega
    rw [pick (G x) _ _ hS hQ]
    have e : (Fin.consEquiv (fun _ : Fin (N + 1) => Fin 2 → Fin 2)) ((finTwoArrowEquiv (Fin 2)).symm (a, b), x)
        = (Fin.cons ((finTwoArrowEquiv (Fin 2)).symm (a, b)) x : Fin (N + 1) → Fin 2 → Fin 2) := rfl
    rw [e, G_cons hN, (P_cons _ x).1, (Q_cons _ x).1, (Q_cons _ x).2]
    have r0 : ((finTwoArrowEquiv (Fin 2)).symm (a, b)) 0 = a := rfl
    have r1 : ((finTwoArrowEquiv (Fin 2)).symm (a, b)) 1 = b := rfl
    rw [r0, r1]
    by_cases hG : G x <;> by_cases hb : (b : ℕ) = q' <;> simp only [hG, hb, true_and, false_and,
      and_true, and_false, if_true, if_false, one_mul, zero_mul]
    all_goals first | rfl | (split_ifs <;> first | rfl | omega)
  rw [Finset.sum_congr rfl (fun x _ => key x), ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.mul_sum]

lemma G_two (x : Fin 2 → Fin 2 → Fin 2) : G x := by
  intro i hi; omega

open Classical in
lemma base (s q : ℕ) : F 2 s q =
    ∑ x : Fin 2 → Fin 2 → Fin 2, if (x 0 0 : ℕ) + (x 1 1 : ℕ) = s ∧ (x 0 1 : ℕ) = q then 1 else 0 := by
  unfold F
  refine Finset.sum_congr rfl fun x _ => ?_
  have h1 : P x 0 = (x 0 0 : ℕ) := by simp [P]
  have h2 : Q x 1 = (x 1 1 : ℕ) := by simp [Q]
  have h3 : Q x 0 = (x 0 1 : ℕ) := by simp [Q]
  simp only [G_two x, true_and, h1, h2, h3]

lemma closed (L : ℕ) (hL : 1 ≤ L) : ∀ q, q < 2 →
    F (L + 1) 0 q + 2 * L + 4 = 4 * 2 ^ L ∧ F (L + 1) 1 q + 4 = 4 * 2 ^ L ∧ F (L + 1) 2 q = 2 := by
  induction L, hL using Nat.le_induction with
  | base =>
    intro q hq
    interval_cases q <;> refine ⟨?_, ?_, ?_⟩ <;> rw [base] <;> decide
  | succ L hL ih =>
    intro q hq
    have i0 := ih 0 (by norm_num)
    have i1 := ih 1 (by norm_num)
    have hp : 2 ^ (L + 1) = 2 * 2 ^ L := by ring
    refine ⟨?_, ?_, ?_⟩ <;> rw [step (L + 1) (by omega)] <;>
      interval_cases q <;>
      simp [Fin.sum_univ_two, Finset.sum_range_succ] <;> omega

open Classical in
lemma total (m : ℕ) (hm : 1 ≤ m) : hardin m 1 + 4 * m + 12 = 16 * 2 ^ m := by
  have h1 : hardin m 1 = ∑ s ∈ Finset.range 3, ∑ q ∈ Finset.range 2, F (m + 1) s q := by
    unfold hardin F
    rw [Finset.card_filter]
    have key : ∀ x : Fin (m + 1) → Fin 2 → Fin 2, (if Good x then 1 else 0) =
        ∑ s ∈ Finset.range 3, ∑ q ∈ Finset.range 2,
          (fun _ _ => 1) s q * (if G x ∧ P x 0 + Q x 1 = s ∧ Q x 0 = q then 1 else 0) := by
      intro x
      have hS : P x 0 + Q x 1 < 3 := by have := P_le x 0; have := Q_le x 1; omega
      have hQ : Q x 0 < 2 := by have := Q_le x 0; omega
      rw [pick (G x) _ _ hS hQ]
      by_cases h : G x
      · rw [if_pos ((good_iff x).2 h), if_pos h]
      · rw [if_neg (fun hh => h ((good_iff x).1 hh)), if_neg h]
    rw [Finset.sum_congr rfl (fun x _ => key x), Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp
  have c0 := closed m hm 0 (by norm_num)
  have c1 := closed m hm 1 (by norm_num)
  rw [h1]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  omega

theorem main' : ∀ n : ℕ, 4 < n → a n = (A258547 (n - 4) : ℤ) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have h := total m (by omega)
  have h' : ((hardin m 1 : ℕ) : ℤ) + 4 * m + 12 = 16 * 2 ^ m := by exact_mod_cast h
  unfold a A258547
  simp only [Nat.add_sub_cancel]
  push_cast
  rw [pow_add]
  linarith

end OMA.P_oeis_a302689_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a302689_c2.main :=
  OMA.P_oeis_a302689_c2.main'
