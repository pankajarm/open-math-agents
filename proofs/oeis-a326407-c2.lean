import OMAStatements.S_oeis_a326407_c2
import Mathlib

namespace A326407Proof
open OMA.S_oeis_a326407_c2

theorem val_lower {i j : ℕ} (h : j ≤ i) : val i j = i ^ 2 + j + 1 := by simp [val, h]

theorem val_upper {i j : ℕ} (h : i ≤ j) : val i j + i = (j + 1) ^ 2 := by
  unfold val
  split_ifs with h'
  · have : i = j := le_antisymm h h'
    subst this; ring
  · have : i ≤ (j + 1) ^ 2 := by nlinarith
    omega

theorem val_parity (i j : ℕ) : val i j % 2 = (i + j + 1) % 2 := by
  have hsq : ∀ x : ℕ, x ^ 2 % 2 = x % 2 := by
    intro x; rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [pow_two, Nat.mul_mod, h]
  rcases le_total j i with h | h
  · rw [val_lower h]; have := hsq i; omega
  · have h1 := val_upper h; have := hsq (j + 1); omega

theorem val_eq_two {i j : ℕ} (h : val i j = 2) : i = 1 ∧ j = 0 := by
  rcases le_total j i with h' | h'
  · rw [val_lower h'] at h
    have : i ≤ 1 := by nlinarith
    interval_cases i <;> omega
  · have h1 := val_upper h'
    rcases Nat.eq_or_lt_of_le h' with e | e
    · subst e; rw [val_lower le_rfl] at h; have : i ≤ 1 := by nlinarith
      interval_cases i <;> omega
    · nlinarith

theorem val_pos (n : ℕ) (hn : 1 ≤ n) : val (pos n).1 (pos n).2 = n := by
  have h1 := Nat.sqrt_le' (n - 1)
  have h2 := Nat.lt_succ_sqrt' (n - 1)
  unfold pos
  generalize Nat.sqrt (n - 1) = s at *
  have h3 : (s + 1) ^ 2 = s ^ 2 + 2 * s + 1 := by ring
  rw [Nat.succ_eq_add_one, h3] at h2
  split_ifs with h
  · simp only; rw [val_lower h]; omega
  · simp only
    have := val_upper (i := 2 * s - (n - 1 - s ^ 2)) (j := s) (by omega)
    rw [h3] at this; omega

/-- The neighbours of `c` of the parity that can carry an odd value. -/
def F (c : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  if (c.1 + c.2) % 2 = 1 then {(c.1 - 1, c.2), (c.1 + 1, c.2), (c.1, c.2 - 1), (c.1, c.2 + 1)}
  else {(c.1 - 1, c.2 - 1), (c.1 - 1, c.2 + 1), (c.1 + 1, c.2 - 1), (c.1 + 1, c.2 + 1)}

def Q (c : ℕ × ℕ) : Finset (ℕ × ℕ) := (nbrs c).filter (fun d => (val d.1 d.2).Prime)

theorem mem_nbrs {c d : ℕ × ℕ} : d ∈ nbrs c ↔
    d.1 < c.1 + 2 ∧ d.2 < c.2 + 2 ∧ c.1 ≤ d.1 + 1 ∧ c.2 ≤ d.2 + 1 ∧ ¬ (d.1 = c.1 ∧ d.2 = c.2) := by
  obtain ⟨c1, c2⟩ := c; obtain ⟨d1, d2⟩ := d
  simp [nbrs, Finset.mem_filter, Finset.mem_product, and_assoc]

theorem mem_nbrs' {i j x y : ℕ} : (x, y) ∈ nbrs (i, j) ↔
    x < i + 2 ∧ y < j + 2 ∧ i ≤ x + 1 ∧ j ≤ y + 1 ∧ ¬ (x = i ∧ y = j) := mem_nbrs

theorem sub_F {c d : ℕ × ℕ} (hd : d ∈ nbrs c) (hp : (d.1 + d.2) % 2 = 0) : d ∈ F c := by
  obtain ⟨c1, c2⟩ := c; obtain ⟨d1, d2⟩ := d
  rw [mem_nbrs] at hd
  simp only at hd hp
  unfold F
  split_ifs with h
  · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; simp only at h; omega
  · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; simp only at h; omega

theorem Q_sub (c : ℕ × ℕ) : Q c ⊆ insert (1, 0) (F c) := by
  intro d hd
  simp only [Q, Finset.mem_filter] at hd
  rcases hd.2.eq_two_or_odd with h | h
  · obtain ⟨h1, h2⟩ := val_eq_two h
    rw [Finset.mem_insert]; left; obtain ⟨d1, d2⟩ := d; simp only at h1 h2; simp [h1, h2]
  · rw [Finset.mem_insert]; right
    apply sub_F hd.1
    have := val_parity d.1 d.2; omega

theorem Q_sub' (c : ℕ × ℕ) (h : (1, 0) ∉ nbrs c) : Q c ⊆ F c := by
  intro d hd
  have h1 := Q_sub c hd
  rw [Finset.mem_insert] at h1
  rcases h1 with e | e
  · subst e; simp only [Q, Finset.mem_filter] at hd; exact absurd hd.1 h
  · exact e

theorem card_F (c : ℕ × ℕ) : (F c).card ≤ 4 := by
  unfold F; split_ifs <;> exact Finset.card_le_four

theorem card_Q (c : ℕ × ℕ) : (Q c).card ≤ 5 := by
  have h1 := Finset.card_le_card (Q_sub c)
  have h2 := Finset.card_insert_le (1, 0) (F c)
  have h3 := card_F c
  omega

theorem a_eq (n : ℕ) : a n = if n.Prime then -1 else ((Q (pos n)).card : ℤ) := rfl

theorem near_two {c : ℕ × ℕ} (h : (1, 0) ∈ nbrs c) : c.1 ≤ 2 ∧ c.2 ≤ 1 := by
  rw [mem_nbrs] at h; simp only at h; omega

theorem pos6 : pos 6 = (2, 1) := by
  have : Nat.sqrt 5 = 2 := by
    have := Nat.sqrt_add_eq' (a := 1) 2 (by norm_num); simpa using this
  simp [pos, this]

theorem part2 (n : ℕ) (hn : 1 ≤ n) (h5 : a n = 5) : n = 6 := by
  have hv := val_pos n hn
  rw [a_eq] at h5
  split_ifs at h5 with hpr
  have hc : (Q (pos n)).card = 5 := by exact_mod_cast h5
  have hin : (1, 0) ∈ nbrs (pos n) := by
    by_contra hno
    have := (Finset.card_le_card (Q_sub' _ hno)).trans (card_F _)
    omega
  obtain ⟨h1, h2⟩ := near_two hin
  rcases hpos : pos n with ⟨i, j⟩
  rw [hpos] at hv hc hin h1 h2
  simp only at h1 h2 hv
  interval_cases i <;> interval_cases j <;> revert hc hin hpr <;> rw [← hv] <;> decide

theorem twin_of_four (n N : ℕ) (hn : (N + 3) ^ 2 + 7 ≤ n) (h4 : a n = 4) :
    ∃ p, N < p ∧ p.Prime ∧ (p + 2).Prime := by
  have hN : N ≤ (N + 3) ^ 2 := by nlinarith
  have hv := val_pos n (by omega)
  rw [a_eq] at h4
  split_ifs at h4 with hpr
  have hc : (Q (pos n)).card = 4 := by exact_mod_cast h4
  rcases hpos : pos n with ⟨i, j⟩
  rw [hpos] at hv hc
  simp only at hv
  have hno : (1, 0) ∉ nbrs (i, j) := by
    intro hin
    obtain ⟨h1, h2⟩ := near_two hin
    simp only at h1 h2
    interval_cases i <;> interval_cases j <;> simp [val] at hv <;> omega
  have hsub := Q_sub' _ hno
  have heq : Q (i, j) = F (i, j) :=
    Finset.eq_of_subset_of_card_le hsub (by have := card_F (i, j); omega)
  have hall : ∀ d ∈ F (i, j), d ∈ nbrs (i, j) ∧ (val d.1 d.2).Prime := by
    intro d hd; rw [← heq] at hd; simpa [Q, Finset.mem_filter] using hd
  by_cases hpar : (i + j) % 2 = 1
  · have hF : ∀ d, d = (i - 1, j) ∨ d = (i + 1, j) ∨ d = (i, j - 1) ∨ d = (i, j + 1) → d ∈ F (i, j) := by
      intro d hd; simp only [F, hpar, if_true]; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    obtain ⟨n1, p1⟩ := hall _ (hF (i - 1, j) (Or.inl rfl))
    obtain ⟨n2, p2⟩ := hall _ (hF (i + 1, j) (Or.inr (Or.inl rfl)))
    obtain ⟨n3, p3⟩ := hall _ (hF (i, j - 1) (Or.inr (Or.inr (Or.inl rfl))))
    obtain ⟨n4, p4⟩ := hall _ (hF (i, j + 1) (Or.inr (Or.inr (Or.inr rfl))))
    rw [mem_nbrs'] at n1 n3; simp only at p1 p2 p3 p4
    rcases Nat.lt_or_gt_of_ne (show j ≠ i by omega) with hji | hij
    · rw [val_lower (by omega)] at p3 p4
      rw [val_lower (by omega)] at hv
      refine ⟨i ^ 2 + (j - 1) + 1, by omega, p3, ?_⟩
      have : i ^ 2 + (j - 1) + 1 + 2 = i ^ 2 + (j + 1) + 1 := by omega
      rw [this]; exact p4
    · have e1 := val_upper (i := i - 1) (j := j) (by omega)
      have e2 := val_upper (i := i + 1) (j := j) (by omega)
      have e3 := val_upper (i := i) (j := j) (by omega)
      refine ⟨val (i + 1) j, by omega, p2, ?_⟩
      have : val (i + 1) j + 2 = val (i - 1) j := by omega
      rw [this]; exact p1
  · have hF : ∀ d, d = (i - 1, j - 1) ∨ d = (i - 1, j + 1) ∨ d = (i + 1, j - 1) ∨ d = (i + 1, j + 1) →
        d ∈ F (i, j) := by
      intro d hd; simp only [F, hpar, if_false]; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    obtain ⟨n1, p1⟩ := hall _ (hF _ (Or.inl rfl))
    obtain ⟨n2, p2⟩ := hall _ (hF _ (Or.inr (Or.inl rfl)))
    obtain ⟨n3, p3⟩ := hall _ (hF _ (Or.inr (Or.inr (Or.inl rfl))))
    obtain ⟨n4, p4⟩ := hall _ (hF _ (Or.inr (Or.inr (Or.inr rfl))))
    rw [mem_nbrs'] at n1; simp only at p1 p2 p3 p4
    have hi : 1 ≤ i ∧ 1 ≤ j := by
      by_contra hcon
      have hpv := val_parity (i - 1) (j - 1)
      rcases p1.eq_two_or_odd with h2 | h2
      · obtain ⟨a1, a2⟩ := val_eq_two h2
        obtain rfl : i = 2 := by omega
        have : j ≤ 1 := by omega
        interval_cases j <;> simp [val] at hv <;> omega
      · omega
    rcases (show j + 2 ≤ i ∨ i + 2 ≤ j ∨ i = j by omega) with h | h | h
    · rw [val_lower (by omega)] at p1 p2
      rw [val_lower (by omega)] at hv
      refine ⟨(i - 1) ^ 2 + (j - 1) + 1, ?_, p1, ?_⟩
      · obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
        simp only [Nat.add_sub_cancel] at hv ⊢
        have hm : m ≤ m ^ 2 := by nlinarith
        have x1 : (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
        have x2 : (N + 3) ^ 2 = N ^ 2 + 6 * N + 9 := by ring
        omega
      · have : (i - 1) ^ 2 + (j - 1) + 1 + 2 = (i - 1) ^ 2 + (j + 1) + 1 := by omega
        rw [this]; exact p2
    · have e1 := val_upper (i := i - 1) (j := j - 1) (by omega)
      have e3 := val_upper (i := i + 1) (j := j - 1) (by omega)
      have e0 := val_upper (i := i) (j := j) (by omega)
      refine ⟨val (i + 1) (j - 1), ?_, p3, ?_⟩
      · obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
        simp only [Nat.add_sub_cancel] at e1 e3 ⊢
        have hm : m ≤ m ^ 2 := by nlinarith
        have x1 : (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
        have x3 : (m + 1 + 1) ^ 2 = m ^ 2 + 4 * m + 4 := by ring
        have x2 : (N + 3) ^ 2 = N ^ 2 + 6 * N + 9 := by ring
        omega
      · have : val (i + 1) (j - 1) + 2 = val (i - 1) (j - 1) := by omega
        rw [this]; exact p1
    · subst h
      rw [val_lower (by omega)] at p3 p4 hv
      refine ⟨(i + 1) ^ 2 + (i - 1) + 1, ?_, p3, ?_⟩
      · have x1 : (i + 1) ^ 2 = i ^ 2 + 2 * i + 1 := by ring
        omega
      · have : (i + 1) ^ 2 + (i - 1) + 1 + 2 = (i + 1) ^ 2 + (i + 1) + 1 := by omega
        rw [this]; exact p4

end A326407Proof

open OMA.S_oeis_a326407_c2 A326407Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a326407_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n _
    rw [a_eq]; split_ifs
    · norm_num
    · have := card_Q (pos n); omega
  · intro n hn
    refine ⟨part2 n hn, ?_⟩
    rintro rfl
    rw [a_eq, pos6]; decide
  · intro H N
    obtain ⟨n, hn, h4⟩ := H ((N + 3) ^ 2 + 7)
    exact twin_of_four n N hn h4
