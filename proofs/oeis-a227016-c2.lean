import OMAStatements.S_oeis_a227016_c2
import Mathlib

-- Problem: OEIS A227016, Moses's conjectured generating function (the site's problem), together
-- with the parent's recurrence for n > 12.
-- Statement: statements/oeis-a227016-c2.lean (declaration OMA.S_oeis_a227016_c2.main)
-- Credit: conjunct (i) and the lemmas L, T, K are the merged parent proof by @marcusbuffett
-- (PR #41687), copied verbatim inside the namespace A227016c2Proof (its `open` line points at the
-- edition's namespace, its final theorem is renamed `parent_main`).
-- Conjunct (ii) is new in this edition: its coefficients of x^0..x^11 come from a(1) = 1 and the
-- parent lemma K (a(k+2) = floor((4k^3+30k^2+71k+64)/24)); every coefficient from x^12 on is the
-- recurrence (i) at n = m + 1.

namespace A227016c2Proof

open OMA.S_oeis_a227016_c2 Finset
theorem L (a m : ℕ) (h : m ≤ a) : ∑ k ∈ Icc (a+1) (a+m), (k:ℝ)⁻¹ ∈ Set.Icc (3*m*(2*a+m+1)/(6*a*(a+m+1)+m^2+3*m+2):ℝ) (2*(m/(2*a+m+1)+((m/(2*a+m+1))^3+(m/(2*a+m+1))^5)/3)) := by
  induction' m with m i
  · simp
  have ⟨p,q⟩ := i (by omega)
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [← add_assoc, sum_Icc_succ_top (by omega)]
  constructor
  grw [← p]
  swap
  grw [q]
  all_goals
    obtain _|m := m <;> rw [← sub_nonneg] <;> push_cast <;> field_simp <;> ring_nf <;> positivity
theorem T n : 6*tetra n = n*(n+1)*(n+2) := by
  induction' n with n h
  · rfl
  have := Nat.even_mul_succ_self (n+1)
  grind [tetra]
theorem K k : term (k+2) = (4*k^3+30*k^2+71*k+64)/24 := by
  obtain _|_|_|_|k := k
  iterate 4 norm_num [term,raw,tetra,sum_Icc_succ_top,Nat.floor_eq_iff]
  have t := T (k+5)
  have u := T (k+6)
  obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le (show tetra (k+5) ≤ tetra (k+6) by grind)
  rw [e] at u
  simp [term,raw,e]
  generalize tetra (k+5) = a at *
  have ⟨p,q⟩ := L a m (by nlinarith)
  have : 0 < m := by nlinarith
  rify at t u
  have A : (a:ℝ) = (k+5)*(k+6)*(k+7)/6 := by linarith
  have B : (m:ℝ) = (k+6)*(k+7)/2 := by linarith
  have o := p.trans_lt' (by positivity)
  rw [show (↑(a+m-(a+1))+1:ℝ)=m by norm_cast; omega,← Nat.cast_mul_floor_div_cancel (by simp : 24≠0)]
  rw [(Nat.floor_eq_iff (by positivity)).2 ⟨?_,?_⟩]
  grw [q,← sub_nonneg]
  swap
  grw [← p,← sub_pos]
  all_goals
    push_cast [A,B]
    field_simp
    ring_nf
    positivity
theorem parent_main : ∀ n : ℕ, 12 < n →
    (term n : ℤ) =
      3 * (term (n - 1) : ℤ) - 3 * (term (n - 2) : ℤ) + (term (n - 3) : ℤ) +
        (term (n - 8) : ℤ) - 3 * (term (n - 9) : ℤ) + 3 * (term (n - 10) : ℤ) -
        (term (n - 11) : ℤ) := by
  intro n h
  have k x : term (x+10) = term (x+2)+4*x^2+52*x+189 := by grind [K x,K (x+8)]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' h
  grind [k n,k (n+1),k (n+2),k (n+3)]

theorem term_one : term 1 = 1 := by
  norm_num [term, raw, tetra, Nat.floor_eq_iff]

theorem vals : term 1 = 1 ∧ term 2 = 2 ∧ term 3 = 7 ∧ term 4 = 14 ∧ term 5 = 27 ∧ term 6 = 45 ∧
    term 7 = 69 ∧ term 8 = 101 ∧ term 9 = 141 ∧ term 10 = 191 ∧ term 11 = 252 ∧
    term 12 = 323 := by
  refine ⟨term_one, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using K 0
  · simpa using K 1
  · simpa using K 2
  · simpa using K 3
  · simpa using K 4
  · simpa using K 5
  · simpa using K 6
  · simpa using K 7
  · simpa using K 8
  · simpa using K 9
  · simpa using K 10

open PowerSeries in
theorem gen (f : ℕ → ℤ) (v0 : f 0 = 1) (v1 : f 1 = 2) (v2 : f 2 = 7) (v3 : f 3 = 14)
    (v4 : f 4 = 27) (v5 : f 5 = 45) (v6 : f 6 = 69) (v7 : f 7 = 101) (v8 : f 8 = 141)
    (v9 : f 9 = 191) (v10 : f 10 = 252) (v11 : f 11 = 323)
    (hr : ∀ k, f (k + 12) = 3 * f (k + 11) - 3 * f (k + 10) + f (k + 9) + f (k + 4) -
      3 * f (k + 3) + 3 * f (k + 2) - f (k + 1)) :
    PowerSeries.mk f * ((X - 1) ^ 4 * (1 + X) * (1 + X ^ 2) * (1 + X ^ 4)) =
      1 - X + 4 * X ^ 2 - 2 * X ^ 3 + 4 * X ^ 4 - X ^ 5 + X ^ 6 + 2 * X ^ 7 - X ^ 8 +
        3 * X ^ 9 - 3 * X ^ 10 + X ^ 11 := by
  have h2 : (2 : ℤ⟦X⟧) = C 2 := (map_ofNat C 2).symm
  have h3 : (3 : ℤ⟦X⟧) = C 3 := (map_ofNat C 3).symm
  have h4 : (4 : ℤ⟦X⟧) = C 4 := (map_ofNat C 4).symm
  have hL : PowerSeries.mk f * ((X - 1) ^ 4 * (1 + X) * (1 + X ^ 2) * (1 + X ^ 4)) =
      PowerSeries.mk f * X ^ 0 - C 3 * (PowerSeries.mk f * X ^ 1) +
        C 3 * (PowerSeries.mk f * X ^ 2) - PowerSeries.mk f * X ^ 3 - PowerSeries.mk f * X ^ 8 +
        C 3 * (PowerSeries.mk f * X ^ 9) - C 3 * (PowerSeries.mk f * X ^ 10) +
        PowerSeries.mk f * X ^ 11 := by
    rw [← h3]; ring
  have hR : (1 - X + 4 * X ^ 2 - 2 * X ^ 3 + 4 * X ^ 4 - X ^ 5 + X ^ 6 + 2 * X ^ 7 - X ^ 8 +
        3 * X ^ 9 - 3 * X ^ 10 + X ^ 11 : ℤ⟦X⟧) =
      X ^ 0 - X ^ 1 + C 4 * X ^ 2 - C 2 * X ^ 3 + C 4 * X ^ 4 - X ^ 5 + X ^ 6 + C 2 * X ^ 7 -
        X ^ 8 + C 3 * X ^ 9 - C 3 * X ^ 10 + X ^ 11 := by
    rw [← h2, ← h3, ← h4]; ring
  rw [hL, hR]
  ext m
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_X_pow, coeff_C, coeff_mk]
  rcases lt_or_ge m 12 with hm | hm
  · interval_cases m <;> simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    have r := hr k
    simp (disch := omega) only [if_pos, if_neg]
    simp only [show k + 12 - 0 = k + 12 by omega, show k + 12 - 1 = k + 11 by omega,
      show k + 12 - 2 = k + 10 by omega, show k + 12 - 3 = k + 9 by omega,
      show k + 12 - 8 = k + 4 by omega, show k + 12 - 9 = k + 3 by omega,
      show k + 12 - 10 = k + 2 by omega, show k + 12 - 11 = k + 1 by omega]
    linarith

open PowerSeries in
theorem gf : PowerSeries.mk (fun n => (term (n + 1) : ℤ)) *
        ((X - 1) ^ 4 * (1 + X) * (1 + X ^ 2) * (1 + X ^ 4)) =
      1 - X + 4 * X ^ 2 - 2 * X ^ 3 + 4 * X ^ 4 - X ^ 5 + X ^ 6 + 2 * X ^ 7 - X ^ 8 +
        3 * X ^ 9 - 3 * X ^ 10 + X ^ 11 := by
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12⟩ := vals
  refine gen _ (by simp [v1]) (by simp [v2]) (by simp [v3]) (by simp [v4]) (by simp [v5])
    (by simp [v6]) (by simp [v7]) (by simp [v8]) (by simp [v9]) (by simp [v10]) (by simp [v11])
    (by simp [v12]) ?_
  intro k
  have r := parent_main (k + 13) (by omega)
  simp only [show k + 13 - 1 = k + 12 by omega, show k + 13 - 2 = k + 11 by omega,
    show k + 13 - 3 = k + 10 by omega, show k + 13 - 8 = k + 5 by omega,
    show k + 13 - 9 = k + 4 by omega, show k + 13 - 10 = k + 3 by omega,
    show k + 13 - 11 = k + 2 by omega] at r
  exact r

end A227016c2Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a227016_c2.main :=
  ⟨A227016c2Proof.parent_main, A227016c2Proof.gf⟩
