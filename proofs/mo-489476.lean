import OMAStatements.S_mo_489476
import Mathlib

open Polynomial in
theorem OMA.mo489476_step (m : ℕ) (P : ℝ[X]) (hP : P.natDegree ≤ m + 1)
    (hc : P.coeff (m + 1) ≠ 0) : ∃ c r : ℝ,
    (P - C c * (X + C r) ^ (m + 1)).natDegree ≤ m ∧
    (P - C c * (X + C r) ^ (m + 1)).coeff m = 0 := by
  refine ⟨P.coeff (m + 1), P.coeff m / ((m + 1) * P.coeff (m + 1)), ?_, ?_⟩
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [coeff_sub, coeff_C_mul, coeff_X_add_C_pow]
    rcases Nat.lt_or_ge (m + 1) N with h | h
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP h), Nat.choose_eq_zero_of_lt h]
      simp
    · have hN' : N = m + 1 := by omega
      subst hN'
      simp
  · rw [coeff_sub, coeff_C_mul, coeff_X_add_C_pow]
    have h1 : m + 1 - m = 1 := by omega
    rw [h1, Nat.choose_succ_self_right]
    push_cast
    field_simp
    ring

open Polynomial in
theorem OMA.mo489476_aux : ∀ n : ℕ, ∀ P : ℝ[X], P.natDegree ≤ n →
    ∃ L : List (ℝ × ℝ × ℕ), L.length ≤ (n + 2) / 2 ∧
      P = (L.map (fun t => C t.1 * (X - C t.2.1) ^ t.2.2)).sum := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro P hP
  rcases n with _ | m
  · refine ⟨[(P.coeff 0, 0, 0)], by simp, ?_⟩
    simpa using eq_C_of_natDegree_le_zero hP
  · by_cases hc : P.coeff (m + 1) = 0
    · have hP' : P.natDegree ≤ m := by
        rw [natDegree_le_iff_coeff_eq_zero] at hP ⊢
        intro N hN
        rcases Nat.lt_or_ge (m + 1) N with h | h
        · exact hP N h
        · have hN' : N = m + 1 := by omega
          subst hN'; exact hc
      obtain ⟨L, hL, hPL⟩ := ih m (by omega) P hP'
      exact ⟨L, le_trans hL (Nat.div_le_div_right (by omega)), hPL⟩
    · obtain ⟨c, r, hd, hz⟩ := OMA.mo489476_step m P hP hc
      have hterm : C c * (X - C (-r)) ^ (m + 1) = C c * (X + C r) ^ (m + 1) := by
        rw [map_neg, sub_neg_eq_add]
      rcases m with _ | k
      · have hQ0 : P - C c * (X + C r) ^ (0 + 1) = 0 := by
          rw [eq_C_of_natDegree_le_zero hd, hz, map_zero]
        refine ⟨[(c, -r, 0 + 1)], by simp, ?_⟩
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [hterm]
        exact sub_eq_zero.mp hQ0
      · have hd' : (P - C c * (X + C r) ^ (k + 1 + 1)).natDegree ≤ k := by
          rw [natDegree_le_iff_coeff_eq_zero] at hd ⊢
          intro N hN
          rcases Nat.lt_or_ge (k + 1) N with h | h
          · exact hd N h
          · have hN' : N = k + 1 := by omega
            subst hN'; exact hz
        obtain ⟨L, hL, hQL⟩ := ih k (by omega) _ hd'
        refine ⟨(c, -r, k + 1 + 1) :: L, ?_, ?_⟩
        · simp only [List.length_cons]
          omega
        · simp only [List.map_cons, List.sum_cons]
          rw [← hQL, hterm]
          ring

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_489476.main := by
  refine ⟨by ring, fun P => OMA.mo489476_aux P.natDegree P le_rfl⟩

