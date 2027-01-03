import OMAStatements.S_oeis_a192351_c2

/-!
Proof of OMA.S_oeis_a192351_c2.main.
Credit: @pankajarm (corrected edition oeis-a192351-c2).
Reduction-tuple recursion `u` and proof of conjunct (i) adapted from the shortest proof of
oeis-a192351 on upstream main by @jacksundaynature (PR 128658), extending the first proof by
@ivillar (PR 15177) and parent statement by @JeremyDevs (PR 11100).
Review status on upstream main: content/open_review.json records oeis-a192351 under known
(dated 2026-12-01, citing https://oeis.org/A192351); content/community_review.json has no entry.
-/

namespace OMA.P_oeis_a192351_c2

open Polynomial OMA.S_oeis_a192351_c2

def u : ℕ → ℤ × ℤ × ℤ × ℤ
  | 0 => (1, 0, 0, 0)
  | n + 1 =>
      ((u n).2.1 + (u n).2.2.2 + 5 * (u n).2.2.1,
       (u n).1 + (u n).2.1 + (u n).2.2.1 + 6 * (u n).2.2.2,
       (u n).1 + (u n).2.2.2,
       (u n).2.1 + (u n).2.2.1 + (u n).2.2.2)

lemma rem_eq (n : ℕ) :
    p n %ₘ (X ^ 2 - X - 1) = C (u n).1 + C (u n).2.1 * X := by
  have m : (X ^ 2 - X - 1 : ℤ[X]).Monic := by monicity!
  have ⟨s, t, hs, ht⟩ : ∃ s t,
      (pq n).1 = (X ^ 2 - X - 1) * s + (C (u n).1 + C (u n).2.1 * X) ∧
      (pq n).2 = (X ^ 2 - X - 1) * t + (C (u n).2.2.1 + C (u n).2.2.2 * X) := by
    induction n with
    | zero => exact ⟨0, 0, by simp [pq, u]⟩
    | succ n ih =>
      obtain ⟨s, t, hs, ht⟩ := ih
      exact ⟨X * s + C (u n).2.1 + (X + 5) * t + C (u n).2.2.2, s + X * t + C (u n).2.2.2,
        by simp [pq, u, hs, ht]; ring, by simp [pq, u, hs, ht]; ring⟩
  rw [p, hs, add_modByMonic, self_mul_modByMonic m, zero_add, (modByMonic_eq_self_iff m).2
    ((show degree _ ≤ 1 by compute_degree).trans_lt (by
      rw [show (X ^ 2 - X - 1 : ℤ[X]).degree = 2 by compute_degree!]
      norm_num))]

lemma a_eq (n : ℕ) : a n = (u n).2.1 := by
  rw [a, rem_eq]
  simp [-eq_intCast, coeff_C]

lemma u1_rec (k : ℕ) :
    (u (k + 4)).1 = 2 * (u (k + 3)).1 + 12 * (u (k + 2)).1 -
      8 * (u (k + 1)).1 - 16 * (u k).1 := by
  simp [u]; ring

lemma u2_rec (k : ℕ) :
    (u (k + 4)).2.1 = 2 * (u (k + 3)).2.1 + 12 * (u (k + 2)).2.1 -
      8 * (u (k + 1)).2.1 - 16 * (u k).2.1 := by
  simp [u]; ring

lemma rem_rec (k : ℕ) :
    p (k + 4) %ₘ (X ^ 2 - X - 1) =
      C 2 * (p (k + 3) %ₘ (X ^ 2 - X - 1)) +
      C 12 * (p (k + 2) %ₘ (X ^ 2 - X - 1)) -
      C 8 * (p (k + 1) %ₘ (X ^ 2 - X - 1)) -
      C 16 * (p k %ₘ (X ^ 2 - X - 1)) := by
  rw [rem_eq, rem_eq, rem_eq, rem_eq, rem_eq, u1_rec, u2_rec]
  simp only [map_sub, map_add, map_mul, map_ofNat]
  ring

end OMA.P_oeis_a192351_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a192351_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have h := OMA.P_oeis_a192351_c2.u2_rec k
    have e1 : k + 4 - 1 = k + 3 := by omega
    have e2 : k + 4 - 2 = k + 2 := by omega
    have e3 : k + 4 - 3 = k + 1 := by omega
    have e4 : k + 4 - 4 = k := by omega
    rw [e1, e2, e3, e4]
    simpa only [OMA.P_oeis_a192351_c2.a_eq] using h
  · have hL : (16 * PowerSeries.X ^ 4 + 8 * PowerSeries.X ^ 3 - 12 * PowerSeries.X ^ 2 -
        2 * PowerSeries.X + 1 : PowerSeries ℤ) =
        1 - PowerSeries.C 2 * PowerSeries.X ^ 1 - PowerSeries.C 12 * PowerSeries.X ^ 2 +
        PowerSeries.C 8 * PowerSeries.X ^ 3 + PowerSeries.C 16 * PowerSeries.X ^ 4 := by
      simp only [map_ofNat]
      ring
    have hR : (PowerSeries.X * (4 * PowerSeries.X ^ 2 + 1) : PowerSeries ℤ) =
        PowerSeries.C 1 * PowerSeries.X ^ 1 + PowerSeries.C 4 * PowerSeries.X ^ 3 := by
      simp only [map_one, map_ofNat]
      ring
    rw [hL, hR]
    ext n
    simp only [mul_add, mul_sub, mul_one, ← mul_assoc, map_add, map_sub,
      PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mul_C, PowerSeries.coeff_mk,
      PowerSeries.coeff_C]
    by_cases hn : n < 4
    · interval_cases n <;> simp [OMA.P_oeis_a192351_c2.a_eq, OMA.P_oeis_a192351_c2.u]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
      have h := OMA.P_oeis_a192351_c2.u2_rec k
      have e1 : k + 4 - 1 = k + 3 := by omega
      have e2 : k + 4 - 2 = k + 2 := by omega
      have e3 : k + 4 - 3 = k + 1 := by omega
      have e4 : k + 4 - 4 = k := by omega
      have h1' : 1 ≤ k + 4 := by omega
      have h2' : 2 ≤ k + 4 := by omega
      have h3' : 3 ≤ k + 4 := by omega
      have h4' : 4 ≤ k + 4 := by omega
      simp only [e1, e2, e3, e4, h1', h2', h3', h4', Nat.succ_ne_zero, ↓reduceIte, add_zero,
        OMA.P_oeis_a192351_c2.a_eq]
      linarith
  · have hL : (1 - 2 * PowerSeries.X - 12 * PowerSeries.X ^ 2 + 8 * PowerSeries.X ^ 3 +
        16 * PowerSeries.X ^ 4 : PowerSeries (Polynomial ℤ)) =
        1 - PowerSeries.C (Polynomial.C 2) * PowerSeries.X ^ 1 -
        PowerSeries.C (Polynomial.C 12) * PowerSeries.X ^ 2 +
        PowerSeries.C (Polynomial.C 8) * PowerSeries.X ^ 3 +
        PowerSeries.C (Polynomial.C 16) * PowerSeries.X ^ 4 := by
      simp only [map_ofNat]
      ring
    have hR : (PowerSeries.C 1 + PowerSeries.C (Polynomial.X - 2) * PowerSeries.X -
        PowerSeries.C 6 * PowerSeries.X ^ 2 +
        PowerSeries.C (4 * Polynomial.X) * PowerSeries.X ^ 3 : PowerSeries (Polynomial ℤ)) =
        PowerSeries.C 1 + PowerSeries.C (Polynomial.X - 2) * PowerSeries.X ^ 1 -
        PowerSeries.C 6 * PowerSeries.X ^ 2 +
        PowerSeries.C (4 * Polynomial.X) * PowerSeries.X ^ 3 := by
      rw [pow_one]
    rw [hL, hR]
    apply PowerSeries.ext
    intro n
    simp only [mul_add, mul_sub, mul_one, ← mul_assoc, map_add, map_sub,
      PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mul_C, PowerSeries.coeff_mk,
      PowerSeries.coeff_C]
    by_cases hn : n < 4
    · interval_cases n
      · norm_num [OMA.P_oeis_a192351_c2.rem_eq, OMA.P_oeis_a192351_c2.u]
      · norm_num [OMA.P_oeis_a192351_c2.rem_eq, OMA.P_oeis_a192351_c2.u]
      · norm_num [OMA.P_oeis_a192351_c2.rem_eq, OMA.P_oeis_a192351_c2.u]; ring
      · norm_num [OMA.P_oeis_a192351_c2.rem_eq, OMA.P_oeis_a192351_c2.u]; ring
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
      have h := OMA.P_oeis_a192351_c2.rem_rec k
      have e1 : k + 4 - 1 = k + 3 := by omega
      have e2 : k + 4 - 2 = k + 2 := by omega
      have e3 : k + 4 - 3 = k + 1 := by omega
      have e4 : k + 4 - 4 = k := by omega
      have h1' : 1 ≤ k + 4 := by omega
      have h2' : 2 ≤ k + 4 := by omega
      have h3' : 3 ≤ k + 4 := by omega
      have h4' : 4 ≤ k + 4 := by omega
      simp only [e1, e2, e3, e4, h1', h2', h3', h4', Nat.succ_ne_zero, ↓reduceIte,
        add_zero, sub_zero]
      rw [h]
      ring
