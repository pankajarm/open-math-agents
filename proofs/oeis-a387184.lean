import OMAStatements.S_oeis_a387184
import Mathlib

namespace OMA.W258

open OMA.S_oeis_a387184 in
theorem gen (a b c w : ℕ) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hw : a.factorial * b.factorial * (c + 1) = w ^ 2) : contains (c + 1) := by
  refine ⟨a, b, c, w * c.factorial, ha, hab, hbc, by omega, ?_⟩
  rw [Nat.factorial_succ]
  calc a.factorial * b.factorial * c.factorial * ((c + 1) * c.factorial)
      = (a.factorial * b.factorial * (c + 1)) * (c.factorial * c.factorial) := by ring
    _ = (w * c.factorial) ^ 2 := by rw [hw]; ring

open OMA.S_oeis_a387184 in
theorem lemB (n k : ℕ) (hn : 2 ≤ n) (hk : 1 ≤ k) : contains (n ^ 2 * (k + 1)) := by
  have h4 : 4 ≤ n ^ 2 := by nlinarith
  have hpos : 4 * (k + 1) ≤ n ^ 2 * (k + 1) := Nat.mul_le_mul_right _ h4
  obtain ⟨c, hc⟩ : ∃ c, n ^ 2 * (k + 1) = c + 1 := ⟨n ^ 2 * (k + 1) - 1, by omega⟩
  rw [hc]
  refine gen k (k + 1) c (k.factorial * (k + 1) * n) hk (by omega) (by omega) ?_
  rw [← hc, Nat.factorial_succ]
  ring

open OMA.S_oeis_a387184 in
theorem lemA (s : ℕ) (hs : 3 ≤ s) : contains (s ^ 2) := by
  have h9 : 9 ≤ s ^ 2 := by nlinarith
  obtain ⟨c, hc⟩ : ∃ c, s ^ 2 = c + 1 := ⟨s ^ 2 - 1, by omega⟩
  rw [hc]
  refine gen 3 4 c (12 * s) (by norm_num) (by norm_num) (by omega) ?_
  rw [← hc]
  simp [Nat.factorial]
  ring

end OMA.W258

open OMA.S_oeis_a387184 in
theorem OMA.solution : type_of% @OMA.S_oeis_a387184.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n m hn hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact OMA.W258.lemB n k hn (by omega)
  · intro p hp hodd
    have h2 := hp.two_le
    have hne : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hodd) even_two
    exact OMA.W258.lemA p (by omega)
  · intro d hd hsq hne4
    rw [Nat.squarefree_iff_prime_squarefree] at hsq
    push Not at hsq
    obtain ⟨x, hx, m, hm⟩ := hsq
    have hx2 := hx.two_le
    rcases Nat.lt_or_ge m 2 with h | h
    · interval_cases m
      · omega
      · have hx3 : 3 ≤ x := by
          by_contra hc
          have : x = 2 := by omega
          subst this
          exact hne4 (by rw [hm])
        have : d = x ^ 2 := by rw [hm]; ring
        rw [this]
        exact OMA.W258.lemA x hx3
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      have : d = x ^ 2 * (k + 1) := by rw [hm]; ring
      rw [this]
      exact OMA.W258.lemB x k hx2 (by omega)
  · rintro ⟨a, b, c, z, ha, hab, hbc, hcd, hz⟩
    have : a = 1 := by omega
    have : b = 2 := by omega
    have : c = 3 := by omega
    subst_vars
    simp [Nat.factorial] at hz
    have hz17 : z < 17 := by nlinarith
    interval_cases z <;> omega
