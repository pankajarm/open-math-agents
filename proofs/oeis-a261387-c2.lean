import OMAStatements.S_oeis_a261387_c2
import Mathlib

namespace OMA.P261387c2

open OMA.S_oeis_a261387_c2

/-- A root of order d with no smaller positive period is a primitive d-th root. -/
private theorem prim {q : ℕ} (d : ℕ) (x : ZMod q) (h1 : x ^ d = 1) (hd : 0 < d)
    (hlt : ∀ r : ℕ, r < d → 0 < r → x ^ r ≠ 1) : IsPrimitiveRoot x d := by
  refine ⟨h1, fun l hl => ?_⟩
  have hmod : x ^ (l % d) = 1 := by
    conv at hl => rw [← Nat.div_add_mod l d]
    rw [pow_add, pow_mul, h1, one_pow, one_mul] at hl
    exact hl
  by_contra hc
  have hr : 0 < l % d := by
    rcases Nat.eq_zero_or_pos (l % d) with h | h
    · exact absurd (Nat.dvd_of_mod_eq_zero h) hc
    · exact h
  exact hlt (l % d) (Nat.mod_lt _ hd) hr hmod

/-- The i-th prime has the stated value. -/
private theorem prime_val (i v : ℕ) (hv : v.Prime) (hc : Nat.count Nat.Prime v = i - 1) :
    prime i = v := by
  unfold prime
  have h := Nat.nth_count (p := Nat.Prime) (n := v) hv
  rwa [hc] at h

private theorem p1 : prime 1 = 2 := prime_val 1 2 (by norm_num) (by decide)
private theorem p2 : prime 2 = 3 := prime_val 2 3 (by norm_num) (by decide)
private theorem p3 : prime 3 = 5 := prime_val 3 5 (by norm_num) (by decide)
private theorem p4 : prime 4 = 7 := prime_val 4 7 (by norm_num) (by decide)
private theorem p5 : prime 5 = 11 := prime_val 5 11 (by norm_num) (by decide)
private theorem p6 : prime 6 = 13 := prime_val 6 13 (by norm_num) (by decide)
private theorem p7 : prime 7 = 17 := prime_val 7 17 (by norm_num) (by decide)

private theorem mpr12 : MutualPrimitiveRoots 1 2 := by
  constructor
  · rw [p1, p2]
    exact prim 2 _ (by decide) (by omega) (by decide)
  · rw [p1, p2]
    exact prim 1 _ (by decide) (by omega) (by decide)

private theorem mpr13 : MutualPrimitiveRoots 1 3 := by
  constructor
  · rw [p1, p3]
    exact prim 4 _ (by decide) (by omega) (by decide)
  · rw [p1, p3]
    exact prim 1 _ (by decide) (by omega) (by decide)

private theorem mpr23 : MutualPrimitiveRoots 2 3 := by
  constructor
  · rw [p2, p3]
    exact prim 4 _ (by decide) (by omega) (by decide)
  · rw [p2, p3]
    exact prim 2 _ (by decide) (by omega) (by decide)

private theorem mpr15 : MutualPrimitiveRoots 1 5 := by
  constructor
  · rw [p1, p5]
    exact prim 10 _ (by decide) (by omega) (by decide)
  · rw [p1, p5]
    exact prim 1 _ (by decide) (by omega) (by decide)

private theorem mpr34 : MutualPrimitiveRoots 3 4 := by
  constructor
  · rw [p3, p4]
    exact prim 6 _ (by decide) (by omega) (by decide)
  · rw [p3, p4]
    exact prim 4 _ (by decide) (by omega) (by decide)

private theorem no8 : ¬ ∃ k m : ℕ, 0 < k ∧ k < m ∧ k + m = 8 ∧ MutualPrimitiveRoots k m := by
  rintro ⟨k, m, hk, hkm, hsum, h, -⟩
  have hcase : (k = 1 ∧ m = 7) ∨ (k = 2 ∧ m = 6) ∨ (k = 3 ∧ m = 5) := by omega
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [p1, p7] at h
    have := h.dvd_of_pow_eq_one 8 (by decide)
    omega
  · rw [p2, p6] at h
    have := h.dvd_of_pow_eq_one 3 (by decide)
    omega
  · rw [p3, p5] at h
    have := h.dvd_of_pow_eq_one 5 (by decide)
    omega

end OMA.P261387c2

open OMA.S_oeis_a261387_c2 OMA.P261387c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a261387_c2.main := by
  intro n h0 h8
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  constructor
  · rintro hex
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl
      obtain ⟨k, m, hk, hkm, hsum, -⟩ := hex
      omega
    · rintro rfl
      obtain ⟨k, m, hk, hkm, hsum, -⟩ := hex
      omega
    · rintro rfl
      exact no8 hex
  · rintro ⟨h1, h2, h3⟩
    interval_cases n
    · omega
    · omega
    · exact ⟨1, 2, by norm_num, by norm_num, by norm_num, mpr12⟩
    · exact ⟨1, 3, by norm_num, by norm_num, by norm_num, mpr13⟩
    · exact ⟨2, 3, by norm_num, by norm_num, by norm_num, mpr23⟩
    · exact ⟨1, 5, by norm_num, by norm_num, by norm_num, mpr15⟩
    · exact ⟨3, 4, by norm_num, by norm_num, by norm_num, mpr34⟩
    · omega
