import OMAStatements.S_wp_pillai_s_conjecture_c2
import Mathlib

namespace V3pillai
open OMA.S_wp_pillai_s_conjecture_c2

theorem box (N : ℕ) (S : Set (ℕ × ℕ × ℕ × ℕ))
    (h : ∀ q ∈ S, q.1 ≤ N ∧ q.2.1 ≤ N ∧ q.2.2.1 ≤ N ∧ q.2.2.2 ≤ N) : S.Finite := by
  apply Set.Finite.subset ((Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ
    Finset.range (N + 1)) : Finset (ℕ × ℕ × ℕ × ℕ)).finite_toSet
  intro q hq
  obtain ⟨h1, h2, h3, h4⟩ := h q hq
  simp only [Finset.coe_product, Set.mem_prod, Finset.coe_range, Set.mem_Iio]
  omega

theorem lt_two_pow_le {x k : ℕ} (hx : 2 ≤ x) : k < x ^ k :=
  lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_left hx k)

/-- equal bases -/
theorem fam1 (A B C : ℕ) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (x m n : ℕ) (hx : 2 ≤ x) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (h : A * x ^ m = B * x ^ n + C) : x ≤ C ∧ m ≤ A + B + 2 * C ∧ n ≤ A + B + 2 * C := by
  rcases le_or_gt m n with hmn | hmn
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    have hd : x ^ m ∣ C := by
      have : x ^ m ∣ B * x ^ (m + d) + C := by rw [← h]; exact Dvd.intro_left A rfl
      exact (Nat.dvd_add_right (Dvd.intro (B * x ^ d) (by rw [pow_add]; ring))).1 this
    have hxm : x ^ m ≤ C := Nat.le_of_dvd hC hd
    have hpos : 0 < x ^ m := by positivity
    have hA' : B * x ^ d < A := by
      have e : A * x ^ m = B * x ^ d * x ^ m + C := by rw [h, pow_add]; ring
      by_contra hc; push Not at hc
      have : A * x ^ m ≤ B * x ^ d * x ^ m := Nat.mul_le_mul_right _ hc
      linarith
    have h1 : d < x ^ d := lt_two_pow_le hx
    have h2 : m < x ^ m := lt_two_pow_le hx
    have h3 : x ^ d ≤ B * x ^ d := Nat.le_mul_of_pos_left _ hB
    have h4 : x ≤ x ^ m := Nat.le_self_pow (by omega) x
    refine ⟨by omega, by omega, by omega⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn.le
    have hd : x ^ n ∣ C := by
      have : x ^ n ∣ B * x ^ n + C := by rw [← h, pow_add]; exact Dvd.intro (A * x ^ d) (by ring)
      exact (Nat.dvd_add_right (Dvd.intro_left B rfl)).1 this
    obtain ⟨c, hc⟩ := hd
    have hpos : 0 < x ^ n := by positivity
    have e : (A * x ^ d) * x ^ n = (B + c) * x ^ n := by
      have h' := h; rw [pow_add, hc] at h'; linarith
    have e2 : A * x ^ d = B + c := Nat.eq_of_mul_eq_mul_right hpos e
    have hcC : c ≤ C := by
      rw [hc]; exact Nat.le_mul_of_pos_left _ hpos
    have h1 : d < x ^ d := lt_two_pow_le hx
    have h2 : n < x ^ n := lt_two_pow_le hx
    have h3 : x ^ d ≤ A * x ^ d := Nat.le_mul_of_pos_left _ hA
    have hxn : x ^ n ≤ C := Nat.le_of_dvd hC ⟨c, hc⟩
    have h4 : x ≤ x ^ n := Nat.le_self_pow (by omega) x
    refine ⟨by omega, by omega, by omega⟩

/-- equal exponents, equal coefficients -/
theorem fam2 (A C : ℕ) (hA : 0 < A) (hC : 0 < C) (x y m : ℕ) (hx : 2 ≤ x) (hm : 2 ≤ m)
    (h : A * x ^ m = A * y ^ m + C) : x ≤ C ∧ y ≤ C ∧ m ≤ C := by
  have hlt : y ^ m < x ^ m := by
    have : A * y ^ m < A * x ^ m := by omega
    exact Nat.lt_of_mul_lt_mul_left this
  have hyx : y < x := (Nat.pow_lt_pow_iff_left (by omega)).1 hlt
  obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have key : y ^ m + x ^ k ≤ x ^ m := by
    rw [hk, pow_succ, pow_succ]
    have : y ^ k ≤ x ^ k := Nat.pow_le_pow_left hyx.le k
    have : y ^ k * y + x ^ k ≤ x ^ k * y + x ^ k := by
      have := Nat.mul_le_mul_right y this; omega
    calc y ^ k * y + x ^ k ≤ x ^ k * y + x ^ k := this
      _ = x ^ k * (y + 1) := by ring
      _ ≤ x ^ k * x := Nat.mul_le_mul_left _ hyx
  have hCk : x ^ k ≤ C := by
    have : A * (y ^ m + x ^ k) ≤ A * x ^ m := Nat.mul_le_mul_left _ key
    have : x ^ k ≤ A * x ^ k := Nat.le_mul_of_pos_left _ hA
    nlinarith
  have h1 : k < x ^ k := lt_two_pow_le hx
  have h2 : x ≤ x ^ k := Nat.le_self_pow (by omega) x
  refine ⟨by omega, by omega, by omega⟩

end V3pillai

theorem OMA.solution : type_of% @OMA.S_wp_pillai_s_conjecture_c2.main := by
  intro A B C hA hB hC
  refine ⟨?_, ?_⟩
  · apply V3pillai.box (A + B + 2 * C)
    rintro ⟨x, y, m, n⟩ ⟨⟨hx, hy, hm, hn, _, h⟩, hxy⟩
    try simp only at hxy h hx ⊢
    subst hxy
    obtain ⟨h1, h2, h3⟩ := V3pillai.fam1 A B C hA hB hC x m n hx hm hn h
    refine ⟨by omega, by omega, h2, h3⟩
  · rintro rfl
    apply V3pillai.box C
    rintro ⟨x, y, m, n⟩ ⟨⟨hx, hy, hm, hn, _, h⟩, hmn⟩
    try simp only at hmn h hx hm ⊢
    subst hmn
    obtain ⟨h1, h2, h3⟩ := V3pillai.fam2 A C hA hC x y m hx hm h
    exact ⟨h1, h2, h3, h3⟩
