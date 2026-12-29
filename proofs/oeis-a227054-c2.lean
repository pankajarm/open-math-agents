import OMAStatements.S_oeis_a227054_c2
import Mathlib

namespace A227054H

open OMA.S_oeis_a227054_c2

lemma two_T (k : ℕ) : 2 * T k = k * (k + 1) := by
  unfold T
  exact Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd

lemma eqn_iff (n k j : ℕ) : n * T k = T j ↔ n * (k * (k + 1)) = j * (j + 1) := by
  rw [← two_T, ← two_T]
  constructor
  · intro h
    rw [← h]; ring
  · intro h
    have h2 : 2 * (n * T k) = 2 * T j := by rw [← h]; ring
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) h2

/-- Non-squares are never zeros (Pell equation). -/
lemma nonsquare (n : ℕ) (hn : 1 ≤ n) (hsq : ¬ IsSquare n) :
    ∃ k j : ℕ, 1 ≤ k ∧ n * (k * (k + 1)) = j * (j + 1) := by
  have hsq' : ¬ IsSquare (n : ℤ) := by
    rw [Int.isSquare_natCast_iff]; exact hsq
  obtain ⟨u, v, huv, hv⟩ := Pell.exists_of_not_isSquare (d := (n : ℤ)) (by exact_mod_cast hn) hsq'
  have ha : ((u.natAbs : ℕ) : ℤ) ^ 2 = u ^ 2 := Int.natAbs_sq u
  have hb : ((v.natAbs : ℕ) : ℤ) ^ 2 = v ^ 2 := Int.natAbs_sq v
  have hb1 : 1 ≤ v.natAbs := Int.natAbs_pos.mpr hv
  set a := u.natAbs
  set b := v.natAbs
  have h : ((a : ℕ) : ℤ) ^ 2 = 1 + n * (b : ℤ) ^ 2 := by rw [ha, hb]; linarith
  refine ⟨n * b ^ 2 + a * b, n * b ^ 2 + n * a * b, ?_, ?_⟩
  · have : 1 ≤ n * b ^ 2 := Nat.mul_pos hn (pow_pos hb1 2)
    omega
  · have hz : ((n * ((n * b ^ 2 + a * b) * (n * b ^ 2 + a * b + 1)) : ℕ) : ℤ) =
        (((n * b ^ 2 + n * a * b) * (n * b ^ 2 + n * a * b + 1) : ℕ) : ℤ) := by
      push_cast
      linear_combination ((n : ℤ) * b * b * (1 - n)) * h
    exact_mod_cast hz

lemma forw (k m j : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) (H : k ^ 2 * (m * (m + 1)) = j * (j + 1)) :
    ∃ d e x : ℕ, d * e + 1 = k ^ 2 ∧ d + e = 2 * k * x ∧ 3 ≤ x ∧ x % 2 = 1 := by
  have hle : 2 * j + 1 ≤ k * (2 * m + 1) := by
    by_contra hlt
    push Not at hlt
    have h2 := Nat.mul_self_lt_mul_self hlt
    nlinarith [Nat.one_le_pow 2 k hk]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  refine ⟨d, d + 2 * (2 * j + 1), 2 * m + 1, ?_, ?_, by omega, by omega⟩
  · zify at hd H ⊢
    linear_combination (-(k * (2 * m + 1) + (2 * j + 1 + d)) : ℤ) * hd + 4 * H
  · zify at hd ⊢
    linear_combination (-2 : ℤ) * hd

lemma back (k d e x : ℕ) (h1 : d * e + 1 = k ^ 2) (h2 : d + e = 2 * k * x) (h3 : 3 ≤ x)
    (h4 : x % 2 = 1) : ∃ m j : ℕ, 1 ≤ m ∧ k ^ 2 * (m * (m + 1)) = j * (j + 1) := by
  wlog hde : d ≤ e generalizing d e
  · exact this e d (by rw [mul_comm]; exact h1) (by rw [add_comm]; exact h2) (by omega)
  obtain ⟨m, rfl⟩ : ∃ m, x = 2 * m + 1 := ⟨x / 2, by omega⟩
  have hdle : d ≤ k * (2 * m + 1) := by
    have : 2 * d ≤ 2 * (k * (2 * m + 1)) := by
      calc 2 * d ≤ d + e := by omega
        _ = 2 * (k * (2 * m + 1)) := by rw [h2]; ring
    omega
  obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le hdle
  have he : e = d + 2 * y := by
    have : d + e = 2 * (d + y) := by rw [h2, ← hy]; ring
    omega
  subst he
  have hyy : y * y = 4 * (k ^ 2 * (m * (m + 1))) + 1 := by
    zify at h1 hy ⊢
    linear_combination (-(k * (2 * m + 1) + (d + y)) : ℤ) * hy - h1
  obtain ⟨j, rfl⟩ : ∃ j, y = 2 * j + 1 := by
    rcases Nat.even_or_odd y with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · exfalso
      have : (c + c) * (c + c) = 4 * (c * c) := by ring
      omega
    · exact ⟨c, rfl⟩
  refine ⟨m, j, by omega, ?_⟩
  have : (2 * j + 1) * (2 * j + 1) = 4 * (j * (j + 1)) + 1 := by ring
  omega

lemma part1 (n : ℕ) (hn : 1 ≤ n) :
    IsZero n ↔ ∃ k : ℕ, n = k ^ 2 ∧
      ¬ ∃ d e x : ℕ, d * e + 1 = k ^ 2 ∧ d + e = 2 * k * x ∧ 3 ≤ x ∧ x % 2 = 1 := by
  unfold IsZero
  simp_rw [eqn_iff]
  by_cases hsq : IsSquare n
  · obtain ⟨k, rfl⟩ := hsq
    constructor
    · intro h
      refine ⟨k, by ring, fun hex => h ?_⟩
      obtain ⟨d, e, x, h1, h2, h3, h4⟩ := hex
      obtain ⟨m, j, hm, hj⟩ := back k d e x h1 h2 h3 h4
      exact ⟨m, j, hm, by rw [← hj]; ring⟩
    · rintro ⟨k', hk', h⟩ hex
      have hkk : k' ^ 2 = k ^ 2 := by rw [← hk']; ring
      have hk : k' = k := Nat.pow_left_injective (by norm_num) hkk
      subst hk
      obtain ⟨m, j, hm, hj⟩ := hex
      have hk1 : 1 ≤ k' := by
        rcases Nat.eq_zero_or_pos k' with rfl | h0
        · simp at hn
        · exact h0
      exact h (forw k' m j hk1 hm (by rw [← hj]; ring))
  · constructor
    · intro h
      exact absurd (nonsquare n hn hsq) h
    · rintro ⟨k, hk, -⟩
      exact absurd ⟨k, by rw [hk]; ring⟩ hsq

lemma zero_of_sq (k : ℕ) (hk : 2 ≤ k)
    (hdec : ∀ d < k, ∀ x < k + 1, ¬ (d * (2 * k * x - d) + 1 = k ^ 2 ∧ 3 ≤ x ∧ x % 2 = 1)) :
    IsZero (k ^ 2) := by
  have hpos : 1 ≤ k ^ 2 := Nat.one_le_pow _ _ (by omega)
  refine (part1 (k ^ 2) hpos).mpr ⟨k, rfl, ?_⟩
  rintro ⟨d, e, x, h1, h2, h3, h4⟩
  wlog hde : d ≤ e generalizing d e
  · exact this e d (by rw [mul_comm]; exact h1) (by rw [add_comm]; exact h2) (by omega)
  have hk4 : 4 ≤ k ^ 2 := by nlinarith
  have hd1 : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with rfl | h
    · simp at h1; omega
    · exact h
  have he1 : 1 ≤ e := le_trans hd1 hde
  have hdk : d < k := by
    by_contra hlt
    push Not at hlt
    have := Nat.mul_le_mul hlt hlt
    have := Nat.mul_le_mul_left d hde
    nlinarith
  have hsum : d + e ≤ d * e + 1 := by
    obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le hd1
    obtain ⟨e', rfl⟩ := Nat.exists_eq_add_of_le he1
    nlinarith [Nat.zero_le (d' * e')]
  have hx : x < k + 1 := by
    have h5 : k * (2 * x) ≤ k * k := by
      calc k * (2 * x) = d + e := by rw [h2]; ring
        _ ≤ d * e + 1 := hsum
        _ = k * k := by rw [h1]; ring
    have := Nat.le_of_mul_le_mul_left h5 (by omega)
    omega
  have hee : e = 2 * k * x - d := by omega
  exact hdec d hdk x hx ⟨by rw [← hee]; exact h1, h3, h4⟩

lemma part2 : ∀ n ∈ L, IsZero n := by
  intro n hn
  simp only [L, Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact zero_of_sq 2 (by norm_num) (by decide)
  · exact zero_of_sq 3 (by norm_num) (by decide)
  · exact zero_of_sq 4 (by norm_num) (by decide)
  · exact zero_of_sq 5 (by norm_num) (by decide)
  · exact zero_of_sq 7 (by norm_num) (by decide)
  · exact zero_of_sq 8 (by norm_num) (by decide)
  · exact zero_of_sq 9 (by norm_num) (by decide)
  · exact zero_of_sq 11 (by norm_num) (by decide)
  · exact zero_of_sq 12 (by norm_num) (by decide)
  · exact zero_of_sq 13 (by norm_num) (by decide)
  · exact zero_of_sq 15 (by norm_num) (by decide)
  · exact zero_of_sq 16 (by norm_num) (by decide)
  · exact zero_of_sq 17 (by norm_num) (by decide)
  · exact zero_of_sq 19 (by norm_num) (by decide)
  · exact zero_of_sq 20 (by norm_num) (by decide)
  · exact zero_of_sq 21 (by norm_num) (by decide)
  · exact zero_of_sq 23 (by norm_num) (by decide)
  · exact zero_of_sq 24 (by norm_num) (by decide)
  · exact zero_of_sq 25 (by norm_num) (by decide)
  · exact zero_of_sq 27 (by norm_num) (by decide)

lemma part3 (k : ℕ) (hk : 6 ≤ k) (hk4 : k % 4 = 2) : ¬ IsZero (k ^ 2) := by
  obtain ⟨c, rfl⟩ : ∃ c, k = 4 * c + 2 := ⟨k / 4, by omega⟩
  intro hz
  apply hz
  obtain ⟨m, j, hm, hj⟩ := back (4 * c + 2) 1 (16 * c ^ 2 + 16 * c + 3) (2 * c + 1) (by ring)
    (by ring) (by omega) (by omega)
  exact ⟨m, j, hm, (eqn_iff _ _ _).mpr hj⟩

lemma part4 : ¬ IsZero 1225 := by
  intro hz
  exact hz ⟨1, 49, le_rfl, by decide⟩

end A227054H

theorem OMA.solution : type_of% @OMA.S_oeis_a227054_c2.main :=
  ⟨A227054H.part1, A227054H.part2, A227054H.part3, A227054H.part4⟩
