import OMAStatements.S_oeis_a194959_c2
import Mathlib

/-
Route. The closed form of the rows g(r) and of the triangle T(n,k) = A(n+1-k,k) is taken from the proof of
the earlier edition oeis-a194959 by @Genbox (pull request 42532, lemmas L through A_eq, copied with credit).
The formula of A210535 at index r(r-1)/2 + j has t = r - 1 (the square root of 8m - 7 lies in
[2r - 1, 2r]), i = j and v = floor((2j + 1)/(r + 2)), which is 1 exactly when 2j >= r + 1.
-/

namespace OMA.P_oeis_a194959_c2

open OMA.S_oeis_a194959_c2

/-- closed form of row r -/
def L (r : ℕ) : List ℕ := (List.range r).map fun j => if 2 * j + 1 ≤ r then 2 * j + 1 else 2 * (r - j)

theorem L_length (r : ℕ) : (L r).length = r := by simp [L]

theorem L_getElem? (r j : ℕ) : (L r)[j]? = if j < r then some (if 2 * j + 1 ≤ r then 2 * j + 1 else 2 * (r - j)) else none := by
  by_cases h : j < r <;> simp [L, h]

theorem insert_step (r : ℕ) : (L r).insertIdx ((r + 1) / 2) (r + 1) = L (r + 1) := by
  apply List.ext_getElem?
  intro j
  rcases lt_trichotomy j ((r + 1) / 2) with h | h | h
  · rw [List.getElem?_insertIdx_of_lt h, L_getElem?, L_getElem?]
    have h1 : j < r := by omega
    have h2 : j < r + 1 := by omega
    have h3 : 2 * j + 1 ≤ r := by omega
    have h4 : 2 * j + 1 ≤ r + 1 := by omega
    simp [h1, h2, h3, h4]
  · subst h
    rw [List.getElem?_insertIdx_self, if_pos (by simp [L_length]; omega)]
    rw [L_getElem?]
    have h2 : (r + 1) / 2 < r + 1 := by omega
    simp only [h2, if_true]
    congr 1
    split_ifs with h5
    · omega
    · omega
  · rw [List.getElem?_insertIdx_of_gt h, L_getElem?, L_getElem?]
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    by_cases h1 : i < r
    · have h2 : i + 1 < r + 1 := by omega
      have h3 : ¬ (2 * i + 1 ≤ r) := by omega
      have h4 : ¬ (2 * (i + 1) + 1 ≤ r + 1) := by omega
      simp only [h1, h2, if_true, h3, h4, if_false]
      congr 1
      omega
    · have h2 : ¬ (i + 1 < r + 1) := by omega
      simp [h1, h2]

theorem g_eq (r : ℕ) : g r = L r := by
  induction r with
  | zero => simp [g, L]
  | succ n ih =>
    rw [g, ih]
    have : p (n + 1) - 1 = (n + 1) / 2 := by simp [p]
    rw [this, insert_step]

theorem sum_range_len (s : ℕ) : (((List.range s).map fun i => g (i + 1)).flatten).length = s * (s + 1) / 2 := by
  induction s with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.flatten_append]
    simp only [List.length_append, ih, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil]
    rw [g_eq, L_length]
    have : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
    rw [this]
    omega

theorem a_pos (s k : ℕ) (hk : 1 ≤ k) (hks : k ≤ s + 1) :
    a (s * (s + 1) / 2 + k) = (L (s + 1))[k - 1]?.getD 0 := by
  unfold a
  obtain ⟨M, hM⟩ : ∃ M, s * (s + 1) / 2 + k = s + 1 + M := ⟨s * (s + 1) / 2 + k - (s + 1), by
    have : s + 1 ≤ s * (s + 1) / 2 + k := by
      rcases Nat.eq_zero_or_pos s with h | h
      · subst h; simp; omega
      · have : s * (s + 1) ≥ 2 * s := by nlinarith
        omega
    omega⟩
  rw [show s * (s + 1) / 2 + k = s + 1 + M from hM, List.range_add, List.map_append, List.flatten_append]
  rw [List.range_succ, List.map_append, List.flatten_append]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
  rw [List.append_assoc]
  have hlen := sum_range_len s
  have hidx : s + 1 + M - 1 = (((List.range s).map fun i => g (i + 1)).flatten).length + (k - 1) := by
    rw [hlen]; omega
  rw [hidx, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left (by rw [g_eq, L_length]; omega), g_eq]

theorem A_eq (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    A k (n + 1 - k) = if n + 1 ≤ 2 * k then 2 * n + 1 - 2 * k else 2 * k := by
  obtain ⟨s, rfl⟩ : ∃ s, n = s + 1 := ⟨n - 1, by omega⟩
  unfold A
  have e1 : k + (s + 1 + 1 - k) - 1 = s + 1 := by omega
  have e2 : k + (s + 1 + 1 - k) - 2 = s := by omega
  rw [e1, e2, show (s + 1) * s / 2 = s * (s + 1) / 2 by rw [mul_comm]]
  rw [a_pos s (s + 1 + 1 - k) (by omega) (by omega), L_getElem?]
  have h1 : s + 1 + 1 - k - 1 < s + 1 := by omega
  simp only [h1, if_true, Option.getD_some]
  by_cases h : s + 1 + 1 ≤ 2 * k
  · have : 2 * (s + 1 + 1 - k - 1) + 1 ≤ s + 1 := by omega
    simp only [this, if_true, h]
    omega
  · have : ¬ 2 * (s + 1 + 1 - k - 1) + 1 ≤ s + 1 := by omega
    simp only [this, if_false, h]
    omega

theorem U_eq (s j : ℕ) (hj : 1 ≤ j) (hjs : j ≤ s + 1) :
    U (s + 1) j = if s + 2 ≤ 2 * j then 2 * (s : ℤ) + 3 - 2 * j else 2 * (j : ℤ) := by
  have hev : 2 * (s * (s + 1) / 2) = s * (s + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self s)
  set q := s * (s + 1) / 2 with hq
  set P := s * (s + 1) with hP
  have hidx : (s + 1) * (s + 1 - 1) / 2 + j = q + j := by
    rw [Nat.add_sub_cancel, mul_comm]
  have sq1 : (2 * s + 1) * (2 * s + 1) = 4 * P + 1 := by rw [hP]; ring
  have sq2 : (2 * s + 3) * (2 * s + 3) = 4 * P + 8 * s + 9 := by rw [hP]; ring
  have hlo : 2 * s + 1 ≤ Nat.sqrt (8 * (q + j) - 7) := Nat.le_sqrt.mpr (by omega)
  have hhi : Nat.sqrt (8 * (q + j) - 7) < 2 * s + 3 := Nat.sqrt_lt.mpr (by omega)
  have ht : (Nat.sqrt (8 * (q + j) - 7) - 1) / 2 = s := by omega
  simp only [U, b]
  rw [hidx, ht, ← hq, ← hP]
  have hi : q + j - q = j := by omega
  have hv2 : 2 * (q + j) + 1 - P = 2 * j + 1 := by omega
  rw [hi, hv2]
  set v := (2 * j + 1) / (s + 3) with hv
  have hvlt : v < 2 := by
    rw [hv, Nat.div_lt_iff_lt_mul (by omega)]; omega
  by_cases h : s + 2 ≤ 2 * j
  · have hv1 : 1 ≤ v := by rw [hv, Nat.le_div_iff_mul_le (by omega)]; omega
    have : v = 1 := by omega
    rw [this, if_pos h]; push_cast; ring
  · have hv0 : v = 0 := by
      rw [hv]; exact Nat.div_eq_of_lt (by omega)
    rw [hv0, if_neg h]; push_cast; ring

end OMA.P_oeis_a194959_c2

open OMA.S_oeis_a194959_c2 OMA.P_oeis_a194959_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a194959_c2.main := by
  intro n k hk hkn
  obtain ⟨s, rfl⟩ : ∃ s, n = s + 1 := ⟨n - 1, by omega⟩
  have h1 := A_eq (s + 1) (s + 1 + 1 - k) (by omega) (by omega)
  rw [show s + 1 + 1 - (s + 1 + 1 - k) = k by omega] at h1
  rw [h1, U_eq s (s + 1 + 1 - k) (by omega) (by omega)]
  by_cases h : s + 1 + 1 ≤ 2 * (s + 1 + 1 - k)
  · rw [if_pos h, if_pos (by omega)]; push_cast [show 2 * (s + 1 + 1 - k) ≤ 2 * (s + 1) + 1 by omega]
    omega
  · rw [if_neg h, if_neg (by omega)]; push_cast [show k ≤ s + 1 + 1 by omega]; ring
