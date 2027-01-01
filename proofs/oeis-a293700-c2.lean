import OMAStatements.S_oeis_a293700_c2
import Mathlib

namespace A293700Pf
open Real OMA.S_oeis_a293700_c2

def P (y : ℝ) : Prop := ∃ k : ℤ, π / 4 ≤ y - k * π ∧ y - k * π < arctan 2

theorem tan_window (y : ℝ) : (1 ≤ tan y ∧ tan y < 2) ↔ P y := by
  have hA : arctan 2 < π / 2 := arctan_lt_pi_div_two 2
  have hpi := pi_pos
  constructor
  · rintro ⟨h1, h2⟩
    have hk1 : ((⌊(y + π / 2) / π⌋ : ℤ) : ℝ) ≤ (y + π / 2) / π := Int.floor_le _
    have hk2 : (y + π / 2) / π < ((⌊(y + π / 2) / π⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
    set k : ℤ := ⌊(y + π / 2) / π⌋ with hk
    have e1 : (k : ℝ) * π ≤ y + π / 2 := by rwa [le_div_iff₀ hpi] at hk1
    have e2 : y + π / 2 < ((k : ℝ) + 1) * π := by rwa [div_lt_iff₀ hpi] at hk2
    have htz : tan (y - k * π) = tan y := tan_periodic.sub_int_mul_eq k
    rw [← htz] at h1 h2
    rcases eq_or_lt_of_le (show -(π / 2) ≤ y - k * π by linarith) with he | hlt
    · exfalso
      rw [← he, tan_neg, tan_pi_div_two] at h1
      norm_num at h1
    · have hz2 : y - k * π < π / 2 := by linarith
      have hat := arctan_tan hlt hz2
      refine ⟨k, ?_, ?_⟩
      · rw [← hat, ← arctan_one]
        exact arctan_strictMono.monotone h1
      · rw [← hat]
        exact arctan_strictMono h2
  · rintro ⟨k, h1, h2⟩
    have htz : tan (y - k * π) = tan y := tan_periodic.sub_int_mul_eq k
    have hlt : -(π / 2) < y - k * π := by linarith
    have hz2 : y - k * π < π / 2 := by linarith
    have hat := arctan_tan hlt hz2
    rw [← htz]
    constructor
    · have h1' : arctan 1 ≤ arctan (tan (y - k * π)) := by rw [hat, arctan_one]; exact h1
      exact arctan_strictMono.le_iff_le.1 h1'
    · have h2' : arctan (tan (y - k * π)) < arctan 2 := by rw [hat]; exact h2
      exact arctan_strictMono.lt_iff_lt.1 h2'

theorem inS_iff (i : ℕ) : InA293698 i ↔ 0 < i ∧ P (i : ℝ) := by
  unfold InA293698
  rw [Int.floor_eq_iff, ← tan_window]
  norm_num

theorem alpha_lo : π / 4 + 2921 / 10000 < arctan 2 := by
  have hp1 := pi_gt_d6
  have hp2 := pi_lt_d6
  have hs : sin (2921 / 10000 : ℝ) ≤ 2921 / 10000 := sin_le (by norm_num)
  have hc : 1 - (2921 / 10000 : ℝ) ^ 2 / 2 ≤ cos (2921 / 10000) := one_sub_sq_div_two_le_cos
  have hcp : 0 < cos (π / 4 + 2921 / 10000) := by
    apply cos_pos_of_mem_Ioo; constructor <;> linarith
  have key : 0 < cos (2921 / 10000 : ℝ) - 3 * sin (2921 / 10000) := by nlinarith
  have hsq : 0 < √2 / 2 := by positivity
  have htan : tan (π / 4 + 2921 / 10000) < 2 := by
    rw [tan_eq_sin_div_cos, div_lt_iff₀ hcp]
    rw [sin_add, cos_add, sin_pi_div_four, cos_pi_div_four]
    nlinarith [mul_pos hsq key]
  have hlt : -(π / 2) < π / 4 + 2921 / 10000 := by linarith
  have hlt2 : π / 4 + 2921 / 10000 < π / 2 := by linarith
  have := arctan_strictMono htan
  rwa [arctan_tan hlt hlt2] at this

theorem alpha_hi : arctan 2 < π / 4 + 2 / 5 := by
  have hp1 := pi_gt_d6
  have hp2 := pi_lt_d6
  have hs : (2 / 5 : ℝ) - (2 / 5) ^ 3 / 6 < sin (2 / 5) := sin_gt_sub_cube (by norm_num)
  have hc : cos (2 / 5 : ℝ) ≤ 1 := cos_le_one _
  have hcp : 0 < cos (π / 4 + 2 / 5) := by
    apply cos_pos_of_mem_Ioo; constructor <;> linarith
  have key : 0 < 3 * sin (2 / 5 : ℝ) - cos (2 / 5) := by nlinarith
  have hsq : 0 < √2 / 2 := by positivity
  have htan : 2 < tan (π / 4 + 2 / 5) := by
    rw [tan_eq_sin_div_cos, lt_div_iff₀ hcp]
    rw [sin_add, cos_add, sin_pi_div_four, cos_pi_div_four]
    nlinarith [mul_pos hsq key]
  have hlt : -(π / 2) < π / 4 + 2 / 5 := by linarith
  have hlt2 : π / 4 + 2 / 5 < π / 2 := by linarith
  have := arctan_strictMono htan
  rwa [arctan_tan hlt hlt2] at this

/-- All multiples of π stay at distance at least 2/5 from d. -/
theorem far_all (d : ℝ) (j0 : ℤ) (ha : (j0 : ℝ) * π + 2 / 5 ≤ d) (hb : d ≤ ((j0 : ℝ) + 1) * π - 2 / 5) :
    ∀ j : ℤ, 2 / 5 ≤ |d - j * π| := by
  intro j
  have hpi := pi_pos
  rcases le_or_gt j j0 with h | h
  · have hj : (j : ℝ) ≤ j0 := by exact_mod_cast h
    have : (j : ℝ) * π ≤ j0 * π := mul_le_mul_of_nonneg_right hj hpi.le
    rw [abs_of_nonneg (by linarith)]; linarith
  · have hj : (j0 : ℝ) + 1 ≤ j := by exact_mod_cast h
    have : ((j0 : ℝ) + 1) * π ≤ j * π := mul_le_mul_of_nonneg_right hj hpi.le
    rw [abs_of_neg (by linarith)]; linarith

/-- All multiples of π except j0 π stay at distance at least 2/5 from d. -/
theorem far_but (d : ℝ) (j0 : ℤ) (ha : ((j0 : ℝ) - 1) * π + 2 / 5 ≤ d)
    (hb : d ≤ ((j0 : ℝ) + 1) * π - 2 / 5) : ∀ j : ℤ, j ≠ j0 → 2 / 5 ≤ |d - j * π| := by
  intro j hne
  have hpi := pi_pos
  rcases lt_or_gt_of_ne hne with h | h
  · have hj : (j : ℝ) ≤ j0 - 1 := by
      have : j ≤ j0 - 1 := by omega
      exact_mod_cast this
    have : (j : ℝ) * π ≤ (j0 - 1) * π := mul_le_mul_of_nonneg_right hj hpi.le
    rw [abs_of_nonneg (by linarith)]; linarith
  · have hj : (j0 : ℝ) + 1 ≤ j := by exact_mod_cast h
    have : ((j0 : ℝ) + 1) * π ≤ j * π := mul_le_mul_of_nonneg_right hj hpi.le
    rw [abs_of_neg (by linarith)]; linarith

theorem notP_far (y : ℝ) (m : ℤ) (hm1 : π / 4 ≤ y - m * π) (hm2 : y - m * π < arctan 2)
    (d : ℝ) (hfar : ∀ j : ℤ, 2 / 5 ≤ |d - j * π|) : ¬ P (y + d) := by
  rintro ⟨k, h1, h2⟩
  have hf := hfar (k - m)
  have hA := alpha_hi
  push_cast at hf
  have e : d - ((k : ℝ) - m) * π = (y + d - k * π) - (y - m * π) := by ring
  rw [e] at hf
  have hlt : |(y + d - k * π) - (y - m * π)| < 2 / 5 := abs_lt.2 ⟨by linarith, by linarith⟩
  linarith

theorem notP_near (y : ℝ) (m : ℤ) (d : ℝ) (j0 : ℤ) (hm1 : π / 4 ≤ y - m * π)
    (hm2 : y - m * π < arctan 2) (hfar : ∀ j : ℤ, j ≠ j0 → 2 / 5 ≤ |d - j * π|)
    (hnear : y - m * π + d - j0 * π < π / 4 ∨ arctan 2 ≤ y - m * π + d - j0 * π) :
    ¬ P (y + d) := by
  rintro ⟨k, h1, h2⟩
  have hA := alpha_hi
  by_cases hk : k - m = j0
  · have hk' : (k : ℝ) = m + j0 := by
      have : k = m + j0 := by omega
      exact_mod_cast this
    rw [hk'] at h1 h2
    rcases hnear with h | h
    · linarith
    · linarith
  · have hf := hfar (k - m) hk
    push_cast at hf
    have e : d - ((k : ℝ) - m) * π = (y + d - k * π) - (y - m * π) := by ring
    rw [e] at hf
    have hlt : |(y + d - k * π) - (y - m * π)| < 2 / 5 := abs_lt.2 ⟨by linarith, by linarith⟩
    linarith

theorem P_of (y : ℝ) (m : ℤ) (d : ℝ) (j : ℤ) (h1 : π / 4 ≤ y - m * π + d - j * π)
    (h2 : y - m * π + d - j * π < arctan 2) : P (y + d) := by
  refine ⟨m + j, ?_, ?_⟩
  · push_cast; linarith
  · push_cast; linarith

theorem far_small (d : ℕ) (hd : d ∈ ({1, 2, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18} : Finset ℕ)) :
    ∀ j : ℤ, 2 / 5 ≤ |(d : ℝ) - j * π| := by
  have hp1 := pi_gt_d6
  have hp2 := pi_lt_d6
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact far_all _ 0 (by push_cast; linarith) (by push_cast; linarith)
  · exact far_all _ 0 (by push_cast; linarith) (by push_cast; linarith)
  · exact far_all _ 1 (by push_cast; linarith) (by push_cast; linarith)
  · exact far_all _ 1 (by push_cast; linarith) (by push_cast; linarith)
  · exact far_all _ 2 (by push_cast; linarith) (by push_cast; linarith)
  · exact far_all _ 2 (by push_cast; linarith) (by push_cast; linarith)
  · exact far_all _ 2 (by push_cast; linarith) (by push_cast; linarith)
  · exact far_all _ 3 (by push_cast; linarith) (by push_cast; linarith)
  · exact far_all _ 3 (by push_cast; linarith) (by push_cast; linarith)
  · exact far_all _ 3 (by push_cast; linarith) (by push_cast; linarith)
  · exact far_all _ 4 (by push_cast; linarith) (by push_cast; linarith)
  · exact far_all _ 4 (by push_cast; linarith) (by push_cast; linarith)
  · exact far_all _ 4 (by push_cast; linarith) (by push_cast; linarith)
  · exact far_all _ 5 (by push_cast; linarith) (by push_cast; linarith)
  · exact far_all _ 5 (by push_cast; linarith) (by push_cast; linarith)

/-- Robert Israel's rule: after a member, the next member comes 3, 16 or 19 later. -/
theorem gap (y : ℝ) (hy : P y) : ∃ d : ℕ, (d = 3 ∨ d = 16 ∨ d = 19) ∧ P (y + d) ∧
    ∀ e : ℕ, 0 < e → e < d → ¬ P (y + e) := by
  obtain ⟨m, hm1, hm2⟩ := hy
  have hp1 := pi_gt_d6
  have hp2 := pi_lt_d6
  have hA1 := alpha_lo
  have hA2 := alpha_hi
  have hfs := far_small
  have f3 : ∀ j : ℤ, j ≠ 1 → 2 / 5 ≤ |((3 : ℕ) : ℝ) - j * π| :=
    far_but _ 1 (by push_cast; linarith) (by push_cast; linarith)
  have f6 : ∀ j : ℤ, j ≠ 2 → 2 / 5 ≤ |((6 : ℕ) : ℝ) - j * π| :=
    far_but _ 2 (by push_cast; linarith) (by push_cast; linarith)
  have f16 : ∀ j : ℤ, j ≠ 5 → 2 / 5 ≤ |((16 : ℕ) : ℝ) - j * π| :=
    far_but _ 5 (by push_cast; linarith) (by push_cast; linarith)
  by_cases c3 : π / 4 ≤ y - m * π + 3 - 1 * π
  · refine ⟨3, Or.inl rfl, P_of y m _ 1 (by push_cast; linarith) (by push_cast; linarith), ?_⟩
    intro e he1 he2
    interval_cases e
    · exact notP_far y m hm1 hm2 _ (hfs 1 (by decide))
    · exact notP_far y m hm1 hm2 _ (hfs 2 (by decide))
  · push Not at c3
    have n3 : ¬ P (y + ((3 : ℕ) : ℝ)) :=
      notP_near y m _ 1 hm1 hm2 f3 (Or.inl (by push_cast; linarith))
    have n6 : ¬ P (y + ((6 : ℕ) : ℝ)) :=
      notP_near y m _ 2 hm1 hm2 f6 (Or.inl (by push_cast; linarith))
    have low : ∀ e : ℕ, 0 < e → e < 16 → ¬ P (y + e) := by
      intro e he1 he2
      interval_cases e
      · exact notP_far y m hm1 hm2 _ (hfs 1 (by decide))
      · exact notP_far y m hm1 hm2 _ (hfs 2 (by decide))
      · exact n3
      · exact notP_far y m hm1 hm2 _ (hfs 4 (by decide))
      · exact notP_far y m hm1 hm2 _ (hfs 5 (by decide))
      · exact n6
      · exact notP_far y m hm1 hm2 _ (hfs 7 (by decide))
      · exact notP_far y m hm1 hm2 _ (hfs 8 (by decide))
      · exact notP_far y m hm1 hm2 _ (hfs 9 (by decide))
      · exact notP_far y m hm1 hm2 _ (hfs 10 (by decide))
      · exact notP_far y m hm1 hm2 _ (hfs 11 (by decide))
      · exact notP_far y m hm1 hm2 _ (hfs 12 (by decide))
      · exact notP_far y m hm1 hm2 _ (hfs 13 (by decide))
      · exact notP_far y m hm1 hm2 _ (hfs 14 (by decide))
      · exact notP_far y m hm1 hm2 _ (hfs 15 (by decide))
    by_cases c16 : y - m * π + 16 - 5 * π < arctan 2
    · refine ⟨16, Or.inr (Or.inl rfl), P_of y m _ 5 (by push_cast; linarith) (by push_cast; linarith), low⟩
    · push Not at c16
      refine ⟨19, Or.inr (Or.inr rfl), P_of y m _ 6 (by push_cast; linarith) (by push_cast; linarith), ?_⟩
      intro e he1 he2
      rcases Nat.lt_or_ge e 16 with h | h
      · exact low e he1 h
      · interval_cases e
        · exact notP_near y m _ 5 hm1 hm2 f16 (Or.inr (by push_cast; linarith))
        · exact notP_far y m hm1 hm2 _ (hfs 17 (by decide))
        · exact notP_far y m hm1 hm2 _ (hfs 18 (by decide))

theorem gapS (i : ℕ) (hi : InA293698 i) : ∃ d : ℕ, (d = 3 ∨ d = 16 ∨ d = 19) ∧
    InA293698 (i + d) ∧ ∀ e : ℕ, 0 < e → e < d → ¬ InA293698 (i + e) := by
  rw [inS_iff] at hi
  obtain ⟨d, hd, hP, hno⟩ := gap (i : ℝ) hi.2
  refine ⟨d, hd, ?_, ?_⟩
  · rw [inS_iff]
    refine ⟨by omega, ?_⟩
    push_cast; exact hP
  · intro e he1 he2 hie
    rw [inS_iff] at hie
    apply hno e he1 he2
    have := hie.2
    push_cast at this
    exact this

theorem one_mem : InA293698 1 := by
  rw [inS_iff]
  refine ⟨Nat.one_pos, 0, ?_, ?_⟩
  · have := pi_lt_d6
    push_cast; linarith
  · have := alpha_lo
    have := pi_gt_d6
    push_cast; linarith

theorem exists_ge (N : ℕ) : ∃ i, InA293698 i ∧ N ≤ i := by
  induction N with
  | zero => exact ⟨1, one_mem, Nat.zero_le _⟩
  | succ N ih =>
    obtain ⟨i, hi, hNi⟩ := ih
    obtain ⟨d, hd, hid, _⟩ := gapS i hi
    refine ⟨i + d, hid, ?_⟩
    rcases hd with h | h | h <;> omega

theorem infS : {i | InA293698 i}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨i, hi, hai⟩ := exists_ge (a + 1)
  exact ⟨i, hi, by omega⟩

theorem values (n : ℕ) (hn : 1 ≤ n) : a293700 n = 3 ∨ a293700 n = 16 ∨ a293700 n = 19 := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  have hmono : StrictMono (Nat.nth InA293698) := Nat.nth_strictMono infS
  have ha : InA293698 (Nat.nth InA293698 j) := Nat.nth_mem_of_infinite infS j
  obtain ⟨d, hd, hmem, hno⟩ := gapS _ ha
  obtain ⟨t, _, ht⟩ := Nat.exists_lt_card_nth_eq hmem
  have hd3 : 3 ≤ d := by rcases hd with h | h | h <;> omega
  have hjt : j < t := by
    apply hmono.lt_iff_lt.1
    rw [ht]; omega
  have hle : Nat.nth InA293698 (j + 1) ≤ Nat.nth InA293698 j + d := by
    rw [← ht]; exact hmono.monotone (by omega)
  have hlt : Nat.nth InA293698 j < Nat.nth InA293698 (j + 1) := hmono (Nat.lt_succ_self j)
  have hb : InA293698 (Nat.nth InA293698 (j + 1)) := Nat.nth_mem_of_infinite infS (j + 1)
  have heq : Nat.nth InA293698 (j + 1) = Nat.nth InA293698 j + d := by
    by_contra hne
    have hlt2 : Nat.nth InA293698 (j + 1) < Nat.nth InA293698 j + d := lt_of_le_of_ne hle hne
    apply hno (Nat.nth InA293698 (j + 1) - Nat.nth InA293698 j) (by omega) (by omega)
    have e : Nat.nth InA293698 j + (Nat.nth InA293698 (j + 1) - Nat.nth InA293698 j) =
        Nat.nth InA293698 (j + 1) := by omega
    rw [e]; exact hb
  have hval : a293700 (j + 1) = d := by
    unfold a293700 a293698
    simp only [Nat.add_sub_cancel]
    omega
  rw [hval]; exact hd

end A293700Pf

open OMA.S_oeis_a293700_c2 A293700Pf in
theorem OMA.solution : type_of% @OMA.S_oeis_a293700_c2.main := by
  exact ⟨infS, values⟩
