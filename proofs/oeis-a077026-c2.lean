import OMAStatements.S_oeis_a077026_c2
import Mathlib

namespace OMA.P_oeis_a077026_c2
open OMA.S_oeis_a077026_c2

lemma g_aux (x : ℝ) (q r k : ℕ) (hk : 0 < k) (hr : r < k) (hx : x = (q : ℝ) + (r : ℝ) / k) :
    ⌊x + 1⌋ - ⌊x + 1 / 2⌋ = if 2 * r < k then 1 else 0 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hr' : (r : ℝ) < k := by exact_mod_cast hr
  have hr0 : (0 : ℝ) ≤ (r : ℝ) / k := by positivity
  have hr1 : (r : ℝ) / k < 1 := by rw [div_lt_one hk']; exact hr'
  have e1 : ⌊x + 1⌋ = (q : ℤ) + 1 := by
    rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
  rw [e1]
  split_ifs with h
  · have h' : (r : ℝ) / k < 1 / 2 := by
      rw [div_lt_iff₀ hk']
      have : (2 * r : ℝ) < k := by exact_mod_cast h
      linarith
    have e2 : ⌊x + 1 / 2⌋ = (q : ℤ) := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    rw [e2]; ring
  · have h' : 1 / 2 ≤ (r : ℝ) / k := by
      rw [le_div_iff₀ hk']
      have : (k : ℝ) ≤ 2 * r := by exact_mod_cast (not_lt.mp h)
      linarith
    have e2 : ⌊x + 1 / 2⌋ = (q : ℤ) + 1 := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    rw [e2]; ring

/-- The summand of `a(n)` is 1 exactly when twice the remainder of `n` by `k` is less than `k`. -/
lemma g_eq (n k : ℕ) (hk : 0 < k) :
    ⌊(n : ℝ) / k + 1⌋ - ⌊(n : ℝ) / k + 1 / 2⌋ = if 2 * (n % k) < k then 1 else 0 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  apply g_aux _ (n / k) (n % k) k hk (Nat.mod_lt n hk)
  have h := Nat.div_add_mod n k
  have h' : (n : ℝ) = (k : ℝ) * ((n / k : ℕ) : ℝ) + ((n % k : ℕ) : ℝ) := by exact_mod_cast h.symm
  field_simp
  linarith

/-- `f(n, n-k)` in terms of the remainder of `n` by `k`. -/
lemma f_eq (n k : ℕ) (hk : 0 < k) (hkn : k < n) :
    f (n : ℤ) ((n - k : ℕ) : ℤ) = if 2 * (n % k) < k then 0 else 1 := by
  have hk' : (0 : ℤ) < k := by exact_mod_cast hk
  have habs : |(n : ℤ) - ((n - k : ℕ) : ℤ)| = k := by
    rw [Nat.cast_sub hkn.le]; rw [show (n : ℤ) - ((n : ℤ) - k) = k by ring]; exact abs_of_pos hk'
  unfold f
  rw [habs, Nat.cast_sub hkn.le]
  have h1 : ((n : ℤ) - k) % k = (n : ℤ) % k := by
    rw [Int.sub_emod, Int.emod_self, sub_zero, Int.emod_emod_of_dvd _ (dvd_refl _)]
  have h2 : ((n : ℤ) + ((n : ℤ) - k)) % k = ((n : ℤ) % k + (n : ℤ) % k) % k := by
    rw [Int.add_emod, h1]
  rw [h1, h2]
  have hr : ((n % k : ℕ) : ℤ) = (n : ℤ) % k := Int.natCast_mod n k
  rw [← hr]
  have hr0 : (0 : ℤ) ≤ ((n % k : ℕ) : ℤ) := by positivity
  by_cases h : 2 * (n % k) < k
  · have hlt : ((n % k : ℕ) : ℤ) + ((n % k : ℕ) : ℤ) < k := by exact_mod_cast (by omega : n % k + n % k < k)
    rw [Int.emod_eq_of_lt (by linarith) hlt]
    simp [h]
  · have hge : (k : ℤ) ≤ ((n % k : ℕ) : ℤ) + ((n % k : ℕ) : ℤ) := by exact_mod_cast (by omega : k ≤ n % k + n % k)
    have hm := Int.emod_lt_of_pos (((n % k : ℕ) : ℤ) + ((n % k : ℕ) : ℤ)) hk'
    rw [if_pos (by intro he; rw [he] at hm; linarith), if_neg h]

theorem main' :
    ∀ n : ℕ, 1 ≤ n → a n = 1 + ∑ k ∈ Finset.Icc 1 (n - 1), (1 - f (n : ℤ) (k : ℤ)) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold a
  rw [Finset.sum_Icc_succ_top (by omega), Nat.add_sub_cancel, g_eq _ _ (by omega),
    Nat.mod_self, if_pos (by omega), add_comm]
  congr 1
  apply Finset.sum_nbij' (fun k => m + 1 - k) (fun k => m + 1 - k)
  · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
  · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
  · intro k hk; simp only [Finset.mem_Icc] at hk; omega
  · intro k hk; simp only [Finset.mem_Icc] at hk; omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    rw [g_eq _ _ (by omega), f_eq (m + 1) k (by omega) (by omega)]
    split_ifs <;> simp

end OMA.P_oeis_a077026_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a077026_c2.main :=
  OMA.P_oeis_a077026_c2.main'
