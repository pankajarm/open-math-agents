import OMAStatements.S_arxiv_1911_11246_c2
import Mathlib

namespace AxA1911

open OMA.S_arxiv_1911_11246_c2

def flipAt {n : ℕ} (i : Fin n) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun a := Function.update a i (!a i)
  invFun a := Function.update a i (!a i)
  left_inv a := by
    funext x; by_cases h : x = i
    · subst h; simp
    · simp [Function.update, h]
  right_inv a := by
    funext x; by_cases h : x = i
    · subst h; simp
    · simp [Function.update, h]

theorem sgn_flip {n : ℕ} (i : Fin n) (a : Fin n → Bool) (k : ℕ) :
    sgn (flipAt i a) k = if k = i.val then - sgn a k else sgn a k := by
  unfold sgn flipAt
  by_cases hk : k < n
  · simp only [hk, dite_true, Equiv.coe_fn_mk]
    by_cases h : k = i.val
    · have : (⟨k, hk⟩ : Fin n) = i := Fin.ext h
      simp only [Function.update_self, h, if_true]
      cases a i <;> simp
    · have : (⟨k, hk⟩ : Fin n) ≠ i := fun e => h (congrArg Fin.val e)
      simp [Function.update_of_ne this, h]
  · have : k ≠ i.val := by omega
    simp [hk, this]

theorem sgn_sq {n : ℕ} (a : Fin n → Bool) (k : ℕ) (hk : k < n) : sgn a k * sgn a k = 1 := by
  unfold sgn; simp only [hk, dite_true]; cases a ⟨k, hk⟩ <;> simp

theorem sum_zero_of_flip {n : ℕ} (i : Fin n) (f : (Fin n → Bool) → ℝ)
    (h : ∀ a, f (flipAt i a) = - f a) : ∑ a, f a = 0 := by
  have e : ∑ a, f a = ∑ a, f (flipAt i a) := (Equiv.sum_comp (flipAt i) f).symm
  simp only [h, Finset.sum_neg_distrib] at e
  linarith

theorem four_sum {n u j k : ℕ} (hu : 1 ≤ u) (hj : j + u < n) (hk : k + u < n) :
    ∑ a : Fin n → Bool, sgn a j * sgn a (j + u) * (sgn a k * sgn a (k + u)) =
      if j = k then 2 ^ n else 0 := by
  by_cases hjk : j = k
  · subst hjk
    simp only [if_true]
    have : ∀ a : Fin n → Bool, sgn a j * sgn a (j + u) * (sgn a j * sgn a (j + u)) = 1 := by
      intro a
      have h1 := sgn_sq a j (by omega)
      have h2 := sgn_sq a (j + u) hj
      calc _ = (sgn a j * sgn a j) * (sgn a (j + u) * sgn a (j + u)) := by ring
        _ = 1 := by rw [h1, h2]; ring
    simp [this, Finset.card_univ, Fintype.card_bool]
  · simp only [hjk, if_false]
    rcases Nat.lt_or_gt_of_ne hjk with hl | hl
    · apply sum_zero_of_flip ⟨j, by omega⟩
      intro a
      simp only [sgn_flip]
      simp only [show j + u ≠ j by omega, show k ≠ j by omega, show k + u ≠ j by omega,
        if_true, if_false]
      ring
    · apply sum_zero_of_flip ⟨k, by omega⟩
      intro a
      simp only [sgn_flip]
      simp only [show j + u ≠ k by omega, show j ≠ k by omega, show k + u ≠ k by omega,
        if_true, if_false]
      ring

theorem sum_acorr_sq {n u : ℕ} (hu : 1 ≤ u) :
    ∑ a : Fin n → Bool, acorr a u ^ 2 = ((n - u : ℕ) : ℝ) * 2 ^ n := by
  unfold acorr
  simp only [sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun j hj => Finset.sum_comm)]
  rw [Finset.sum_congr rfl (fun j hj => Finset.sum_congr rfl (fun k hk =>
    four_sum hu (by simp at hj; omega) (by simp at hk; omega)))]
  simp only [Finset.sum_ite_eq, Finset.mem_range]
  rw [Finset.sum_congr rfl (fun x hx => if_pos (Finset.mem_range.mp hx))]
  simp

theorem sum_ico (n : ℕ) : ∑ u ∈ Finset.Ico 1 n, ((n - u : ℕ) : ℝ) * 2 = (n : ℝ) * (n - 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with h0 | hp
    · subst h0; simp
    rw [Finset.sum_Ico_succ_top (by omega)]
    have : ∀ u ∈ Finset.Ico 1 m, ((m + 1 - u : ℕ) : ℝ) * 2 = ((m - u : ℕ) : ℝ) * 2 + 2 := by
      intro u hu
      simp only [Finset.mem_Ico] at hu
      rw [show m + 1 - u = (m - u) + 1 by omega]
      push_cast; ring
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ih]
    simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    rw [show m + 1 - m = 1 by omega]
    rw [Nat.cast_sub (by omega : 1 ≤ m)]
    push_cast; ring

theorem aux : type_of% @OMA.S_arxiv_1911_11246_c2.main := by
  intro n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : ∑ a : Fin n → Bool, recipMerit a = 2 ^ n * (((n : ℝ) - 1) / n) := by
    unfold recipMerit
    rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun u hu => sum_acorr_sq (Finset.mem_Ico.mp hu).1)]
    have h2 := sum_ico n
    rw [← Finset.sum_mul] at h2
    have h3 : ∑ u ∈ Finset.Ico 1 n, ((n - u : ℕ) : ℝ) * 2 ^ n =
        (∑ u ∈ Finset.Ico 1 n, ((n - u : ℕ) : ℝ)) * 2 ^ n := by rw [Finset.sum_mul]
    rw [h3]
    field_simp
    nlinarith [h2]
  constructor
  · rw [hs]; field_simp
  · have hne : (Finset.univ : Finset (Fin n → Bool)).Nonempty := Finset.univ_nonempty
    have hle : ∑ a : Fin n → Bool, recipMerit a ≤ ∑ _a : Fin n → Bool, ((n : ℝ) - 1) / n := by
      rw [hs]; simp [Finset.card_univ, Fintype.card_bool]
    obtain ⟨a, _, ha⟩ := Finset.exists_le_of_sum_le hne hle
    exact ⟨a, ha⟩

end AxA1911

theorem OMA.solution : type_of% @OMA.S_arxiv_1911_11246_c2.main := AxA1911.aux
