import OMAStatements.S_mo_470949
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_470949_pf

noncomputable def a (α : ℝ) (i : ℕ) : ℝ := ((i : ℝ) + 1) ^ (-α)

lemma a_pos (α : ℝ) (i : ℕ) : 0 < a α i := by
  unfold a; positivity

lemma a_lt (α : ℝ) (hα : 0 < α) {i j : ℕ} (h : i < j) : a α j < a α i := by
  unfold a
  apply Real.rpow_lt_rpow_of_neg (by positivity) _ (by linarith)
  exact_mod_cast Nat.add_lt_add_right h 1

lemma a_le (α : ℝ) (hα : 0 < α) {i j : ℕ} (h : i ≤ j) : a α j ≤ a α i := by
  rcases h.lt_or_eq with h | h
  · exact (a_lt α hα h).le
  · rw [h]

noncomputable def sp (α : ℝ) (n : ℕ) (bits : Fin n → Bool) (i : Fin n) : ℝ :=
  if bits i then (a α i.val + a α (i.val + 1)) / 2 else a α i.val

lemma sp_ge (α : ℝ) (hα : 0 < α) (n : ℕ) (bits : Fin n → Bool) (i : Fin n) :
    a α (i.val + 1) < sp α n bits i := by
  have := a_lt α hα (Nat.lt_succ_self i.val)
  unfold sp; split_ifs <;> linarith

lemma sp_le (α : ℝ) (hα : 0 < α) (n : ℕ) (bits : Fin n → Bool) (i : Fin n) :
    sp α n bits i ≤ a α i.val := by
  have := a_lt α hα (Nat.lt_succ_self i.val)
  unfold sp; split_ifs <;> linarith

lemma low (α : ℝ) (hα : 0 < α) (i : ℕ) :
    (2 : ℝ) ^ (-α) * ((i : ℝ) + 1) ^ (-α) ≤ a α (i + 1) := by
  unfold a
  rw [← Real.mul_rpow (by norm_num) (by positivity)]
  apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
  push_cast; linarith

theorem res : ∀ (α : ℝ), 0 < α → ∀ n : ℕ,
    ∃ (sample : (Fin n → Bool) → Matrix (Fin n) (Fin n) ℝ)
      (spectrum : (Fin n → Bool) → Fin n → ℝ),
      Function.Injective sample ∧
      ∀ bits, (sample bits).PosSemidef ∧ StrictAnti (spectrum bits) ∧
        (sample bits).charpoly = ∏ i, (Polynomial.X - Polynomial.C (spectrum bits i)) ∧
        ∀ i, (2 : ℝ) ^ (-α) * ((i.val : ℝ) + 1) ^ (-α) ≤ spectrum bits i ∧
          spectrum bits i ≤ ((i.val : ℝ) + 1) ^ (-α) := by
  intro α hα n
  refine ⟨fun bits => Matrix.diagonal (sp α n bits), sp α n, ?_, fun bits => ⟨?_, ?_, ?_, ?_⟩⟩
  · intro b1 b2 h
    have h2 : sp α n b1 = sp α n b2 := Matrix.diagonal_injective h
    funext i
    have h3 := congrFun h2 i
    have := a_lt α hα (Nat.lt_succ_self i.val)
    unfold sp at h3
    cases hb1 : b1 i <;> cases hb2 : b2 i <;> simp only [hb1, hb2] at h3 <;> first | rfl | (exfalso; simp at h3; linarith)
  · apply Matrix.PosSemidef.diagonal
    intro i
    have := sp_ge α hα n bits i
    have := a_pos α (i.val + 1)
    simp only [Pi.zero_apply]; linarith
  · intro i j hij
    have h1 := sp_le α hα n bits j
    have h2 := sp_ge α hα n bits i
    have h3 := a_le α hα (show i.val + 1 ≤ j.val from hij)
    linarith
  · exact Matrix.charpoly_diagonal _
  · intro i
    refine ⟨?_, sp_le α hα n bits i⟩
    have := low α hα i.val
    have := sp_ge α hα n bits i
    linarith

end OMA.S_mo_470949_pf

theorem OMA.solution : type_of% @OMA.S_mo_470949.main := OMA.S_mo_470949_pf.res
