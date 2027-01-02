import OMAStatements.S_mo_332688_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open OMA.S_mo_332688_c2

theorem OMA.solution : type_of% @OMA.S_mo_332688_c2.main := by
  intro E K J init kin zero mono scale mass law
  have pos (s : ℝ) (hs : 0 ≤ s) : 0 < damping s := by
    apply div_pos (by norm_num)
    nlinarith
  let loss := fun s => damping s * K s
  have upper (t : ℝ) (ht : 0 ≤ t) : E t ≤ E 0 := by
    have h := mono t ht (fun _ => 0) loss
      (fun s hs _ => mul_nonneg (pos s hs).le (kin s hs).1)
    rw [zero t ht] at h
    unfold loss at h
    linarith [law t ht]
  have lower (t : ℝ) (ht : 0 ≤ t) : E 0 / 2 ≤ E t := by
    have h := mono t ht loss (fun s => damping s * E 0)
      (fun s hs _ => mul_le_mul_of_nonneg_left ((kin s hs).2.trans (upper s hs)) (pos s hs).le)
    rw [scale t ht, mass t ht] at h
    have hm : t / (4 * (1+t)) ≤ 1/4 := by
      apply (div_le_iff₀ (by linarith : 0 < 4 * (1+t))).2
      linarith
    have hfinal := h.trans (mul_le_mul_of_nonneg_left hm init.le)
    unfold loss at hfinal
    linarith [law t ht]
  constructor
  · intro t ht
    refine ⟨pos t ht, ?_, lower t ht, upper t ht⟩
    unfold damping
    apply (div_le_iff₀ (by nlinarith : 0 < 4 * (1+t)^2)).2
    nlinarith
  intro tends
  obtain ⟨T, hT⟩ := tends (E 0 / 2) (by linarith)
  have h := hT (max T 0) (le_max_left _ _)
  exact h.not_ge ((lower _ (le_max_right _ _)).trans (le_abs_self _))
