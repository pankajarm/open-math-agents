import OMAStatements.S_mo_377320_c2
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open OMA.S_mo_377320_c2

theorem OMA.solution : type_of% @OMA.S_mo_377320_c2.main := by
  intro X d A M u _ hd hM vert flat
  let S := fun x => {b : ℝ | ∃ t : ℝ, 0 < t ∧ b = u x t - M x*t}
  let v := fun x => sSup (S x)
  have trace : ∀ x ∈ A, ∀ t : ℝ, 0 < t → |u x t - v x| ≤ M x*t := by
    intro x hx t ht
    have touch : u x t - M x*t ∈ S x := ⟨t,ht,rfl⟩
    have bound : ∀ b ∈ S x, b ≤ u x t + M x*t := by
      rintro b ⟨s,hs,rfl⟩
      have hdif : |s-t| ≤ s+t := abs_le.mpr ⟨by linarith, by linarith⟩
      have hv := le_trans (vert x hx s t hs ht) (mul_le_mul_of_nonneg_left hdif (hM x hx))
      linarith [(abs_le.mp hv).2]
    have lo : u x t - M x*t ≤ v x :=
      le_csSup (show BddAbove (S x) from ⟨_,bound⟩) touch
    have hi : v x ≤ u x t + M x*t := csSup_le ⟨_,touch⟩ bound
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨v, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨h₁,h₂⟩ := abs_le.mp (trace x hx 1 (by norm_num))
    have h₃ := le_abs_self (u x 1)
    have h₄ := neg_le_abs (u x 1)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro x hx y t ht hdxy
    obtain ⟨h₁,h₂⟩ := abs_le.mp (trace x hx t ht)
    obtain ⟨h₃,h₄⟩ := abs_le.mp
      ((flat x hx y t ht hdxy).trans (mul_le_mul_of_nonneg_left hdxy (hM x hx)))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro x hx y hy hxy
    have hp := hd x y hxy
    obtain ⟨h₁,h₂⟩ := abs_le.mp (trace x hx _ hp)
    obtain ⟨h₃,h₄⟩ := abs_le.mp (trace y hy _ hp)
    obtain ⟨h₅,h₆⟩ := abs_le.mp (flat x hx y _ hp le_rfl)
    have h₇ := mul_nonneg (hM y hy) hp.le
    exact abs_le.mpr ⟨by linarith, by linarith⟩
