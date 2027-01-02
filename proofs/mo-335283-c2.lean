import OMAStatements.S_mo_335283_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

open OMA.S_mo_335283_c2

theorem OMA.solution : type_of% @OMA.S_mo_335283_c2.main := by
  intro a n ha
  unfold residue at ha
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold mode
    omega
  · intro b k hb he
    unfold residue at hb
    unfold mode at he
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h <;> omega
  · have h : -(mode a n)^2 = 60 * (-15*n^2-a*n) - a^2 := by
      unfold mode
      ring
    rw [h]
    rcases ha with rfl|rfl|rfl|rfl <;> norm_num
  · intro ζ hζ
    have hne : ζ ≠ 0 := by
      intro he
      rw [he] at hζ
      norm_num at hζ
    have h6 : ζ ^ (6:ℤ) = -1 := by exact hζ
    have h12 : ζ ^ (12:ℤ) = 1 := by
      rw [show (12:ℤ) = 6+6 by decide, zpow_add₀ hne, h6]
      ring
    have hphase : ∃ t : ℤ, phaseExponent a - mode a n =
        6 * n + 12*t := by
      unfold phaseExponent mode
      rcases ha with rfl|rfl|rfl|rfl
      · exact ⟨-3*n, by norm_num; ring⟩
      · exact ⟨-3*n-1, by norm_num; ring⟩
      · exact ⟨-3*n-1, by norm_num; ring⟩
      · exact ⟨-3*n-2, by norm_num; ring⟩
    obtain ⟨t, ht⟩ := hphase
    rw [ht, zpow_add₀ hne, zpow_mul, zpow_mul, h6, h12, one_zpow, mul_one]
  · intro P y A B C hy hC
    subst C
    unfold lap
    field_simp
    ring
