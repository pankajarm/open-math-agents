import OMAStatements.S_mo_158130_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_158130_c2

open scoped ComplexConjugate

theorem OMA.solution : type_of% @OMA.S_mo_158130_c2.main := by
  intro χ h0 hadd
  have half : ∀ t, χ (t/2) = χ (-(t/2)) → χ t = 1 := by
    intro t h
    calc
      χ t = χ (t/2+t/2) := by ring_nf
      _ = χ (t/2) * χ (t/2) := hadd _ _
      _ = χ (t/2) * χ (-(t/2)) := congrArg (χ (t/2) * ·) h
      _ = 1 := by rw [← hadd, add_neg_cancel, h0]
  constructor
  · constructor
    · intro h r z w
      simp only [num, h]
    · intro heq t
      apply half
      simpa only [num, one_mul, zero_mul, add_zero] using heq (t/2) 1 0
  · rintro ⟨t,ht⟩
    let r := t/2
    have hne : χ r ≠ χ (-r) := mt (half t) ht
    have hr : r ≠ 0 := fun h => hne (by rw [h, neg_zero])
    refine ⟨r, hr, ?_⟩
    intro h a b _ _ hn he hb hp W
    have formula : ∀ s z w,
        W s z w * num χ s z w - W s z w * num χ (-s) z w =
        ((h s * Complex.normSq (num χ s z w - num χ (-s) z w) : ℝ) : ℂ) := by
      intro s z w
      rw [← mul_sub, Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self]
      exact mul_assoc _ _ _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro s z w
      simp only [W, weight, he, num, neg_neg]
      rw [add_comm (w * χ (-s)), add_comm (w * χ s)]
    · intro s z w c
      have scale : ∀ x, num χ x (c*z) (c*w) = c * num χ x z w := by
        intro x
        unfold num
        ring
      simp only [W, weight, scale, ← mul_sub, map_mul]
      ring
    · intro s z w hw
      apply hb
      intro hs
      exact hw (by simp only [W, weight, hs, Complex.ofReal_zero, zero_mul])
    · intro s z w
      exact ⟨_, mul_nonneg (hn s) (Complex.normSq_nonneg _), formula s z w⟩
    · rw [formula, Complex.ofReal_re]
      apply mul_pos hp
      apply Complex.normSq_pos.mpr
      intro eq
      apply hne
      simp only [num, neg_neg] at eq
      apply sub_eq_zero.mp
      linear_combination eq / 2
