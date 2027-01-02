import OMAStatements.S_mo_511979_c2
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open OMA.S_mo_511979_c2

private theorem criterion {F : Type} [Field F] {l m : ℤ} (hm : m < l)
    (a b c : F) : stable l m a b c ↔ c ≠ 0 := by
  constructor
  · intro hs he
    subst c
    have h : admissible l m l ((1:F),0) := by simp [admissible]
    have bad := hs l _ h ⟨a, by simp [theta]⟩
    omega
  · rintro hc d ⟨x,y⟩ ⟨hv, _, hy⟩ ⟨t, ht⟩
    have h : y ≠ 0 := by
      intro hz
      subst y
      have hcx : c*x = 0 := by simpa [theta] using congrArg Prod.snd ht
      have hx := (mul_eq_zero.mp hcx).resolve_left hc
      exact hv (by rw [hx])
    have hd : d ≤ m := hy h
    omega

theorem OMA.solution : type_of% @OMA.S_mo_511979_c2.main := by
  intro F inst l m hm a b c
  refine ⟨criterion hm a b c, ?_, ?_, ?_⟩
  · simp [criterion hm]
  · intro x
    simp [theta]
  intro hc u v w
  constructor
  · rintro ⟨hdet, he⟩
    have h₁ := congrArg Prod.fst (he (1,0))
    have h₂ := congrArg Prod.snd (he (1,0))
    simp [theta, upper] at h₁ h₂
    have hv : v = 0 := (mul_eq_zero.mp (show v*c = 0 by
      linear_combination h₁)).resolve_right hc
    have huw : u = w := mul_right_cancel₀ hc (by
      rw [mul_comm u]
      exact h₂.symm)
    refine ⟨hv, huw, ?_⟩
    rw [← huw] at hdet
    have fac : (u-1)*(u+1) = 0 := by linear_combination hdet
    exact (mul_eq_zero.mp fac).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left
  · rintro ⟨rfl, rfl, hsign⟩
    constructor
    · rcases hsign with h | h <;> simp [h]
    · intro x
      apply Prod.ext <;> simp only [theta, upper] <;> ring
