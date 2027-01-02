import OMAStatements.S_mo_481313_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open OMA.S_mo_481313_c2

theorem OMA.solution : type_of% @OMA.S_mo_481313_c2.main := by
  constructor
  · rintro a b c ⟨x,y,z,w⟩
    constructor <;> simp only [H,D,K,Prod.mk.injEq] <;>
      repeat' first | constructor | ring
  rintro P add sm d k ⟨x,y,z,h,hne⟩
  have axis (a b c : ℝ) (v : P a b c) (ha : a ≠ 0) : P 1 0 0 := by
    have h₂ := d _ _ _ (d _ _ _ v)
    have h₃ : P (a+a) 0 0 := by
      simpa using add _ _ _ _ _ _ v h₂
    have hn : a+a ≠ 0 := by
      rw [← two_mul]
      exact mul_ne_zero two_ne_zero ha
    simpa [hn] using sm (a+a)⁻¹ _ _ _ h₃
  have X : P 1 0 0 := by
    rcases hne with e|e|e
    · exact axis _ _ _ h e
    · exact axis _ _ _ (k _ _ _ h) e
    exact axis _ _ _ (k _ _ _ (d _ _ _ h)) (neg_ne_zero.mpr e)
  have Y : P 0 1 0 := by simpa using k _ _ _ X
  have Z : P 0 0 1 := by simpa using d _ _ _ Y
  intro a b c
  have A := sm a _ _ _ X
  have B := sm b _ _ _ Y
  have C := sm c _ _ _ Z
  simpa using add _ _ _ _ _ _ (add _ _ _ _ _ _ A B) C
