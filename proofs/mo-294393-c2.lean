import OMAStatements.S_mo_294393_c2
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.CharZero.Defs

open OMA.S_mo_294393_c2

theorem OMA.solution : type_of% @OMA.S_mo_294393_c2.main := by
  intro R inst char
  constructor
  · intro a x t
    have step (b x y z : R) : b*(t*x)*(t*y)*(t*z) = t^3*b*x*y*z := by ring
    simp only [form, scale, step]
  · intro P d w h nz
    obtain ⟨a,ha⟩ := nz
    have force (v : Nat) (hv : centralWeight P v) : 3*d = 4*v := by
      have h2 : (2:R) ≠ 0 := by norm_num
      have e := hv 2 h2 a
      rw [h, ← pow_mul, ← pow_mul] at e
      have he : (2:R)^(3*d) = (2:R)^(4*v) := mul_right_cancel₀ ha e
      apply (Nat.pow_right_inj (a := 2) (by decide)).mp
      apply Nat.cast_injective (R := R)
      simpa using he
    refine ⟨⟨force w,?_⟩,?_,?_⟩
    · intro he t ht b
      rw [h, ← pow_mul, ← pow_mul, he]
    · intro hd hz
      have e := force 0 hz
      omega
    · intro hw hd
      have e := force w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
      · have ht : w = 6 := by omega
        subst w
        decide
      · have ht : w = 12 := by omega
        subst w
        decide
      · have ht : w = 18 := by omega
        subst w
        decide
      · have ht : w = 24 := by omega
        subst w
        decide
      · have ht : w = 30 := by omega
        subst w
        decide
      · have ht : w = 75 := by omega
        subst w
        decide
