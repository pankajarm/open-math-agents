import OMAStatements.S_mo_376678_c2
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.GroupWithZero.Divisibility

open OMA.S_mo_376678_c2

theorem OMA.solution : type_of% @OMA.S_mo_376678_c2.main := by
  intro A ringA domainA D surj
  have sq (x : A) : x^2 = 0 ↔ x = 0 := by
    rw [pow_two, mul_eq_zero, or_self]
  have expand (f : A) (hf : residual D f = 0) (u v : A) :
      squareJet (jet D f u v) = (0, 0, (variation D f u)^2) := by
    simp [squareJet, jet, hf]
  have hz : residual D 0 = 0 := by simp [residual]
  have lin : variation D 0 = D := by
    funext u
    simp [variation]
  refine ⟨fun f => sq _, ?_, (by rw [lin]; exact surj), ?_⟩
  · intro f hf u v
    refine ⟨expand f hf u v, ?_⟩
    constructor
    · rintro ⟨w, hw⟩
      rw [expand f hf u w] at hw
      exact (sq _).mp (congrArg (fun t : A × A × A => t.2.2) hw)
    · intro hu
      exact ⟨0, by rw [expand f hf, hu, zero_pow (by decide : 2 ≠ 0)]⟩
  obtain ⟨u, hu⟩ := surj 1
  refine ⟨u, ?_⟩
  intro v
  rw [expand _ hz, lin, hu, one_pow]
