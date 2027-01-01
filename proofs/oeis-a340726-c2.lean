import OMAStatements.S_oeis_a340726_c2
import Mathlib.Init

open OMA.S_oeis_a340726_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a340726_c2.main := by
  intro V I x y
  have classify : bridge V I x y ↔ ∃ t : Nat,
      V = 11*t ∧ I = 13*t ∧ x = 5*t ∧ y = 4*t := by
    unfold bridge
    constructor
    · intro h
      exact ⟨x-y, by omega⟩
    · rintro ⟨t,rfl,rfl,rfl,rfl⟩
      omega
  refine ⟨classify, ?_, ?_⟩
  · intro h
    obtain ⟨t,rfl,rfl,rfl,rfl⟩ := classify.mp h
    unfold losses
    rw [show 11*t - 5*t = 6*t by omega,
      show 11*t - 4*t = 7*t by omega, show 5*t - 4*t = t by omega]
    grind
  · constructor
    · rintro ⟨h,hg⟩
      obtain ⟨t,rfl,rfl,rfl,rfl⟩ := classify.mp h
      rw [Nat.gcd_mul_right, show Nat.gcd 11 13 = 1 by decide, Nat.one_mul] at hg
      subst t
      decide
    · rintro ⟨rfl,rfl,rfl,rfl,_⟩
      exact ⟨classify.mpr ⟨1,rfl,rfl,rfl,rfl⟩, by decide⟩
