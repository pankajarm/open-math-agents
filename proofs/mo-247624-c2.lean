import OMAStatements.S_mo_247624_c2
import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Nat.Basic

open OMA.S_mo_247624_c2

theorem OMA.solution : type_of% @OMA.S_mo_247624_c2.main := by
  intro p P₀ H₀ P H B _ _ _ _ _ c₀ c r s v hp hc hr square ex₁ ex₂ tors tame
  constructor
  · intro vanish h
    obtain ⟨L,rfl⟩ := (ex₁ h).mp (vanish _)
    obtain ⟨M,rfl⟩ := hr L
    exact ⟨c₀ M,square M⟩
  · intro hs
    have noP (b : B) (hb : p • b = 0) : b = 0 := by
      obtain ⟨h,rfl⟩ := (ex₂ b).mp hb
      obtain ⟨h₀,rfl⟩ := hs h
      obtain ⟨M,rfl⟩ := hc h₀
      exact (ex₁ _).mpr ⟨r M,(square M).symm⟩
    intro b
    obtain ⟨n,hn,ann⟩ := tors b
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases he : p ∣ n
      · obtain ⟨m,rfl⟩ := he
        have pos : 0 < m := Nat.pos_of_mul_pos_left hn
        have lt : m < p*m := by
          have := Nat.mul_le_mul_right m hp
          omega
        rw [mul_nsmul'] at ann
        exact ih m lt pos (noP _ ann)
      · exact tame b n hn he ann
