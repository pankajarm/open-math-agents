import OMAStatements.S_mo_172102_c2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

open OMA.S_mo_172102_c2

theorem OMA.solution : type_of% @OMA.S_mo_172102_c2.main := by
  intro p prime F _ _
  refine ⟨?_,?_,?_⟩
  · intro x y
    cases x <;> cases y
    · exact ⟨fun _ => ⟨0,rfl⟩,fun _ => rfl⟩
    · simp [shift, coord]
    · simp [shift, coord]
    · rename_i x y
      simp only [coord, shift, Option.map_some, Option.some.injEq]
      have heq : y - x ∈ (⊥ : Subfield F) ↔ x^p - x = y^p - y := by
        rw [Subfield.mem_bot_iff_pow_eq_self F p, sub_pow_char]
        constructor <;> intro h <;> linear_combination -h
      constructor
      · intro eq
        exact ⟨⟨y-x, heq.mpr eq⟩, by change x + (y-x) = y; abel⟩
      · rintro ⟨b,rfl⟩
        apply heq.mp
        rw [add_sub_cancel_left]
        exact b.property
  · intro b hb x
    cases x with
    | none => exact iff_of_true rfl rfl
    | some x =>
      simp only [shift, Option.map_some, Option.some.injEq, reduceCtorEq, iff_false]
      intro h
      apply hb
      exact Subtype.ext (add_left_cancel (h.trans (add_zero x).symm))
  · intro v v0 vp sub dom z vz hz
    obtain ⟨_|x,eq⟩ := hz
    · cases eq
    change some (x^p - x) = some z at eq
    have val : v (x^p - x) = -1 := by rw [Option.some.inj eq,vz]
    by_cases h : 0 ≤ v x
    · have h' : 0 ≤ v (x^p) := by rw [vp]; exact mul_nonneg (Int.natCast_nonneg _) h
      linarith [sub _ _ h' h]
    · have neg : v x ≤ -1 := by omega
      have ne : x ≠ 0 := by intro e; rw [e,v0] at neg; omega
      have hp : 2 ≤ (p : ℤ) := by have := prime.out.two_le; omega
      have d : v (x^p) < v x := by
        rw [vp]
        nlinarith
      rw [dom _ _ (pow_ne_zero p ne) ne d, vp] at val
      nlinarith
