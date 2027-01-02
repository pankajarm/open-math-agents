import OMAStatements.S_mo_223452_c2
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.NormNum

open OMA.S_mo_223452_c2

private theorem rational (q : ℚ) :
    pulse (q:ℝ) = ((if q.den = 1 then 1 else 0 : ℚ):ℝ) := by
  have test : (∃ z : ℤ, (z:ℝ) = (q:ℝ)) ↔ q.den = 1 := by
    constructor
    · rintro ⟨z, h⟩
      have eq : (z:ℚ) = q := by exact_mod_cast h
      rw [← eq]
      exact Rat.den_intCast z
    · intro h
      refine ⟨q.num, ?_⟩
      exact_mod_cast Rat.coe_int_num_of_den_eq_one h
  by_cases h : q.den = 1
  · simp [pulse, test, h]
  · simp [pulse, test, h]

private theorem sound (t : Term) : value t = (compute t : ℝ) := by
  induction t with
  | lit q => rfl
  | add x y a b => simp [compute, value, a, b]
  | sub x y a b => simp [compute, value, a, b]
  | mul x y a b => simp [compute, value, a, b]
  | div x y a b => simp [compute, value, a, b]
  | op x a => rw [value, a, compute, rational]

theorem OMA.solution : type_of% @OMA.S_mo_223452_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    have iff' : (∃ z : ℤ, (z:ℝ) = x+1) ↔ ∃ z : ℤ, (z:ℝ) = x := by
      constructor
      · rintro ⟨z,h⟩
        exact ⟨z-1, by simp [h]⟩
      · rintro ⟨z,h⟩
        exact ⟨z+1, by simp [h]⟩
    by_cases h : ∃ z : ℤ, (z:ℝ) = x
    · unfold pulse
      rw [if_pos (iff'.2 h), if_pos h]
    · unfold pulse
      rw [if_neg (mt iff'.1 h), if_neg h]
  · refine ⟨((0 : ℚ):ℝ), ((1/2 : ℚ):ℝ), ?_⟩
    rw [rational, rational]
    simp
  · intro t
    refine ⟨sound t, ?_⟩
    rw [sound]
    simp
