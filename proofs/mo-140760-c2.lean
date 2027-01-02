import OMAStatements.S_mo_140760_c2
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Field.Basic

open OMA.S_mo_140760_c2

theorem OMA.solution : type_of% @OMA.S_mo_140760_c2.main := by
  intro R inst ord strict
  constructor
  · intro n
    refine ⟨?_,?_,?_,?_⟩
    · intro s t dis
      have atPoint (b : Bool) :
          (if s b || t b then (1:R) else 0) =
          (if s b then 1 else 0) + (if t b then 1 else 0) := by
        cases h : s b with
        | false => simp
        | true => simp [dis b h]
      unfold mass integrate
      simp only [atPoint]
      ring
    · simp [mass,integrate]
    · simp [variation]
    · simp [variation,two_mul]
  · intro p hp L hc
    obtain ⟨N,hN⟩ := hc 1 zero_lt_one
    have low := (hN N (by omega)).1
    have high := (hN (N+2) (by omega)).2
    simp [integrate] at low high
    have step1 := hp N
    have step2 : p (N+1) < p (N+2) := hp (N+1)
    have gap : p N + 2 ≤ p (N+2) := by omega
    have gapR : (p N : R) + 2 ≤ (p (N+2) : R) := by
      simpa using (Nat.cast_le (α := R)).mpr gap
    linarith
