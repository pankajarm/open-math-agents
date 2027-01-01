import OMAStatements.S_oeis_a378625_c2
import Mathlib.Init

open OMA.S_oeis_a378625_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a378625_c2.main := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  intro d n k
  induction k with
  | zero =>
    simp only [scan]
    intro j hj h
    omega
  | succ k ih =>
    rw [scan]
    cases e : scan d n k with
    | some i =>
      rw [e] at ih
      obtain ⟨hi,hle,hval,hmin⟩ := ih
      exact ⟨hi, by omega, hval, hmin⟩
    | none =>
      rw [e] at ih
      by_cases h : value d (k+1) % n = 0
      · simp only [if_pos h]
        exact ⟨by omega, Nat.le_refl _, h, fun j hj hlt => ih j hj (by omega)⟩
      · simp only [if_neg h]
        intro j hj hle
        by_cases he : j = k+1
        · rw [he]
          exact h
        · exact ih j hj (by omega)
