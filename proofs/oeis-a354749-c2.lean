import OMAStatements.S_oeis_a354749_c2
import Mathlib.Init

open OMA.S_oeis_a354749_c2

private theorem memberBound (a : Nat) (P : List Nat) (h : a ∈ P) : a ≤ P.sum := by
  induction P with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with he | ht
    · omega
    · have := ih ht
      omega

theorem OMA.solution : type_of% @OMA.S_oeis_a354749_c2.main := by
  refine ⟨?_, by decide +kernel, ?_⟩
  · intro x P hx
    have h₁ : P.sum + 1 ≤ x * (P.sum+1) := Nat.le_mul_of_pos_left _ hx
    have hb : P.sum < bound x P := by unfold bound; omega
    refine ⟨by unfold bound; omega, ?_, ?_⟩
    · unfold Nat.Coprime bound
      rw [Nat.gcd_add_mul_left_left]
      simp
    · intro hm
      have h₂ := memberBound _ _ hm
      have h₃ := Nat.le_mul_of_pos_right (bound x P) hx
      omega
  · intro hinj
    have h := hinj 2 6 (by decide) (by decide) (by decide +kernel)
    omega
