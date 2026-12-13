import OMAStatements.S_mo_119215
import Mathlib
-- Credit: @pankajarm

open Polynomial in
theorem pow_eq_of_inf_x2 (k : Type) [Field k] [Infinite k] (a b : ℕ)
    (h : ∀ t : k, t ≠ 0 → t ^ a = t ^ b) : a = b := by
  have hp : ((X : k[X]) ^ a - X ^ b) = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.Infinite.mono (s := ({0}ᶜ : Set k))
    · intro t ht
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ht
      simp [h t ht]
    · exact Set.infinite_univ.sdiff (Set.finite_singleton 0) |>.mono (by intro x hx; simpa using hx)
  have := congrArg natDegree (sub_eq_zero.1 hp)
  simpa using this

theorem OMA.solution : type_of% @OMA.S_mo_119215.main := by
  intro k _ _ n a
  constructor
  · intro H i j
    by_contra hne
    have hij : i ≠ j := by rintro rfl; exact hne rfl
    have key : ∀ t : k, t ≠ 0 → t ^ a i = t ^ a j := by
      intro t ht
      have := H t ht (fun c => if c = i ∨ c = j then 1 else 0)
        (fun c => if c = i then 1 else if c = j then -1 else 0)
      rw [Finset.sum_eq_add i j hij, Finset.sum_eq_add i j hij] at this
      · simp [hij.symm] at this
        linear_combination this
      all_goals first
        | (intro c _ hc; simp [hc.1, hc.2])
        | (intro hc; exact absurd (Finset.mem_univ _) hc)
    exact hne (pow_eq_of_inf_x2 k _ _ key)
  · intro H t _ v ξ hs
    cases n with
    | zero => simp
    | succ n =>
      have e : ∀ i : Fin (n+1), t ^ a i * v i * ξ i = t ^ a 0 * (v i * ξ i) := by
        intro i; rw [H i 0]; ring
      simp only [e, ← Finset.mul_sum, hs, mul_zero]
