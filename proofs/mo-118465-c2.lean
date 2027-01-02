import OMAStatements.S_mo_118465_c2
import Mathlib.Tactic.Abel
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Commute

theorem OMA.solution : type_of% @OMA.S_mo_118465_c2.main := by
  constructor
  · intro V _ s t h3 hs ht hst
    constructor
    · rintro ⟨x, _, hx⟩
      exact ⟨x, hx⟩
    · rintro ⟨x, hx⟩
      by_contra h
      have av (y : V) : s (y + t y) = y + t y := by
        by_contra ne
        exact h ⟨_, by rw [map_add, ht, add_comm], ne⟩
      have tst (y : V) : s (s (t y)) = t (s y) := by
        rw [← hst y, hs]
      have twice (y : V) : s (s y) + s (s y) = s y + y := by
        have h1 := av (s y)
        rw [map_add, hst] at h1
        have h2 : s (s (y + t y)) = y + t y := by rw [av, av]
        rw [map_add, map_add, tst] at h2
        calc
          _ = (s (s y) + t y) + (s (s y) + t (s y)) - t y - t (s y) := by abel
          _ = _ := by rw [h1, h2]; abel
      have h0 := twice x
      have h1 := twice (s x)
      rw [hs] at h1
      have eq : s (s x) = x := by
        apply h3
        calc
          _ = s x + x + s (s x) := by rw [h0]
          _ = s (s x) + s x + x := by abel
          _ = _ := by rw [← h1]
      apply hx
      calc
        s x = s (s (s x)) := congrArg s eq.symm
        _ = x := hs x
  · intro ι I r q w h
    have e : (∑ i ∈ I, 2 * (if q < r i then (1 : ℤ) else 0)) =
        ∑ i ∈ I, (1 - w i + 2 * (if q < r i ∧ w i = 1 then (1 : ℤ) else 0)) := by
      apply Finset.sum_congr rfl
      intro i hi
      obtain ⟨hq, hw⟩ := h i hi
      by_cases hq' : q < r i
      · rcases neg_one_pow_eq_or ℤ (r i - q) with hp | hp <;>
          simp [hq', hw, hp]
      · have hz : r i - q = 0 := by omega
        simp [hq', hw, hz]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_boole, Finset.sum_boole] at e
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at e
    refine ⟨e, ?_⟩
    omega
