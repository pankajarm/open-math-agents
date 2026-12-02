import OMAStatements.S_mo_511601
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_511601.main := by
  refine ⟨ℕ, fun u v => (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (3 ≤ u ∧ v = u + 1),
    fun v => if v ≤ 1 then 0 else v - 1, ⟨0⟩, ?_, ?_, ?_, ?_⟩
  · intro v
    rcases Nat.lt_or_ge v 3 with h | h
    · interval_cases v
      · exact ⟨3, by simp⟩
      · exact ⟨2, by simp⟩
      · exact ⟨3, by simp⟩
    · exact ⟨v + 1, by simp [h]⟩
  · refine Subrelation.wf ?_ (wellFounded_lt (α := ℕ))
    intro u v h
    show u < v
    omega
  · intro v
    rcases Nat.lt_or_ge v 4 with h | h
    · interval_cases v
      · have : {n | ∃ u : ℕ, ((u = 0 ∧ (0:ℕ) = 3) ∨ (u = 1 ∧ (0:ℕ) = 2) ∨ (u = 2 ∧ (0:ℕ) = 3) ∨
            (3 ≤ u ∧ (0:ℕ) = u + 1)) ∧ n = (if u ≤ 1 then 0 else u - 1) + 1} = ∅ := by
          ext n; simp
        simp only [this]
        simp [isLUB_empty_iff, IsBot]
      · have : {n | ∃ u : ℕ, ((u = 0 ∧ (1:ℕ) = 3) ∨ (u = 1 ∧ (1:ℕ) = 2) ∨ (u = 2 ∧ (1:ℕ) = 3) ∨
            (3 ≤ u ∧ (1:ℕ) = u + 1)) ∧ n = (if u ≤ 1 then 0 else u - 1) + 1} = ∅ := by
          ext n; simp
        simp only [this]
        simp [isLUB_empty_iff, IsBot]
      · have : {n | ∃ u : ℕ, ((u = 0 ∧ (2:ℕ) = 3) ∨ (u = 1 ∧ (2:ℕ) = 2) ∨ (u = 2 ∧ (2:ℕ) = 3) ∨
            (3 ≤ u ∧ (2:ℕ) = u + 1)) ∧ n = (if u ≤ 1 then 0 else u - 1) + 1} = {1} := by
          ext n; simp
        simp only [this]
        simpa using isLUB_singleton
      · have : {n | ∃ u : ℕ, ((u = 0 ∧ (3:ℕ) = 3) ∨ (u = 1 ∧ (3:ℕ) = 2) ∨ (u = 2 ∧ (3:ℕ) = 3) ∨
            (3 ≤ u ∧ (3:ℕ) = u + 1)) ∧ n = (if u ≤ 1 then 0 else u - 1) + 1} = {1, 2} := by
          ext n; simp
        simp only [this]
        constructor
        · intro x hx; simp at hx; rcases hx with rfl | rfl <;> simp
        · intro b hb; exact hb (by simp)
    · have : {n | ∃ u : ℕ, ((u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨
            (3 ≤ u ∧ v = u + 1)) ∧ n = (if u ≤ 1 then 0 else u - 1) + 1} = {v - 1} := by
        ext n; simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨u, hu, rfl⟩
          have h3 : 3 ≤ u ∧ v = u + 1 := by omega
          rw [if_neg (by omega)]; omega
        · rintro rfl
          exact ⟨v - 1, by omega, by rw [if_neg (by omega)]; omega⟩
      have hv : ¬ v ≤ 1 := by omega
      simp only [this, hv, if_false]
      exact isLUB_singleton
  · rintro ⟨-, h⟩
    obtain ⟨w, hw, hred, -⟩ := h 0 (by simp)
    have : w = 3 := by omega
    subst this
    exact hred (by decide)
