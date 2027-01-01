import OMAStatements.S_oeis_a055189_c2
import Mathlib.Init

open OMA.S_oeis_a055189_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a055189_c2.main := by
  intro s hs
  have pair : ∀ (xs : List Nat) x, x ∈ xs →
      x ∈ next xs ∧ xs.count x ∈ next xs := by
    intro xs x hx
    have h := List.mem_eraseDups.mpr hx
    exact ⟨List.mem_flatMap.mpr ⟨x,h,by simp⟩,
      List.mem_flatMap.mpr ⟨x,h,by simp⟩⟩
  have growth : ∀ n x, x ∈ written s n → ∀ k,
      (written s n).count x + k ≤ (written s (n+k)).count x ∧
      x ∈ next (written s (n+k)) ∧
      (written s (n+k)).count x ∈ next (written s (n+k)) := by
    intro n x hx k
    induction k with
    | zero => exact ⟨Nat.le_refl _, pair _ _ hx⟩
    | succ k ih =>
      have pos := List.count_pos_iff.mpr ih.2.1
      have mem : x ∈ written s (n+k+1) := by
        rw [written]
        exact List.mem_append.mpr (.inr ih.2.1)
      refine ⟨?_, pair _ _ mem⟩
      change _ ≤ (written s (n+k+1)).count x
      rw [written, List.count_append]
      omega
  refine ⟨growth, ?_⟩
  intro b
  have h := growth 0 s (by simp [written]) b
  rw [Nat.zero_add] at h
  have base : 0 < (written s 0).count s := by simp [written]
  refine ⟨(written s b).count s, by omega, ?_⟩
  rw [written]
  exact List.mem_append.mpr (.inr h.2.2)
