import OMAStatements.S_mo_187807
import Mathlib

-- Credit: @pankajarm

open OMA.S_mo_187807 in
theorem OMA.x202w5_half (k : ℤ) : (1 / 4 : ℝ) ≤ ((k : ℝ) + 1 / 2) ^ 2 := by
  rcases le_or_gt 0 k with h | h
  · have : (0 : ℝ) ≤ k := by exact_mod_cast h
    nlinarith
  · have : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    nlinarith

open OMA.S_mo_187807 in
theorem OMA.x202w5_p1 (α : Fin 3 → Bool) (k : Fin 3 → ℤ) (h : ∃ i : Fin 3, α i = false) :
    (1 / 4 : ℝ) ≤ diracEigSq α k := by
  obtain ⟨i, hi⟩ := h
  unfold diracEigSq
  have hs : (1 / 4 : ℝ) ≤ shiftedMom α k i ^ 2 := by
    unfold shiftedMom; rw [hi]; simpa using OMA.x202w5_half (k i)
  calc (1 / 4 : ℝ) ≤ shiftedMom α k i ^ 2 := hs
    _ ≤ ∑ j : Fin 3, shiftedMom α k j ^ 2 :=
      Finset.single_le_sum (f := fun j => shiftedMom α k j ^ 2) (fun j _ => sq_nonneg _)
        (Finset.mem_univ i)

open OMA.S_mo_187807 in
theorem OMA.x202w5_p2 (k : Fin 3 → ℤ) : diracEigSq (fun _ => true) k = 0 ↔ k = 0 := by
  unfold diracEigSq shiftedMom
  simp only [if_true, add_zero]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)]
  constructor
  · intro h; funext j; have := h j (Finset.mem_univ j); simpa using this
  · intro h j _; simp [h]

theorem OMA.solution : type_of% @OMA.S_mo_187807.main := by
  refine ⟨OMA.x202w5_p1, OMA.x202w5_p2, fun α => ⟨fun ⟨k, hk⟩ => ?_, fun h => ⟨0, ?_⟩⟩⟩
  · by_contra hc
    push Not at hc
    obtain ⟨i, hi⟩ := hc
    have := OMA.x202w5_p1 α k ⟨i, by simpa using hi⟩
    linarith
  · have : α = fun _ => true := funext h
    subst this
    exact (OMA.x202w5_p2 0).mpr rfl
