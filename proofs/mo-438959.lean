import OMAStatements.S_mo_438959
import Mathlib
-- Credit: @pankajarm

namespace OMA.X199w4A

open OMA.S_mo_438959

theorem eq_case (n : ℕ) (i : Fin n) : (mappingSet n i i).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨{i}, ?_⟩
  ext S
  simp only [mappingSet, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
    Finset.mem_singleton]
  constructor
  · rintro ⟨hi, -, h⟩
    ext x
    simp only [Finset.mem_singleton]
    constructor
    · intro hx; exact le_antisymm (h x hx).2 (h x hx).1
    · rintro rfl; exact hi
  · rintro rfl
    simp

theorem lt_case (n : ℕ) (i j : Fin n) (hij : j < i) : (mappingSet n i j).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro S hS
  simp only [mappingSet, Finset.mem_filter] at hS
  have := hS.2.2.2 i hS.2.1
  exact absurd (lt_of_lt_of_le hij this.1 |>.trans_le this.2) (lt_irrefl _)

theorem gt_case (n : ℕ) (i j : Fin n) (hij : i < j) :
    (mappingSet n i j).card = 2 ^ (j.val - i.val - 1) := by
  have himg : mappingSet n i j =
      (Finset.Ioo i j).powerset.image (fun T => insert i (insert j T)) := by
    ext S
    simp only [mappingSet, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Finset.mem_image]
    constructor
    · rintro ⟨hi, hj, h⟩
      refine ⟨S.filter (fun x => i < x ∧ x < j), ?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_filter] at hx
        simp [Finset.mem_Ioo, hx.2]
      · ext x
        simp only [Finset.mem_insert, Finset.mem_filter]
        constructor
        · rintro (rfl | rfl | ⟨hx, -⟩) <;> assumption
        · intro hx
          rcases (h x hx).1.lt_or_eq with h1 | h1
          · rcases (h x hx).2.lt_or_eq with h2 | h2
            · exact Or.inr (Or.inr ⟨hx, h1, h2⟩)
            · exact Or.inr (Or.inl h2)
          · exact Or.inl h1.symm
    · rintro ⟨T, hT, rfl⟩
      refine ⟨by simp, by simp, ?_⟩
      intro x hx
      simp only [Finset.mem_insert] at hx
      rcases hx with rfl | rfl | hx
      · exact ⟨le_rfl, hij.le⟩
      · exact ⟨hij.le, le_rfl⟩
      · have := Finset.mem_Ioo.mp (hT hx)
        exact ⟨this.1.le, this.2.le⟩
  rw [himg, Finset.card_image_of_injOn, Finset.card_powerset, Fin.card_Ioo]
  intro T hT U hU hTU
  simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, Finset.coe_subset] at hT hU
  have key : ∀ V : Finset (Fin n), V ⊆ Finset.Ioo i j →
      (insert i (insert j V)).filter (fun x => i < x ∧ x < j) = V := by
    intro V hV
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | rfl | hx, h1, h2⟩
      · exact absurd h1 (lt_irrefl _)
      · exact absurd h2 (lt_irrefl _)
      · exact hx
    · intro hx
      exact ⟨Or.inr (Or.inr hx), Finset.mem_Ioo.mp (hV hx)⟩
  have := congrArg (fun W => W.filter (fun x => i < x ∧ x < j)) hTU
  simp only at this
  rwa [key T hT, key U hU] at this

end OMA.X199w4A

theorem OMA.solution : type_of% @OMA.S_mo_438959.main := by
  intro n i j
  exact ⟨fun h => h ▸ OMA.X199w4A.eq_case n i, OMA.X199w4A.gt_case n i j,
    OMA.X199w4A.lt_case n i j⟩
