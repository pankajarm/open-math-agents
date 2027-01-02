import OMAStatements.S_mo_346450_c2
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum

open OMA.S_mo_346450_c2

theorem OMA.solution : type_of% @OMA.S_mo_346450_c2.main := by
  intro n hn
  let block : Fin n → Fin 4 := fun v => ⟨v.val / 5,by omega⟩
  let r := fun u v => block u ≠ block v
  let g := fun u v => u ≠ v ∧ ¬ r u v
  have noRed : ¬clique r := by
    rintro ⟨f,_,h⟩
    have hinj : Function.Injective (block ∘ f) := by
      intro i j hij
      by_contra hne
      exact h i j hne hij
    have hcard := Fintype.card_le_of_injective _ hinj
    simp at hcard
  have noGreen : ¬bip g := by
    rintro ⟨f,hf,h⟩
    have equal (i j) : block (f (.inl i)) = block (f (.inr j)) :=
      Classical.byContradiction (h i j).2
    have same (z : Fin 3 ⊕ Fin 3) : block (f z) = block (f (.inl 0)) := by
      cases z with
      | inl i => exact (equal i 0).trans (equal 0 0).symm
      | inr j => exact (equal 0 j).symm
    let place : (Fin 3 ⊕ Fin 3) → Fin 5 := fun z => ⟨(f z).val % 5,by omega⟩
    have hi : Function.Injective place := by
      intro i j hij
      have he := congrArg Fin.val ((same i).trans (same j).symm)
      have hr := congrArg Fin.val hij
      simp only [block,place] at he hr
      apply hf
      apply Fin.ext
      omega
    have hcard := Fintype.card_le_of_injective _ hi
    simp at hcard
  refine ⟨r,fun i => fun h => h rfl,fun i j => ne_comm,?_⟩
  exact ⟨fun h => h.elim noRed noGreen,
    fun h => h.elim (fun z => noRed z.1) (fun z => noGreen z.2)⟩
