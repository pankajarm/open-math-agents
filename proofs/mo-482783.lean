import OMAStatements.S_mo_482783
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_482783.main := by
  intro X
  constructor
  · rintro ⟨f, h1, h2⟩
    have key : ∀ z : X, z = f Set.univ := by
      intro z
      by_contra hz
      have e0 := h2 ∅
      have e1 := h2 {{z}, Set.univ}
      have e2 := h2 {{z}, {f Set.univ}}
      simp only [Set.sInter_empty, Set.image_empty, Set.sInter_insert, Set.sInter_singleton,
        Set.inter_univ, Set.image_insert_eq, Set.image_singleton, h1] at e0 e1 e2
      have hdis : ({z} : Set X) ∩ {f Set.univ} = ∅ := by
        ext w; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false, not_and]
        rintro rfl; exact hz
      rw [hdis] at e2
      exact hz (by rw [e1, ← e2, e0])
    exact ⟨⟨f ∅⟩, ⟨fun x y => (key x).trans (key y).symm⟩⟩
  · rintro ⟨⟨x⟩, hs⟩
    exact ⟨fun _ => x, fun y => Subsingleton.elim _ _, fun _ => rfl⟩

