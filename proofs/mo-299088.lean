import OMAStatements.S_mo_299088
import Mathlib

open scoped commutatorElement in
theorem OMA.solution : type_of% @OMA.S_mo_299088.main := by
  intro G _
  classical
  constructor
  · intro h a b c d
    have hH := h (Subgroup.closure (({a, b, c, d} : Finset G) : Set G))
      ⟨{a, b, c, d}, Finset.card_le_four, rfl⟩
    have ha : a ∈ Subgroup.closure (({a, b, c, d} : Finset G) : Set G) :=
      Subgroup.subset_closure (by simp)
    have hb : b ∈ Subgroup.closure (({a, b, c, d} : Finset G) : Set G) :=
      Subgroup.subset_closure (by simp)
    have hc : c ∈ Subgroup.closure (({a, b, c, d} : Finset G) : Set G) :=
      Subgroup.subset_closure (by simp)
    have hd : d ∈ Subgroup.closure (({a, b, c, d} : Finset G) : Set G) :=
      Subgroup.subset_closure (by simp)
    have := hH ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩
    have := congrArg Subtype.val this
    simpa [commutatorElement_def] using this
  · intro h H _ a b c d
    apply Subtype.ext
    have := h a b c d
    simpa [commutatorElement_def] using this
