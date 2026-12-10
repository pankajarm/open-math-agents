import OMAStatements.S_mo_472465
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_472465.main := by
  intro I S _ _ _ _ A B m k hA hB
  classical
  constructor
  · rintro ⟨x, hx⟩
    choose i j h using hx
    refine ⟨fun v => (i v.1 v.2, j v.1 v.2), fun c => (h c).1.1, fun c => (h c).2.1, ?_⟩
    intro p
    have hmem : ∀ v : (c : Fin m) × Fin (k c), (i v.1 v.2, j v.1 v.2) = p →
        x v ∈ A p.1 ∩ B p.2 := by
      rintro ⟨c, d⟩ rfl
      exact Finset.mem_inter.2 ⟨(h c).1.2 d, (h c).2.2 d⟩
    refine le_trans (Fintype.card_le_of_injective
      (fun v => (⟨x v.1, hmem v.1 v.2⟩ : {s // s ∈ A p.1 ∩ B p.2})) ?_) ?_
    · intro v w hvw
      exact Subtype.ext (x.injective (congrArg Subtype.val hvw))
    · exact (Fintype.card_coe _).le
  · rintro ⟨cell, h1, h2, hcap⟩
    have he : ∀ p : I × I, Nonempty ({v // cell v = p} ↪ {s // s ∈ A p.1 ∩ B p.2}) := by
      intro p
      apply Function.Embedding.nonempty_of_card_le
      rw [Fintype.card_coe]
      convert hcap p
    let e' := fun p => Classical.choice (he p)
    let x : (c : Fin m) × Fin (k c) → S := fun v => (e' (cell v) ⟨v, rfl⟩ : S)
    have hxmem : ∀ v, x v ∈ A (cell v).1 ∩ B (cell v).2 := fun v => (e' (cell v) ⟨v, rfl⟩).2
    have hxinj : Function.Injective x := by
      intro v w hvw
      have hc : cell v = cell w := by
        have hv := hxmem v
        have hw := hxmem w
        rw [hvw] at hv
        rw [Finset.mem_inter] at hv hw
        ext
        · by_contra hne
          exact Finset.disjoint_left.1 (hA hne) hv.1 hw.1
        · by_contra hne
          exact Finset.disjoint_left.1 (hB hne) hv.2 hw.2
      have gen : ∀ p (h : cell w = p), (e' p ⟨w, h⟩ : S) = x w := by
        rintro p rfl
        rfl
      rw [← gen (cell v) hc.symm] at hvw
      have := (e' (cell v)).injective (Subtype.ext hvw)
      exact congrArg Subtype.val this
    refine ⟨⟨x, hxinj⟩, fun c => ⟨fun d => (cell ⟨c, d⟩).1, fun d => (cell ⟨c, d⟩).2,
      ⟨h1 c, fun d => (Finset.mem_inter.1 (hxmem ⟨c, d⟩)).1⟩,
      ⟨h2 c, fun d => (Finset.mem_inter.1 (hxmem ⟨c, d⟩)).2⟩⟩⟩

