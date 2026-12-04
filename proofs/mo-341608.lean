import OMAStatements.S_mo_341608
import Mathlib

theorem OMA.mo341608_mem_route {V : Type} (a b v : V) (m : Option V) :
    v ∈ OMA.S_mo_341608.routeVertices a b m ↔ v = a ∨ v = b ∨ m = some v := by
  simp [OMA.S_mo_341608.routeVertices, or_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_341608.main := by
  intro V edge A B hAB sink choices hval hhall
  obtain ⟨f, hinj, hf⟩ :=
    (@Finset.all_card_le_biUnion_card_iff_exists_injective _ _ (Classical.decEq _) choices).1 hhall
  let mid : A → Option V := fun a => match f a with
    | .inl m => some m
    | .inr _ => none
  have hmid : ∀ a, mid a = none ∨ ∃ m, mid a = some m ∧ f a = .inl m := by
    intro a
    simp only [mid]
    cases f a with
    | inl m => exact Or.inr ⟨m, rfl, rfl⟩
    | inr _ => exact Or.inl rfl
  refine ⟨mid, ?_, ?_⟩
  · intro a
    have h := hval a (f a) (hf a)
    simp only [mid]
    cases hfa : f a with
    | inl m => rw [hfa] at h; exact h
    | inr a' => rw [hfa] at h; exact h.2
  · intro a b hab
    have hvalid : ∀ x : A, ∀ m, mid x = some m → m ∉ A ∧ m ∉ B := by
      intro x m hm
      have h := hval x (f x) (hf x)
      simp only [mid] at hm
      cases hfx : f x with
      | inl m' =>
        rw [hfx] at h hm
        cases hm
        exact ⟨h.1, h.2.1⟩
      | inr _ => rw [hfx] at hm; cases hm
    have hA : ∀ x : A, (x : V) ∈ A := fun x => x.2
    have hB : ∀ x : A, ((sink x : B) : V) ∈ B := fun x => (sink x).2
    have hne1 : (a : V) ≠ (b : V) := fun h => hab (Subtype.ext h)
    have hne2 : ((sink a : B) : V) ≠ ((sink b : B) : V) :=
      fun h => hab (sink.injective (Subtype.ext h))
    have hAB' : ∀ x y : V, x ∈ A → y ∈ B → x ≠ y := by
      intro x y hx hy hxy
      exact Set.disjoint_left.1 hAB hx (hxy ▸ hy)
    rw [Set.disjoint_left]
    intro v hva hvb
    rw [OMA.mo341608_mem_route] at hva hvb
    rcases hva with rfl | rfl | hma
    · rcases hvb with h | h | h
      · exact hne1 h
      · exact hAB' _ _ (hA a) (h ▸ hB b) rfl
      · exact (hvalid b _ h).1 (hA a)
    · rcases hvb with h | h | h
      · exact hAB' _ _ (hA b) (hB a) h.symm
      · exact hne2 h
      · exact (hvalid b _ h).2 (hB a)
    · rcases hvb with rfl | rfl | hmb
      · exact (hvalid a _ hma).1 (hA b)
      · exact (hvalid a _ hma).2 (hB b)
      · rcases hmid a with h1 | ⟨m1, h1, hf1⟩
        · rw [h1] at hma; cases hma
        rcases hmid b with h2 | ⟨m2, h2, hf2⟩
        · rw [h2] at hmb; cases hmb
        rw [h1] at hma; rw [h2] at hmb
        cases hma; cases hmb
        exact hab (hinj (hf1.trans hf2.symm))
