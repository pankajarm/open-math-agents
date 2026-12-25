import OMAStatements.S_mo_283823

namespace OMA.S_mo_283823.Sol4

open OMA.S_mo_283823

universe u v

theorem fin_adj {U : Type u} (G : Set (Set U)) (T : Set U) (hG : GroundLike G T)
    (W W₁ W₂ : Set U) (hW : W ∈ G) (h1 : W ⊆ W₁) (h2 : W ⊆ W₂) (hW1 : W₁ ∈ G) (hW2 : W₂ ∈ G)
    (S : Set U) (hS : S.Finite) (hST : S ⊆ T) (hS1 : S ⊆ W₁) (hS2 : S ⊆ W₂) :
    ∃ N ∈ G, N ⊆ W₁ ∧ N ⊆ W₂ ∧ S ⊆ N := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨W, hW, h1, h2, Set.empty_subset _⟩
  | @insert y S _ _ ih =>
    obtain ⟨N, hN, hN1, hN2, hSN⟩ := ih ((Set.subset_insert _ _).trans hST)
      ((Set.subset_insert _ _).trans hS1) ((Set.subset_insert _ _).trans hS2)
    obtain ⟨N', hN', hNN', hyN', hmin⟩ := hG.adjoin N hN y (hST (Set.mem_insert _ _))
    refine ⟨N', hN', hmin _ hW1 hN1 (hS1 (Set.mem_insert _ _)),
      hmin _ hW2 hN2 (hS2 (Set.mem_insert _ _)), ?_⟩
    exact Set.insert_subset hyN' (hSN.trans hNN')

theorem part1 (U : Type u) (G : Set (Set U)) (T : Set U) (hG : GroundLike G T)
    (X : Type v) (A : Set (Set X)) (Y : Set U) (f : X ≃ Y) (hR : Represents G Y f A) :
    ∀ a ∈ A, ∀ b ∈ A, ∀ S : Set X, S.Finite → S ⊆ a ∩ b → (∀ x ∈ S, (f x : U) ∈ T) →
        ∃ c ∈ A, S ⊆ c ∧ c ⊆ a ∩ b := by
  intro a ha b hb S hS hSab hST
  obtain ⟨W₁, hW1, e1⟩ := (hR a).1 ha
  obtain ⟨W₂, hW2, e2⟩ := (hR b).1 hb
  obtain ⟨W, hW, h1, h2⟩ := hG.directed W₁ hW1 W₂ hW2
  have hmem1 : ∀ x, (f x : U) ∈ W₁ ↔ x ∈ a := by
    intro x
    constructor
    · intro hx
      have : (f x : U) ∈ Y ∩ W₁ := ⟨(f x).2, hx⟩
      rw [e1] at this
      obtain ⟨z, hz, hzx⟩ := this
      have : f z = f x := Subtype.ext hzx
      rw [f.injective this] at hz
      exact hz
    · intro hx
      have : (f x : U) ∈ Y ∩ W₁ := by rw [e1]; exact ⟨x, hx, rfl⟩
      exact this.2
  have hmem2 : ∀ x, (f x : U) ∈ W₂ ↔ x ∈ b := by
    intro x
    constructor
    · intro hx
      have : (f x : U) ∈ Y ∩ W₂ := ⟨(f x).2, hx⟩
      rw [e2] at this
      obtain ⟨z, hz, hzx⟩ := this
      have : f z = f x := Subtype.ext hzx
      rw [f.injective this] at hz
      exact hz
    · intro hx
      have : (f x : U) ∈ Y ∩ W₂ := by rw [e2]; exact ⟨x, hx, rfl⟩
      exact this.2
  obtain ⟨N, hN, hN1, hN2, hSN⟩ := fin_adj G T hG W W₁ W₂ hW h1 h2 hW1 hW2
    ((fun x => (f x : U)) '' S) (hS.image _)
    (by rintro _ ⟨x, hx, rfl⟩; exact hST x hx)
    (by rintro _ ⟨x, hx, rfl⟩; exact (hmem1 x).2 (hSab hx).1)
    (by rintro _ ⟨x, hx, rfl⟩; exact (hmem2 x).2 (hSab hx).2)
  refine ⟨{x | (f x : U) ∈ N}, ?_, ?_, ?_⟩
  · apply (hR _).2
    refine ⟨N, hN, ?_⟩
    ext u
    constructor
    · rintro ⟨huY, huN⟩
      refine ⟨f.symm ⟨u, huY⟩, ?_, ?_⟩
      · show ((f (f.symm ⟨u, huY⟩)) : U) ∈ N
        rw [f.apply_symm_apply]; exact huN
      · show ((f (f.symm ⟨u, huY⟩)) : U) = u
        rw [f.apply_symm_apply]
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(f x).2, hx⟩
  · intro x hx
    exact hSN ⟨x, hx, rfl⟩
  · intro x hx
    exact ⟨(hmem1 x).1 (hN1 hx), (hmem2 x).1 (hN2 hx)⟩

end OMA.S_mo_283823.Sol4

open OMA.S_mo_283823.Sol4 in
theorem OMA.solution : type_of% @OMA.S_mo_283823.main := by
  refine ⟨fun U G T hG X A Y f hR => part1 U G T hG X A Y f hR, ⟨?_, ?_⟩, ?_⟩
  · refine ⟨by simp [OMA.S_mo_283823.Bad], ?_, ⟨∅, by simp [OMA.S_mo_283823.Bad], fun _ _ => Set.empty_subset _⟩⟩
    intro a ha b hb
    refine ⟨a ∪ b, ?_, Set.subset_union_left, Set.subset_union_right, fun d _ h1 h2 => Set.union_subset h1 h2⟩
    simp only [OMA.S_mo_283823.Bad, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb ⊢
    rcases ha with rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl <;>
      first
      | (simp; done)
      | (right; right; right; ext x; fin_cases x <;> simp)
  · intro U G T hG Y f hR h0
    obtain ⟨c, hc, hS, hc2⟩ := part1 U G T hG (Fin 3) OMA.S_mo_283823.Bad Y f hR {0, 1}
      (by simp [OMA.S_mo_283823.Bad]) {0, 2} (by simp [OMA.S_mo_283823.Bad]) {0}
      (Set.finite_singleton _) (by simp) (by simpa using h0)
    have : c = {0} := by
      apply Set.Subset.antisymm _ hS
      intro x hx
      have := hc2 hx
      revert this
      fin_cases x <;> simp
    subst this
    simp [OMA.S_mo_283823.Bad, Set.ext_iff] at hc
    exact absurd (hc 1) (by decide)
  · intro X _ A hA
    constructor
    · intro hint
      refine ⟨X, A, Set.univ, ⟨hA, fun W₁ h1 W₂ h2 => ⟨W₁ ∩ W₂, hint _ h1 _ h2,
        Set.inter_subset_left, Set.inter_subset_right⟩, ?_⟩, Set.univ, (Equiv.Set.univ X).symm,
        Set.subset_univ _, ?_⟩
      · intro W hW y _
        have hF : {W' | W' ∈ A ∧ W ⊆ W' ∧ y ∈ W'}.Finite := Set.toFinite _
        obtain ⟨M, ⟨hMA, hWM, hyM⟩, hmin⟩ := hF.exists_minimal ⟨Set.univ, hA, Set.subset_univ _, trivial⟩
        refine ⟨M, hMA, hWM, hyM, fun W' hW' hWW' hyW' => ?_⟩
        have := hmin ⟨hint _ hMA _ hW', Set.subset_inter hWM hWW', hyM, hyW'⟩ Set.inter_subset_left
        exact this.trans Set.inter_subset_right
      · intro a
        simp
    · rintro ⟨U, G, T, hG, Y, f, hY, hR⟩ a ha b hb
      obtain ⟨c, hc, h1, h2⟩ := part1 U G T hG X A Y f hR a ha b hb (a ∩ b) (Set.toFinite _)
        subset_rfl (fun x _ => hY (f x).2)
      rwa [Set.Subset.antisymm h2 h1] at hc
