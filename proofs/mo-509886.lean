import OMAStatements.S_mo_509886
import Mathlib

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor in
theorem OMA.W250.aux.{u, v, u', v'} : ∀ (C : Type u) [Category.{v} C] [Finite C],
    (∀ X Y : C, Finite (X ⟶ Y)) →
    ∀ (rank : C → ℕ),
      (∀ ⦃X Y : C⦄, (X ⟶ Y) → X ≠ Y → rank X < rank Y) →
      (∀ X : C, ∀ f : X ⟶ X, f = 𝟙 X) →
      ∀ (J : Type u') [Category.{v'} J] [IsSifted J] (F : J ⥤ C), HasColimit F := by
  intro C _ _ _ rank hr he J _ _ F
  have hmor : ∀ (X Y : C) (h : X = Y) (f : X ⟶ Y), f = eqToHom h := by
    rintro X _ rfl f; simpa using he X f
  obtain ⟨j0, hj0⟩ : ∃ j0, ∀ j, rank (F.obj j) ≤ rank (F.obj j0) := by
    have hfin : (Set.range fun j => rank (F.obj j)).Finite :=
      (Set.finite_range rank).subset (by rintro _ ⟨j, rfl⟩; exact ⟨_, rfl⟩)
    have hne : (Set.range fun j => rank (F.obj j)).Nonempty := by
      obtain ⟨j⟩ := (IsSifted.nonempty : Nonempty J)
      exact ⟨_, j, rfl⟩
    obtain ⟨j0, hj0⟩ := Nat.sSup_mem hne hfin.bddAbove
    exact ⟨j0, fun j => (le_csSup hfin.bddAbove ⟨j, rfl⟩).trans_eq hj0.symm⟩
  have key : ∀ k, (F.obj j0 ⟶ F.obj k) → F.obj k = F.obj j0 := by
    intro k f; by_contra h; have := hr f (Ne.symm h); have := hj0 k; omega
  have hconn : ∀ j, IsConnected (StructuredArrow ((j0, j) : J × J) (Functor.diag J)) :=
    fun j => Final.out _
  let g : ∀ j, StructuredArrow ((j0, j) : J × J) (Functor.diag J) → (F.obj j ⟶ F.obj j0) :=
    fun j a => F.map a.hom.2 ≫ eqToHom (key a.right (F.map a.hom.1))
  have hg : ∀ j (a b : StructuredArrow ((j0, j) : J × J) (Functor.diag J)), g j a = g j b := by
    intro j
    apply constant_of_preserves_morphisms
    intro a b t
    simp only [g]
    have h2 : b.hom.2 = a.hom.2 ≫ t.right := by
      have := StructuredArrow.w t
      rw [← this]; rfl
    rw [h2, F.map_comp, Category.assoc,
      hmor _ _ (by rw [key a.right (F.map a.hom.1), key b.right (F.map b.hom.1)]) (F.map t.right)]
    simp
  let ι : ∀ j, F.obj j ⟶ F.obj j0 := fun j => g j (Classical.arbitrary _)
  have hι : ∀ j k (u : j0 ⟶ k) (v : j ⟶ k), ι j = F.map v ≫ eqToHom (key k (F.map u)) := by
    intro j k u v
    exact hg j _ (StructuredArrow.mk (Y := k) (T := Functor.diag J)
      (show ((j0, j) : J × J) ⟶ (Functor.diag J).obj k from (u, v)))
  have hι0 : ι j0 = 𝟙 _ := by rw [hι j0 j0 (𝟙 _) (𝟙 _)]; simp
  let c : Cocone F :=
    { pt := F.obj j0
      ι := { app := ι
             naturality := by
               intro j j' u
               obtain a := (Classical.arbitrary (StructuredArrow ((j0, j') : J × J) (Functor.diag J)))
               obtain ⟨u', v'⟩ : (j0 ⟶ a.right) × (j' ⟶ a.right) := ⟨a.hom.1, a.hom.2⟩
               simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id]
               rw [hι j' a.right u' v', hι j a.right u' (u ≫ v')]
               simp } }
  refine HasColimit.mk ⟨c, ?_⟩
  exact
    { desc := fun s => s.ι.app j0
      fac := by
        intro s j
        obtain a := (Classical.arbitrary (StructuredArrow ((j0, j) : J × J) (Functor.diag J)))
        obtain ⟨u, v⟩ : (j0 ⟶ a.right) × (j ⟶ a.right) := ⟨a.hom.1, a.hom.2⟩
        show ι j ≫ s.ι.app j0 = s.ι.app j
        rw [hι j a.right u v, ← s.w u, ← s.w v, hmor _ _ (key a.right (F.map u)).symm (F.map u)]
        simp
      uniq := by
        intro s m hm
        rw [← hm j0]
        show m = ι j0 ≫ m
        rw [hι0, Category.id_comp] }

theorem OMA.solution : type_of% @OMA.S_mo_509886.main := OMA.W250.aux
