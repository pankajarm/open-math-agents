import OMAStatements.S_mo_99616_c2

open OMA.S_mo_99616_c2 CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_99616_c2.main := by
  intro X Y _ _ f W test
  have small {S T : Type} [TopologicalSpace S] [TopologicalSpace T] [Subsingleton T] (g : S → T) : Continuous g := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have eq : g = (fun _ : S => g x) := funext fun _ => Subsingleton.elim _ _
    rw [eq]
    exact continuousAt_const
  let pt (p : Prop) := { _u : Unit // p }
  let diagram (U : Set Y) (h : IsUpperSet U) : Y ⥤ TopCat.{0} := {
    obj := fun y => TopCat.of (pt (y ∈ U))
    map := fun {a b} g => TopCat.ofHom
      ⟨fun x => ⟨(),h (leOfHom g) x.property⟩, small _⟩
    map_id := by intros; apply TopCat.ext; intros; exact Subsingleton.elim _ _
    map_comp := by intros; apply TopCat.ext; intros; exact Subsingleton.elim _ _ }
  have up (y : Y) : IsUpperSet (Set.Ioi y) := fun _ _ h g => lt_of_lt_of_le g h
  have closedUp (y : Y) : IsUpperSet (Set.Ici y) := fun _ _ h g => le_trans g h
  have lift (y : Y) (miss : ¬ ∃ x, f x = y) (x : X) : y ≤ f x → y < f x :=
    fun h => lt_of_le_of_ne h (fun e => miss ⟨x,e.symm⟩)
  constructor
  · constructor
    · intro det y
      by_contra miss
      let F := diagram (Set.Ioi y) (up y)
      let G := diagram (Set.Ici y) (closedUp y)
      let a : F ⟶ G := {
        app := fun i => TopCat.ofHom
          ⟨fun x : pt (y < i) => (⟨(),le_of_lt x.property⟩ : pt (y ≤ i)),
            small _⟩
        naturality := by intros; apply TopCat.ext; intros; exact Subsingleton.elim _ _ }
      have atX (x : X) : W _ _ (a.app (f x)) := by
        apply (test (F.obj (f x)) (G.obj (f x)) (a.app (f x))).2
        rintro ⟨p⟩
        exact ⟨⟨(),lift y miss x p.property⟩⟩
      obtain ⟨p⟩ := (test (F.obj y) (G.obj y) (a.app y)).1 (det F G a atX y) ⟨⟨(),le_rfl⟩⟩
      exact lt_irrefl y p.property
    · intro sur F G a h y
      obtain ⟨x,rfl⟩ := sur y
      exact h x
  · constructor
    · intro sur U V _ _ eq
      ext y
      obtain ⟨x,rfl⟩ := sur y
      exact Set.ext_iff.mp eq x
    · intro sep y
      by_contra miss
      have eq : f ⁻¹' Set.Ioi y = f ⁻¹' Set.Ici y := by
        ext x
        exact ⟨le_of_lt, lift y miss x⟩
      have e := sep _ _ (up y) (closedUp y) eq
      exact lt_irrefl y (show y ∈ Set.Ioi y by rw [e]; exact le_rfl)
