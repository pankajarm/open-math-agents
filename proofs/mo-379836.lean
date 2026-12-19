import OMAStatements.S_mo_379836

open CategoryTheory Bicategory

lemma W46_fin2_hom {x y : Fin 2} (f g : x ⟶ y) : f = g := Subsingleton.elim _ _

lemma W46_thin {X : Cat.{0,0}} {F G : X ⟶ Cat.of (Fin 2)} (α β : F ⟶ G) : α = β := by
  apply Cat.Hom₂.ext
  ext x
  exact W46_fin2_hom _ _

noncomputable def W46_F : Pseudofunctor (LocallyDiscrete (Fin 2)) Cat.{0,0} :=
  LocallyDiscrete.mkPseudofunctor (fun _ => Cat.of (Fin 2)) (fun _ => 𝟙 _)
    (fun _ => Iso.refl _) (fun _ _ => (λ_ _).symm)
    (by intros; exact W46_thin _ _) (by intros; exact W46_thin _ _) (by intros; exact W46_thin _ _)

noncomputable def W46_η : Lax.LaxTrans W46_F.toLax W46_F.toLax where
  app a := ((Functor.const (Fin 2)).obj a.as).toCatHom
  naturality {a b} f := ⟨{ app := fun _ => (homOfLE (leOfHom f.as) : (a.as : Fin 2) ⟶ b.as)
                           naturality := by intros; exact W46_fin2_hom _ _ }⟩
  naturality_naturality := by intros; exact W46_thin _ _
  naturality_id := by intros; exact W46_thin _ _
  naturality_comp := by intros; exact W46_thin _ _

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_379836.main) := by
  intro h
  have h01 : (0 : Fin 2) ≤ 1 := by decide
  let f0 : (⟨0⟩ : LocallyDiscrete (Fin 2)) ⟶ ⟨1⟩ := (homOfLE h01).toLoc
  have hiso : IsIso (W46_η.naturality f0) := h (LocallyDiscrete (Fin 2)) Cat.{0,0} W46_F W46_F W46_η _ _ f0
  have k := (inv (W46_η.naturality f0)).toNatTrans.app (0 : Fin 2)
  have h10 : (1 : Fin 2) ≤ 0 := leOfHom k
  exact absurd h10 (by decide)
