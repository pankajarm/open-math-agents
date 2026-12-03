import OMAStatements.S_mo_85628
import Mathlib

open CategoryTheory in
noncomputable def OMA.W248.adjL : (Functor.const (Discrete PUnit.{1})).obj (0 : Fin 2) ⊣
    (Functor.const (Fin 2)).obj (⟨PUnit.unit⟩ : Discrete PUnit.{1}) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun c d =>
        { toFun := fun _ => Discrete.eqToHom (Subsingleton.elim _ _)
          invFun := fun _ => homOfLE (Fin.zero_le d)
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun _ => Subsingleton.elim _ _ }
      homEquiv_naturality_left_symm := fun _ _ => Subsingleton.elim _ _
      homEquiv_naturality_right := fun _ _ => Subsingleton.elim _ _ }

open CategoryTheory in
noncomputable def OMA.W248.adjR : (Functor.const (Fin 2)).obj (⟨PUnit.unit⟩ : Discrete PUnit.{1}) ⊣
    (Functor.const (Discrete PUnit.{1})).obj (1 : Fin 2) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun c d =>
        { toFun := fun _ => homOfLE (Fin.le_last c)
          invFun := fun _ => Discrete.eqToHom (Subsingleton.elim _ _)
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun _ => Subsingleton.elim _ _ }
      homEquiv_naturality_left_symm := fun _ _ => Subsingleton.elim _ _
      homEquiv_naturality_right := fun _ _ => Subsingleton.elim _ _ }

open CategoryTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_85628.main) := by
  intro h
  have hf : ((Functor.const (Discrete PUnit.{1})).obj (0 : Fin 2)).Faithful :=
    ⟨fun _ => Subsingleton.elim _ _⟩
  have hr : ((Functor.const (Fin 2)).obj (⟨PUnit.unit⟩ : Discrete PUnit.{1})).IsLeftAdjoint :=
    ⟨_, ⟨OMA.W248.adjR⟩⟩
  have := h (Discrete PUnit.{1}) (Fin 2) _ _ OMA.W248.adjL hf hr 1 ⟨fun _ _ _ => Subsingleton.elim _ _⟩
  obtain ⟨c, ⟨e⟩⟩ := this
  have := leOfHom e.inv
  simp at this
