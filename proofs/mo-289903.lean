import OMAStatements.S_mo_289903

open OMA.S_mo_289903 CategoryTheory Limits HomotopicalAlgebra Opposite

private def idOperad : ThinOperad where
  operations n := n = 1
  unit := rfl
  substitute n k hn hk := by
    subst hn
    simp [hk 0]

private lemma idOperad_isIdentity : IsIdentityOperad idOperad :=
  fun _ => Iff.rfl

private def propModel : ModelCategory Prop :=
  letI : CategoryWithCofibrations Prop := cof
  letI : CategoryWithFibrations Prop := fib
  letI : CategoryWithWeakEquivalences Prop := weq
  { categoryWithCofibrations := cof
    categoryWithFibrations := fib
    categoryWithWeakEquivalences := weq
    cm1a := inferInstance
    cm1b := inferInstance
    cm2 := by
      change (⊤ : MorphismProperty Prop).HasTwoOutOfThreeProperty
      infer_instance
    cm3a := ⟨fun _ _ => trivial⟩
    cm3b := ⟨fun _ _ => trivial⟩
    cm3c := by
      change (MorphismProperty.isomorphisms Prop).IsStableUnderRetracts
      infer_instance
    cm4a := fun i p hi hp => by
      have : IsIso i := hi.mem
      infer_instance
    cm4b := fun i p hi hp => by
      have : IsIso i := hi.mem
      infer_instance
    cm5a := ⟨fun f =>
      ⟨{ Z := _
         i := 𝟙 _
         p := f
         fac := Category.id_comp f
         hi := ⟨by change IsIso (𝟙 _); infer_instance, trivial⟩
         hp := trivial }⟩⟩
    cm5b := ⟨fun f =>
      ⟨{ Z := _
         i := 𝟙 _
         p := f
         fac := Category.id_comp f
         hi := by change IsIso (𝟙 _); infer_instance
         hp := ⟨trivial, trivial⟩ }⟩⟩ }

private def algModel : ModelCategory (Algebra idOperad) :=
  letI : CategoryWithCofibrations (Algebra idOperad) := algebraCof idOperad_isIdentity
  letI : CategoryWithFibrations (Algebra idOperad) := algebraFib idOperad_isIdentity
  letI : CategoryWithWeakEquivalences (Algebra idOperad) := algebraWeq idOperad_isIdentity
  let e := algebraEquivalence idOperad_isIdentity
  haveI : HasFiniteLimits (Algebra idOperad) :=
    ⟨fun J _ _ => Adjunction.hasLimitsOfShape_of_equivalence e.functor⟩
  haveI : HasFiniteColimits (Algebra idOperad) :=
    ⟨fun J _ _ => Adjunction.hasColimitsOfShape_of_equivalence e.functor⟩
  { categoryWithCofibrations := algebraCof idOperad_isIdentity
    categoryWithFibrations := algebraFib idOperad_isIdentity
    categoryWithWeakEquivalences := algebraWeq idOperad_isIdentity
    cm1a := inferInstance
    cm1b := inferInstance
    cm2 := by
      change (⊤ : MorphismProperty (Algebra idOperad)).HasTwoOutOfThreeProperty
      infer_instance
    cm3a := ⟨fun _ _ => trivial⟩
    cm3b := ⟨fun _ _ => trivial⟩
    cm3c := ⟨fun r hg => by
      change IsIso (e.functor.map _)
      exact (MorphismProperty.isomorphisms Prop).of_retract (r.map e.functor) hg⟩
    cm4a := fun i p hi hp => by
      have : IsIso (e.functor.map i) := hi.mem
      have : IsIso i := isIso_of_reflects_iso i e.functor
      infer_instance
    cm4b := fun i p hi hp => by
      have : IsIso (e.functor.map i) := hi.mem
      have : IsIso i := isIso_of_reflects_iso i e.functor
      infer_instance
    cm5a := ⟨fun f =>
      ⟨{ Z := _
         i := 𝟙 _
         p := f
         fac := Category.id_comp f
         hi := ⟨by change IsIso (e.functor.map (𝟙 _)); rw [CategoryTheory.Functor.map_id]; infer_instance, trivial⟩
         hp := trivial }⟩⟩
    cm5b := ⟨fun f =>
      ⟨{ Z := _
         i := 𝟙 _
         p := f
         fac := Category.id_comp f
         hi := by change IsIso (e.functor.map (𝟙 _)); rw [CategoryTheory.Functor.map_id]; infer_instance
         hp := ⟨trivial, trivial⟩ }⟩⟩ }

private lemma not_reedyCofibrant_bar_true :
    ¬ ReedyCofibrant idOperad_isIdentity (bar idOperad_isIdentity True) := by
  intro hrc
  letI := algebraColimits idOperad_isIdentity
  have h0 := hrc 0
  have : IsIso ((algebraEquivalence idOperad_isIdentity).functor.map
      (latchingMap (bar idOperad_isIdentity True) 0)) := h0
  have hfalse : ((algebraEquivalence idOperad_isIdentity).functor.obj
      (colimit (latchingForget 0 ⋙ bar idOperad_isIdentity True))) → False := by
    let botAlg : Algebra idOperad := (algebraEquivalence idOperad_isIdentity).inverse.obj False
    have hdesc : colimit (latchingForget 0 ⋙ bar idOperad_isIdentity True) ⟶ botAlg :=
      colimit.desc _
        { pt := botAlg
          ι :=
            { app := fun j => absurd j.prop.2 (Nat.not_lt_zero _)
              naturality := fun j => absurd j.prop.2 (Nat.not_lt_zero _) } }
    exact ((algebraEquivalence idOperad_isIdentity).functor.map hdesc).down.down
  have hinv : True → ((algebraEquivalence idOperad_isIdentity).functor.obj
      (colimit (latchingForget 0 ⋙ bar idOperad_isIdentity True))) :=
    (inv ((algebraEquivalence idOperad_isIdentity).functor.map
      (latchingMap (bar idOperad_isIdentity True) 0))).down.down
  exact hfalse (hinv trivial)

theorem OMA.solution : type_of% @OMA.S_mo_289903.main :=
  ⟨propModel, idOperad, idOperad_isIdentity, algModel,
    rfl, rfl, rfl, rfl, rfl, rfl, not_reedyCofibrant_bar_true⟩
