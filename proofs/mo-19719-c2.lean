import OMAStatements.S_mo_19719_c2
import Mathlib

open CategoryTheory Limits Opposite MonoidalCategory MonObj

namespace CoPShRec

section general
variable {D : Type} [SmallCategory D]

/-- Representables are tiny. -/
theorem tiny_of_corep (F : D ⥤ Type) (h : F.IsCorepresentable) :
    PreservesColimitsOfSize.{0, 0} (coyoneda.obj (op F)) := by
  let e : coyoneda.obj (op F.coreprX) ≅ F := F.coreprW
  let i : coyoneda.obj (op (coyoneda.obj (op F.coreprX))) ≅ (evaluation D Type).obj F.coreprX :=
    (curriedCoyonedaLemma (C := D)).app F.coreprX
  let j : coyoneda.obj (op F) ≅ coyoneda.obj (op (coyoneda.obj (op F.coreprX))) :=
    coyoneda.mapIso e.op
  exact preservesColimits_of_natIso (j ≪≫ i).symm

/-- A tiny copresheaf is a retract of a representable one. -/
theorem retract_of_tiny (F : D ⥤ Type) [PreservesColimitsOfSize.{0, 0} (coyoneda.obj (op F))] :
    ∃ d : D, Nonempty (Retract F (coyoneda.obj (op d))) := by
  let fam : (Σ d : D, F.obj d) → (D ⥤ Type) := fun p => coyoneda.obj (op p.1)
  let π : (∐ fam) ⟶ F := Sigma.desc fun p => coyonedaEquiv.symm p.2
  have hπ : ∀ p, Sigma.ι fam p ≫ π = coyonedaEquiv.symm p.2 := fun p => by simp [π]
  have hepi : Epi π := by
    rw [NatTrans.epi_iff_epi_app]
    intro d
    rw [epi_iff_surjective]
    intro x
    refine ⟨(Sigma.ι fam ⟨d, x⟩).app d (𝟙 d), ?_⟩
    have h1 := congrArg (fun ν : coyoneda.obj (op d) ⟶ F => ν.app d (𝟙 d)) (hπ ⟨d, x⟩)
    refine Eq.trans h1 ?_
    exact (coyonedaEquiv (F := F)).apply_symm_apply x
  have hproj : Projective F := by
    rw [Projective.projective_iff_preservesEpimorphisms_coyoneda_obj]
    infer_instance
  let s : F ⟶ ∐ fam := Projective.factorThru (𝟙 F) π
  have hs : s ≫ π = 𝟙 F := Projective.factorThru_comp _ _
  obtain ⟨⟨p⟩, t, ht⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (coyoneda.obj (op F)) (colimit.isColimit (Discrete.functor fam))) s
  refine ⟨p.1, ⟨⟨t, Sigma.ι fam p ≫ π, ?_⟩⟩⟩
  rw [← Category.assoc]
  have : t ≫ Sigma.ι fam p = s := ht
  rw [this, hs]

/-- If idempotents split, tiny copresheaves are representable. -/
theorem corep_of_tiny [IsIdempotentComplete D] (F : D ⥤ Type)
    (h : PreservesColimitsOfSize.{0, 0} (coyoneda.obj (op F))) : F.IsCorepresentable := by
  obtain ⟨d, ⟨r⟩⟩ := retract_of_tiny F
  let p : op d ⟶ op d := coyoneda.preimage (r.r ≫ r.i)
  have hp : coyoneda.map p = r.r ≫ r.i := coyoneda.map_preimage _
  have hpp : p ≫ p = p := coyoneda.map_injective (by
    rw [Functor.map_comp, hp]; simp)
  obtain ⟨y, i, e, h1, h2⟩ := IsIdempotentComplete.idempotents_split (op d) p hpp
  have h1' : coyoneda.map i ≫ coyoneda.map e = 𝟙 _ := by rw [← Functor.map_comp, h1]; simp
  have h2' : coyoneda.map e ≫ coyoneda.map i = r.r ≫ r.i := by rw [← Functor.map_comp, h2, hp]
  let iso : coyoneda.obj (op (unop y)) ≅ F :=
    { hom := coyoneda.map i ≫ r.r
      inv := r.i ≫ coyoneda.map e
      hom_inv_id := by
        have : (coyoneda.map i ≫ r.r) ≫ r.i ≫ coyoneda.map e =
          coyoneda.map i ≫ (r.r ≫ r.i) ≫ coyoneda.map e := by simp only [Category.assoc]
        rw [this, ← h2']
        simp only [Category.assoc, h1', Category.comp_id]
      inv_hom_id := by
        have : (r.i ≫ coyoneda.map e) ≫ coyoneda.map i ≫ r.r =
          r.i ≫ (coyoneda.map e ≫ coyoneda.map i) ≫ r.r := by simp only [Category.assoc]
        rw [this, h2']
        simp }
  exact Functor.IsCorepresentable.mk' iso

theorem corep_iff [IsIdempotentComplete D] (F : D ⥤ Type) :
    F.IsCorepresentable ↔ PreservesColimitsOfSize.{0, 0} (coyoneda.obj (op F)) :=
  ⟨tiny_of_corep F, corep_of_tiny F⟩

variable {D' : Type} [SmallCategory D']

/-- Equivalences preserve tiny objects. -/
theorem tiny_map (e : (D ⥤ Type) ≌ (D' ⥤ Type)) (F : D ⥤ Type)
    (h : PreservesColimitsOfSize.{0, 0} (coyoneda.obj (op F))) :
    PreservesColimitsOfSize.{0, 0} (coyoneda.obj (op (e.functor.obj F))) := by
  let i : e.inverse ⋙ coyoneda.obj (op F) ≅ coyoneda.obj (op (e.functor.obj F)) :=
    NatIso.ofComponents (fun G => (e.toAdjunction.homEquiv F G).symm.toIso) (by
      intro G G' f
      ext x
      exact e.toAdjunction.homEquiv_naturality_right_symm x f)
  exact preservesColimits_of_natIso i

/-- The functor induced on the (opposite) sites by an equivalence. -/
theorem site_equiv [IsIdempotentComplete D] [IsIdempotentComplete D']
    (e : (D ⥤ Type) ≌ (D' ⥤ Type)) : Nonempty (D ≌ D') := by
  have hc : ∀ (F : D ⥤ Type), F.IsCorepresentable ↔ (e.functor.obj F).IsCorepresentable := by
    intro F
    rw [corep_iff, corep_iff]
    refine ⟨tiny_map e F, fun h => ?_⟩
    have h3 : PreservesColimitsOfSize.{0, 0} (coyoneda.obj (op ((e.functor ⋙ e.inverse).obj F))) :=
      tiny_map e.symm _ h
    exact preservesColimits_of_natIso (coyoneda.mapIso (e.unitIso.app F).op)
  -- each representable goes to a representable
  let K : Dᵒᵖ ⥤ (D' ⥤ Type) := coyoneda ⋙ e.functor
  have hK : ∀ x, (coyoneda (C := D')).essImage (K.obj x) := by
    intro x
    have : (e.functor.obj (coyoneda.obj x)).IsCorepresentable :=
      (hc _).1 (Functor.IsCorepresentable.mk' (Iso.refl (coyoneda.obj (op (unop x)))))
    exact ⟨op (@Functor.coreprX _ _ _ this), ⟨@Functor.coreprW _ _ _ this⟩⟩
  let L : Dᵒᵖ ⥤ D'ᵒᵖ := Functor.essImage.liftFunctor K coyoneda hK
  let iL : L ⋙ coyoneda ≅ K := Functor.essImage.liftFunctorCompIso K coyoneda hK
  have hLff : (L ⋙ coyoneda).FullyFaithful :=
    (Functor.FullyFaithful.ofFullyFaithful K).ofIso iL.symm
  have : L.Faithful := Functor.Faithful.of_comp_iso iL
  have : L.Full := Functor.Full.of_comp_faithful_iso iL
  have : L.EssSurj := ⟨fun y => by
    have h1 : (e.functor.obj (e.inverse.obj (coyoneda.obj y))).IsCorepresentable :=
      Functor.IsCorepresentable.mk' (X := unop y) ((e.counitIso.app (coyoneda.obj y)).symm)
    have h2 := (hc _).2 h1
    let x := op (Functor.coreprX (e.inverse.obj (coyoneda.obj y)))
    let j : coyoneda.obj x ≅ e.inverse.obj (coyoneda.obj y) := Functor.coreprW _
    exact ⟨x, ⟨coyoneda.preimageIso (iL.app x ≪≫ e.functor.mapIso j ≪≫
      e.counitIso.app (coyoneda.obj y))⟩⟩⟩
  have : L.IsEquivalence := {}
  exact ⟨(opOpEquivalence D).symm.trans (L.asEquivalence.op.trans (opOpEquivalence D'))⟩

end general

/-- Splittings of idempotents of commutative monoids can be computed in `C`. -/
theorem commMon_idem (C : Type) [SmallCategory C] [MonoidalCategory C] [BraidedCategory C]
    [IsIdempotentComplete C] : IsIdempotentComplete (CommMon C) := by
  refine ⟨fun A p hp => ?_⟩
  have hq : p.hom.hom ≫ p.hom.hom = p.hom.hom := by
    rw [← CommMon.comp_hom, hp]
  obtain ⟨Y, i, e, h1, h2⟩ := IsIdempotentComplete.idempotents_split A.X p.hom.hom hq
  have ho : η[A.X] ≫ e ≫ i = η[A.X] := by
    rw [h2]; exact IsMonHom.one_hom p.hom.hom
  have hm : μ[A.X] ≫ e ≫ i = ((e ≫ i) ⊗ₘ (e ≫ i)) ≫ μ[A.X] := by
    rw [h2]; exact IsMonHom.mul_hom p.hom.hom
  have hip : i ≫ e ≫ i = i := by rw [← Category.assoc, h1, Category.id_comp]
  have hm' : ((i ⊗ₘ i) ≫ μ[A.X] ≫ e) ≫ i = (i ⊗ₘ i) ≫ μ[A.X] := by
    rw [Category.assoc, Category.assoc, hm, ← Category.assoc, tensorHom_comp_tensorHom, hip]
  let _ : MonObj Y :=
    { one := η[A.X] ≫ e
      mul := (i ⊗ₘ i) ≫ μ[A.X] ≫ e
      one_mul := by
        rw [← Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom, Category.assoc, ho,
          Category.id_comp]
        have : (η[A.X] ⊗ₘ i) = (𝟙_ C) ◁ i ≫ η[A.X] ▷ A.X := by
          rw [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom]; simp
        rw [this, Category.assoc, ← Category.assoc (η[A.X] ▷ A.X), MonObj.one_mul,
          leftUnitor_naturality_assoc, h1, Category.comp_id]
      mul_one := by
        rw [← Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.assoc, ho,
          Category.id_comp]
        have : (i ⊗ₘ η[A.X]) = i ▷ (𝟙_ C) ≫ A.X ◁ η[A.X] := by
          rw [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom]; simp
        rw [this, Category.assoc, ← Category.assoc (A.X ◁ η[A.X]), MonObj.mul_one,
          rightUnitor_naturality_assoc, h1, Category.comp_id]
      mul_assoc := by
        rw [← Category.assoc (((i ⊗ₘ i) ≫ μ[A.X] ≫ e) ▷ Y), ← tensorHom_id,
          tensorHom_comp_tensorHom, hm', ← Category.assoc (Y ◁ _), ← id_tensorHom,
          tensorHom_comp_tensorHom, hm', Category.id_comp]
        have a1 : (((i ⊗ₘ i) ≫ μ[A.X]) ⊗ₘ i) = ((i ⊗ₘ i) ⊗ₘ i) ≫ μ[A.X] ▷ A.X := by
          rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
        have a2 : (i ⊗ₘ ((i ⊗ₘ i) ≫ μ[A.X])) = (i ⊗ₘ (i ⊗ₘ i)) ≫ A.X ◁ μ[A.X] := by
          rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
        rw [a1, a2, Category.assoc, Category.assoc, ← associator_naturality_assoc,
          ← Category.assoc (μ[A.X] ▷ A.X), MonObj.mul_assoc]
        simp only [Category.assoc] }
  have : IsCommMonObj Y := ⟨by
    change (β_ Y Y).hom ≫ (i ⊗ₘ i) ≫ μ[A.X] ≫ e = (i ⊗ₘ i) ≫ μ[A.X] ≫ e
    rw [← BraidedCategory.braiding_naturality_assoc, IsCommMonObj.mul_comm_assoc]⟩
  have hi : IsMonHom i := ⟨by
      change (η[A.X] ≫ e) ≫ i = _
      rw [Category.assoc, ho], hm'⟩
  have he : IsMonHom e := ⟨rfl, by
      change _ = (e ⊗ₘ e) ≫ (i ⊗ₘ i) ≫ μ[A.X] ≫ e
      rw [← Category.assoc, tensorHom_comp_tensorHom, ← Category.assoc, ← hm]
      simp only [Category.assoc, h1, Category.comp_id]⟩
  refine ⟨⟨Y⟩, CommMon.homMk (@Mon.Hom.mk _ _ _ (CommMon.toMon ⟨Y⟩) A.toMon i hi),
    CommMon.homMk (@Mon.Hom.mk _ _ _ A.toMon (CommMon.toMon ⟨Y⟩) e he), ?_, ?_⟩
  · ext; exact h1
  · ext; exact h2

/-- There is exactly one commutative monoid in a discrete symmetric monoidal category. -/
theorem discrete_terminal (M : Type) [CommMonoid M] :
    Nonempty (CommMon (Discrete M) ≌ Discrete PUnit.{1}) := by
  let F : CommMon (Discrete M) ⥤ Discrete PUnit.{1} := (Functor.const _).obj ⟨PUnit.unit⟩
  have hX : ∀ A : CommMon (Discrete M), A.X = 𝟙_ (Discrete M) := fun A =>
    (Discrete.ext (Discrete.eq_of_hom η[A.X])).symm
  have : F.Faithful := ⟨fun {A B} f g _ => CommMon.hom_ext _ _ (Subsingleton.elim _ _)⟩
  have : F.Full := ⟨fun {A B} f => by
    let g := eqToHom ((hX A).trans (hX B).symm)
    have hg : IsMonHom g := ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    exact ⟨CommMon.homMk (@Mon.Hom.mk _ _ _ A.toMon B.toMon g hg), Subsingleton.elim _ _⟩⟩
  have : F.EssSurj := ⟨fun y => ⟨CommMon.trivial _, ⟨eqToIso (Subsingleton.elim _ _)⟩⟩⟩
  have : F.IsEquivalence := {}
  exact ⟨F.asEquivalence⟩

end CoPShRec

theorem OMA.solution : type_of% @OMA.S_mo_19719_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro C C' _ _ _ _ _ _ _ _
    have := CoPShRec.commMon_idem C
    have := CoPShRec.commMon_idem C'
    exact ⟨fun ⟨e⟩ => CoPShRec.site_equiv e, fun ⟨e⟩ => ⟨e.congrLeft⟩⟩
  · intro C _ _ _ _ F
    have := CoPShRec.commMon_idem C
    exact CoPShRec.corep_iff F
  · intro M M' _ _
    obtain ⟨e⟩ := CoPShRec.discrete_terminal M
    obtain ⟨e'⟩ := CoPShRec.discrete_terminal M'
    exact ⟨⟨e.trans e'.symm⟩, ⟨(e.trans e'.symm).congrLeft⟩,
      ⟨fun ⟨h⟩ => ⟨Discrete.equivOfEquivalence h⟩, fun ⟨h⟩ => ⟨Discrete.equivalence h⟩⟩⟩
