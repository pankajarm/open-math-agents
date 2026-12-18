import OMAStatements.S_mo_361701

namespace OMA.P_mo_361701

open OMA.S_mo_361701 CategoryTheory MorphismProperty

universe u

lemma leftHorns_eq_ofHoms :
    leftHorns.{u} = MorphismProperty.ofHoms
      (fun p : ULift.{u} ((n : ℕ) × Fin (n + 1)) =>
        (SSet.horn.{u} (p.down.1 + 1) p.down.2.castSucc).ι) := by
  ext A B f
  simp only [leftHorns, iSup_iff]
  constructor
  · rintro ⟨n, h⟩
    cases h with | mk i => exact ofHoms.mk (ULift.up (⟨n, i⟩ : (n : ℕ) × Fin (n + 1)))
  · intro h
    cases h with | mk p => exact ⟨p.down.1, ofHoms.mk p.down.2⟩

lemma horn_preserves_filtered (n : ℕ) (i : Fin (n + 1)) :
    Limits.PreservesFilteredColimits
      (coyoneda.obj (Opposite.op (SSet.horn.{u} (n + 1) i.castSucc : SSet.{u}))) := by
  infer_instance

lemma leftHorns_isCardinal [Fact Cardinal.aleph0.{u}.IsRegular]
    [OrderBot Cardinal.aleph0.{u}.ord.ToType] :
    leftHorns.{u}.IsCardinalForSmallObjectArgument Cardinal.aleph0.{u} where
  isSmall := by
    rw [leftHorns_eq_ofHoms]
    exact MorphismProperty.isSmall_ofHoms _
  preservesColimit := by
    intro A B X Y i hi f hf
    rw [leftHorns, iSup_iff] at hi
    rcases hi with ⟨n, hi⟩
    cases hi with | mk j =>
    have : Limits.PreservesFilteredColimits
        (coyoneda.obj (Opposite.op (SSet.horn.{u} (n + 1) j.castSucc : SSet.{u}))) :=
      horn_preserves_filtered n j
    infer_instance

lemma aleph0_toType_nonempty : (Set.univ : Set Cardinal.aleph0.{u}.ord.ToType).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty, Set.univ_eq_empty_iff] at h
  have h0 : Cardinal.aleph0.{u}.ord = 0 := by
    rw [← Ordinal.type_toType Cardinal.aleph0.{u}.ord]
    exact Ordinal.type_eq_zero_iff_isEmpty.mpr h
  rw [Cardinal.ord_aleph0] at h0
  exact Ordinal.omega0_pos.ne' h0

noncomputable def orderIsoNat : ℕ ≃o Cardinal.aleph0.{u}.ord.ToType := by
  have htype : Ordinal.type ((· < ·) : Cardinal.aleph0.{u}.ord.ToType → Cardinal.aleph0.{u}.ord.ToType → Prop) =
      Ordinal.omega0.{u} := by
    rw [Ordinal.type_toType, Cardinal.ord_aleph0]
  have hlt : ∀ n : ℕ, (n : Ordinal.{u}) <
      Ordinal.type ((· < ·) : Cardinal.aleph0.{u}.ord.ToType → Cardinal.aleph0.{u}.ord.ToType → Prop) := by
    intro n; rw [htype]; exact Ordinal.nat_lt_omega0 n
  have hback : ∀ x : Cardinal.aleph0.{u}.ord.ToType,
      ∃ n : ℕ, Ordinal.typein ((· < ·) : Cardinal.aleph0.{u}.ord.ToType → Cardinal.aleph0.{u}.ord.ToType → Prop) x = n := by
    intro x
    have hx : Ordinal.typein ((· < ·) : Cardinal.aleph0.{u}.ord.ToType → Cardinal.aleph0.{u}.ord.ToType → Prop) x <
        Ordinal.omega0.{u} := by
      rw [← htype]; exact Ordinal.typein_lt_type _ x
    exact Ordinal.lt_omega0.mp hx
  refine
    { toFun := fun n => Ordinal.enum ((· < ·) : Cardinal.aleph0.{u}.ord.ToType → Cardinal.aleph0.{u}.ord.ToType → Prop) ⟨n, hlt n⟩
      invFun := fun x => (hback x).choose
      left_inv := fun n => by
        have hspec := (hback (Ordinal.enum ((· < ·) : Cardinal.aleph0.{u}.ord.ToType → Cardinal.aleph0.{u}.ord.ToType → Prop) ⟨n, hlt n⟩)).choose_spec
        have henum : Ordinal.typein ((· < ·) : Cardinal.aleph0.{u}.ord.ToType → Cardinal.aleph0.{u}.ord.ToType → Prop)
            (Ordinal.enum ((· < ·) : Cardinal.aleph0.{u}.ord.ToType → Cardinal.aleph0.{u}.ord.ToType → Prop) ⟨n, hlt n⟩) = n :=
          Ordinal.typein_enum _ (hlt n)
        exact Nat.cast_injective (henum.symm.trans hspec).symm
      right_inv := fun x => by
        have hspec := (hback x).choose_spec
        apply (Ordinal.typein ((· < ·) : Cardinal.aleph0.{u}.ord.ToType → Cardinal.aleph0.{u}.ord.ToType → Prop)).injective
        rw [Ordinal.typein_enum, hspec]
      map_rel_iff' := fun {a b} => by
        change Ordinal.enum _ ⟨(a : Ordinal.{u}), hlt a⟩ ≤ Ordinal.enum _ ⟨(b : Ordinal.{u}), hlt b⟩ ↔ a ≤ b
        rw [← not_lt, ← not_lt (a := b)]
        have hlt_iff : Ordinal.enum ((· < ·) : Cardinal.aleph0.{u}.ord.ToType → Cardinal.aleph0.{u}.ord.ToType → Prop)
            ⟨(b : Ordinal.{u}), hlt b⟩ <
            Ordinal.enum ((· < ·) : Cardinal.aleph0.{u}.ord.ToType → Cardinal.aleph0.{u}.ord.ToType → Prop)
            ⟨(a : Ordinal.{u}), hlt a⟩ ↔ b < a := by
          have := (Ordinal.enum ((· < ·) : Cardinal.aleph0.{u}.ord.ToType → Cardinal.aleph0.{u}.ord.ToType → Prop)).map_rel_iff
            (a := ⟨(b : Ordinal.{u}), hlt b⟩) (b := ⟨(a : Ordinal.{u}), hlt a⟩)
          exact this.trans (Subtype.mk_lt_mk.trans Nat.cast_lt)
        exact not_congr hlt_iff }

lemma transfinite_of_orderIso_nat {C : Type*} [Category C] {W : MorphismProperty C}
    [W.RespectsIso]
    {K : Type*} [LinearOrder K] [OrderBot K] [SuccOrder K] [WellFoundedLT K]
    (e : ℕ ≃o K) {X Y : C} {f : X ⟶ Y}
    (hf : transfiniteCompositionsOfShape W K f) :
    transfiniteCompositionsOfShape W ℕ f := by
  rcases hf with ⟨c⟩
  let eqv : ℕ ≌ K :=
    CategoryTheory.Equivalence.mk e.monotone.functor e.symm.monotone.functor
      (NatIso.ofComponents fun n => eqToIso (e.symm_apply_apply n).symm)
      (NatIso.ofComponents fun k => eqToIso (e.apply_symm_apply k))
  refine ⟨{
    F := e.monotone.functor ⋙ c.F
    isoBot := c.F.mapIso (eqToIso e.map_bot) ≪≫ c.isoBot
    isWellOrderContinuous := by
      constructor
      intro j hj
      cases j with
      | zero => exact (hj.1 (isMin_bot)).elim
      | succ k => exact (hj.2 k (Order.covBy_succ k)).elim
    incl :=
      { app := fun j => c.incl.app (e j)
        naturality := fun {j₁ j₂} h => c.incl.naturality (homOfLE (e.monotone (leOfHom h))) }
    isColimit := Limits.IsColimit.whiskerEquivalence c.isColimit eqv
    fac := by
      simp only [Iso.trans_inv, Functor.mapIso_inv]
      have hnat : c.F.map (eqToHom e.map_bot.symm) ≫ c.incl.app (e ⊥) = c.incl.app ⊥ := by
        simp
      erw [Category.assoc]
      exact (congrArg (c.isoBot.inv ≫ ·) hnat).trans c.fac
    map_mem := fun j hj => by
      have hej : ¬ IsMax (e j) := fun h => hj fun a ha => e.le_iff_le.mp (h (e.monotone ha))
      have hsucc : e (Order.succ j) = Order.succ (e j) := e.map_succ j
      have hmem := c.map_mem (e j) hej
      have hiso : CategoryTheory.Arrow.mk ((e.monotone.functor ⋙ c.F).map (homOfLE (Order.le_succ j))) ≅
          CategoryTheory.Arrow.mk (c.F.map (homOfLE (Order.le_succ (e j)))) :=
        CategoryTheory.Arrow.isoMk (Iso.refl _) (c.F.mapIso (eqToIso hsucc)) (by
          erw [Category.id_comp, ← c.F.map_comp]
          rfl)
      exact (W.arrow_mk_iso_iff hiso).mpr hmem
  }⟩

lemma main_proof :
    ∃ F : FunctorialFactorizationData (leftAnodyne.{u}) (leftFibrations.{u}),
      ∀ f : Arrow SSet.{u},
        transfiniteCompositionsOfShape (coproducts.{u} leftHorns.{u}).pushouts ℕ
          (F.i.app f) := by
  have : Fact Cardinal.aleph0.{u}.IsRegular := ⟨Cardinal.isRegular_aleph0⟩
  let : Bot Cardinal.aleph0.{u}.ord.ToType :=
    ⟨WellFounded.min wellFounded_lt Set.univ aleph0_toType_nonempty⟩
  let : OrderBot Cardinal.aleph0.{u}.ord.ToType :=
    ⟨fun a => not_lt.mp (WellFounded.not_lt_min wellFounded_lt Set.univ (Set.mem_univ a))⟩
  have := leftHorns_isCardinal.{u}
  refine ⟨SmallObject.functorialFactorizationData leftHorns.{u} Cardinal.aleph0.{u}, fun f => ?_⟩
  apply transfinite_of_orderIso_nat orderIsoNat
  exact SmallObject.transfiniteCompositionsOfShape_ιObj leftHorns.{u} Cardinal.aleph0.{u} f.hom

end OMA.P_mo_361701

theorem OMA.solution : type_of% @OMA.S_mo_361701.main :=
  OMA.P_mo_361701.main_proof
