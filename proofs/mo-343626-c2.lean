import OMAStatements.S_mo_343626_c2
import Mathlib

namespace KT343626
open CategoryTheory CategoryTheory.Limits ZeroObject OMA.S_mo_343626_c2

variable {G H : Type} [Groupoid.{0} G] [Groupoid.{0} H]

lemma cls_sum {E E₁ E₂ : Bun G} (i : E ≅ E₁ ⊞ E₂) : cls E = cls E₁ + cls E₂ := by
  unfold cls
  rw [← QuotientAddGroup.mk_add, QuotientAddGroup.eq]
  have h : FreeAbelianGroup.of E - (FreeAbelianGroup.of E₁ + FreeAbelianGroup.of E₂) ∈
      AddSubgroup.closure (sumRel G) := AddSubgroup.subset_closure ⟨E, E₁, E₂, ⟨i⟩, rfl⟩
  have h2 := neg_mem h
  convert h2 using 1
  abel

/-- universal property -/
noncomputable def lift {A : Type*} [AddCommGroup A] (f : Bun G → A)
    (hf : ∀ E E₁ E₂ : Bun G, Nonempty (E ≅ E₁ ⊞ E₂) → f E = f E₁ + f E₂) : K0 G →+ A :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift f) (by
    rw [AddSubgroup.closure_le]
    rintro x ⟨E, E₁, E₂, h, rfl⟩
    simp [hf E E₁ E₂ h])

lemma lift_cls {A : Type*} [AddCommGroup A] (f : Bun G → A)
    (hf : ∀ E E₁ E₂ : Bun G, Nonempty (E ≅ E₁ ⊞ E₂) → f E = f E₁ + f E₂) (E : Bun G) :
    lift f hf (cls E) = f E := by
  simp [lift, cls]

lemma zero_sum (E : Bun G) : Nonempty (E ≅ E ⊞ (0 : Bun G)) :=
  ⟨(isoBiprodZero (isZero_zero _))⟩

lemma cls_zero : cls (0 : Bun G) = 0 := by
  obtain ⟨i⟩ := zero_sum (0 : Bun G)
  have := cls_sum i
  simpa using this

lemma cls_iso {E E' : Bun G} (i : E ≅ E') : cls E = cls E' := by
  obtain ⟨j⟩ := zero_sum E'
  rw [cls_sum (i ≪≫ j), cls_zero, add_zero]

lemma exists_diff (x : K0 G) : ∃ E F : Bun G, x = cls E - cls F := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  induction y using FreeAbelianGroup.induction_on with
  | zero => exact ⟨0, 0, by simp⟩
  | of E => exact ⟨E, 0, by rw [cls_zero, sub_zero]; rfl⟩
  | neg E h => exact ⟨0, E, by rw [cls_zero, zero_sub]; rfl⟩
  | add a b ha hb =>
    obtain ⟨E, F, h⟩ := ha
    obtain ⟨E', F', h'⟩ := hb
    refine ⟨E ⊞ E', F ⊞ F', ?_⟩
    rw [cls_sum (Iso.refl (E ⊞ E')), cls_sum (Iso.refl (F ⊞ F')), QuotientAddGroup.mk_add, h, h']
    abel

lemma hom_ext {A : Type*} [AddCommGroup A] {f g : K0 G →+ A} (h : ∀ E, f (cls E) = g (cls E)) :
    f = g := by
  refine DFunLike.ext _ _ fun x => ?_
  obtain ⟨E, F, rfl⟩ := exists_diff x
  simp [h]

lemma map_sum {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]
    [HasBinaryBiproducts C] [HasBinaryBiproducts D] (W : C ⥤ D) [W.Additive] (X Y : C) :
    Nonempty (W.obj (X ⊞ Y) ≅ W.obj X ⊞ W.obj Y) := by
  have : PreservesBinaryBiproducts W := preservesBinaryBiproducts_of_preservesBiproducts W
  exact ⟨W.mapBiprod X Y⟩

lemma pull_sum (F : G ⥤ H) (E E₁ E₂ : Bun H) (h : Nonempty (E ≅ E₁ ⊞ E₂)) :
    Nonempty (F ⋙ E ≅ (F ⋙ E₁) ⊞ (F ⋙ E₂)) := by
  obtain ⟨i⟩ := h
  let W := (Functor.whiskeringLeft G H (FGModuleCat.{0} ℂ)).obj F
  have : W.Additive := { map_add := by intros; rfl }
  exact ⟨W.mapIso i ≪≫ (map_sum W E₁ E₂).some⟩

noncomputable def pull (F : G ⥤ H) : K0 H →+ K0 G :=
  lift (fun E => cls (F ⋙ E)) (fun E E₁ E₂ h => cls_sum (pull_sum F E E₁ E₂ h).some)

lemma pull_cls (F : G ⥤ H) (E : Bun H) : pull F (cls E) = cls (F ⋙ E) := lift_cls _ _ _

theorem part1 (F : G ≌ H) :
    ∃ e : K0 H ≃+ K0 G, ∀ E : Bun H, e (cls E) = cls (F.functor ⋙ E) := by
  refine ⟨AddMonoidHom.toAddEquiv (pull F.functor) (pull F.inverse) ?_ ?_, fun E => pull_cls _ _⟩
  · apply hom_ext
    intro E
    simp only [AddMonoidHom.comp_apply, pull_cls, AddMonoidHom.id_apply]
    exact cls_iso ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight F.counitIso E ≪≫
      Functor.leftUnitor E)
  · apply hom_ext
    intro E
    simp only [AddMonoidHom.comp_apply, pull_cls, AddMonoidHom.id_apply]
    exact cls_iso ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight F.unitIso.symm E ≪≫
      Functor.leftUnitor E)

lemma rank_iso {V W : FGModuleCat.{0} ℂ} (i : V ≅ W) :
    Module.finrank ℂ V = Module.finrank ℂ W :=
  LinearEquiv.finrank_eq (FGModuleCat.isoToLinearEquiv i)

lemma rank_biprod (V W : FGModuleCat.{0} ℂ) :
    Module.finrank ℂ (V ⊞ W : FGModuleCat.{0} ℂ) = Module.finrank ℂ V + Module.finrank ℂ W := by
  let U := forget₂ (FGModuleCat.{0} ℂ) (ModuleCat.{0} ℂ)
  have : U.Additive := { map_add := by intros; rfl }
  have i : U.obj (V ⊞ W) ≅ ModuleCat.of ℂ (V × W) :=
    (map_sum U V W).some ≪≫ ModuleCat.biprodIsoProd _ _
  have := LinearEquiv.finrank_eq i.toLinearEquiv
  rw [← Module.finrank_prod]
  exact this

theorem part2 (X : Type) : ∃ e : K0 (Discrete X) ≃+ (X → ℤ),
      ∀ (E : Bun (Discrete X)) (x : X),
        e (cls E) x = (Module.finrank ℂ (E.obj ⟨x⟩) : ℤ) := by
  let r : K0 (Discrete X) →+ (X → ℤ) :=
    lift (fun E x => (Module.finrank ℂ (E.obj ⟨x⟩) : ℤ)) (by
      rintro E E₁ E₂ ⟨i⟩
      funext x
      let W := (evaluation (Discrete X) (FGModuleCat.{0} ℂ)).obj ⟨x⟩
      have : W.Additive := { map_add := by intros; rfl }
      have := rank_iso (W.mapIso i ≪≫ (map_sum W E₁ E₂).some)
      rw [rank_biprod] at this
      simp only [Pi.add_apply]
      exact_mod_cast this)
  have hr : ∀ E x, r (cls E) x = (Module.finrank ℂ (E.obj ⟨x⟩) : ℤ) := fun E x =>
    congrFun (lift_cls _ _ E) x
  have inj : Function.Injective r := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨E, F, rfl⟩ := exists_diff y
    rw [map_sub, sub_eq_zero] at hy
    have h : ∀ x : Discrete X, Nonempty (E.obj x ≅ F.obj x) := by
      rintro ⟨x⟩
      have h1 := congrFun hy x
      rw [hr, hr] at h1
      have h2 : Module.finrank ℂ (E.obj ⟨x⟩) = Module.finrank ℂ (F.obj ⟨x⟩) := by exact_mod_cast h1
      exact ⟨(LinearEquiv.ofFinrankEq _ _ h2).toFGModuleCatIso⟩
    rw [cls_iso (Discrete.natIso fun x => (h x).some), sub_self]
  have surj : Function.Surjective r := by
    intro f
    let T : (X → ℕ) → Bun (Discrete X) := fun n =>
      Discrete.functor fun x => FGModuleCat.of ℂ (Fin (n x) → ℂ)
    have hT : ∀ n x, r (cls (T n)) x = (n x : ℤ) := by
      intro n x
      rw [hr]
      have : Module.finrank ℂ (Fin (n x) → ℂ) = n x := by simp
      exact_mod_cast this
    refine ⟨cls (T fun x => (f x).toNat) - cls (T fun x => (-f x).toNat), ?_⟩
    funext x
    rw [map_sub, Pi.sub_apply, hT, hT]
    omega
  exact ⟨AddEquiv.ofBijective r ⟨inj, surj⟩, hr⟩

end KT343626

theorem OMA.solution : type_of% @OMA.S_mo_343626_c2.main :=
  ⟨fun _ _ _ _ F => KT343626.part1 F, KT343626.part2⟩
