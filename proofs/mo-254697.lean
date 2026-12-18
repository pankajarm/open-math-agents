import OMAStatements.S_mo_254697

open CategoryTheory

namespace OMA.P_mo_254697

open OMA.S_mo_254697

/-! ### 1. Basic invariants of `quasiEquiv`: `Nonempty`, `HasZeroObj`, and `H0IsoClasses` -/

private def emptyMap (Y : Dg) : emptyDg ⟶ Y where
  obj x := Empty.elim x
  hom x _ := Empty.elim x
  map_id x := Empty.elim x
  map_comp x _ _ _ _ := Empty.elim x
  map_d x _ _ := Empty.elim x
  map_proj x _ _ _ := Empty.elim x

private lemma emptyMap_unique {Y : Dg} (f : emptyDg ⟶ Y) : f = emptyMap Y := by
  apply DgMap.ext
  · funext x; exact Empty.elim x
  · exact Function.hfunext rfl fun x _ _ => Empty.elim x

private def eq_emptyDg_iso {X : Dg} (hX : IsEmpty X.Obj) : X ≅ emptyDg :=
  { hom :=
      { obj := fun x => hX.elim x
        hom := fun x => hX.elim x
        map_id := fun x => hX.elim x
        map_comp := fun x => hX.elim x
        map_d := fun x => hX.elim x
        map_proj := fun x => hX.elim x }
    inv := emptyMap X
    hom_inv_id := by
      apply DgMap.ext
      · funext x; exact hX.elim x
      · exact Function.hfunext rfl fun x _ _ => hX.elim x
    inv_hom_id := (emptyMap_unique _).trans (emptyMap_unique (𝟙 emptyDg)).symm }

/-- `Nonempty X.Obj` descends to `Hqe ⥤ Type`. -/
private def nonemptyFunctorDg : Dg ⥤ Type where
  obj X := PLift (Nonempty X.Obj)
  map F := TypeCat.ofHom fun x => PLift.up (x.down.map F.obj)
  map_id _ := rfl
  map_comp _ _ := rfl

private lemma nonemptyFunctorDg_inverts {X Y : Dg} (F : X ⟶ Y) (hF : quasiEquiv F) :
    IsIso (nonemptyFunctorDg.map F) := by
  rw [isIso_iff_bijective]
  refine ⟨fun (a b : PLift (Nonempty X.Obj)) _ => Subsingleton.elim a b, fun y0 => ?_⟩
  rcases y0.down with ⟨y⟩
  rcases hF.2.2 y with ⟨x, _, _, _, _, _, _⟩
  exact ⟨PLift.up ⟨x⟩, rfl⟩

private noncomputable def nonemptyFunctor : Hqe ⥤ Type :=
  Localization.Construction.lift nonemptyFunctorDg
    (fun _ _ F hF => nonemptyFunctorDg_inverts F hF)

private lemma not_iso_A_emptyDg : ¬ Nonempty (Q.obj A ≅ Q.obj emptyDg) := by
  rintro ⟨e⟩
  have h1 : nonemptyFunctor.obj (Q.obj A) ≅ nonemptyFunctor.obj (Q.obj emptyDg) :=
    nonemptyFunctor.mapIso e
  have x : PLift (Nonempty emptyDg.Obj) := h1.hom (PLift.up ⟨()⟩)
  rcases x.down with ⟨e0⟩
  exact Empty.elim e0

/-- `HasZeroObj X` (`∃ x : X.Obj, X.Boundary 0 (X.ident x)`) descends to `Hqe ⥤ Type`. -/
private def HasZeroObj (X : Dg) : Prop :=
  ∃ x : X.Obj, X.Boundary 0 (X.ident x)

private lemma map_boundary {X Y : Dg} (F : X ⟶ Y) {x y : X.Obj} {n : ℤ} {f : X.Hom x y}
    (hf : X.Boundary n f) : Y.Boundary n (F.hom x y f) := by
  rcases hf with ⟨s, hs_deg, hs_d⟩
  refine ⟨F.hom x y s, ?_, ?_⟩
  · rw [← F.map_proj, hs_deg]
  · rw [← F.map_d, hs_d]

private lemma map_cycle {X Y : Dg} (F : X ⟶ Y) {x y : X.Obj} {n : ℤ} {f : X.Hom x y}
    (hf : X.Cycle n f) : Y.Cycle n (F.hom x y f) := by
  refine ⟨?_, ?_⟩
  · rw [← F.map_proj, hf.1]
  · rw [← F.map_d, hf.2, map_zero]

private def hasZeroObjFunctorDg : Dg ⥤ Type where
  obj X := PLift (HasZeroObj X)
  map F := TypeCat.ofHom fun x => PLift.up (by
    rcases x.down with ⟨a, ha⟩
    exact ⟨F.obj a, by rw [← F.map_id]; exact map_boundary F ha⟩)
  map_id _ := rfl
  map_comp _ _ := rfl

private lemma boundary_add {X : Dg} {x y : X.Obj} {n : ℤ} {f g : X.Hom x y}
    (hf : X.Boundary n f) (hg : X.Boundary n g) : X.Boundary n (f + g) := by
  rcases hf with ⟨s, hs1, hs2⟩
  rcases hg with ⟨t, ht1, ht2⟩
  exact ⟨s + t, by rw [map_add, hs1, ht1], by rw [map_add, hs2, ht2]⟩

private lemma boundary_neg {X : Dg} {x y : X.Obj} {n : ℤ} {f : X.Hom x y}
    (hf : X.Boundary n f) : X.Boundary n (-f) := by
  rcases hf with ⟨s, hs1, hs2⟩
  exact ⟨-s, by rw [map_neg, hs1], by rw [map_neg, hs2]⟩

private lemma boundary_comp_cycle {X : Dg} {x y z : X.Obj} {f : X.Hom x y} {g : X.Hom y z}
    (hf : X.Boundary 0 f) (hg : X.Cycle 0 g) : X.Boundary 0 (X.comp x y z f g) := by
  rcases hf with ⟨s, hs1, hs2⟩
  refine ⟨X.comp x y z s g, ?_, ?_⟩
  · have h := X.comp_degree x y z (0 - 1) 0 s g hs1 hg.1
    simpa using h
  · have h := X.leibniz x y z 0 s g hg.1
    simp [hg.2, hs2] at h
    exact h

private lemma cycle_comp_boundary {X : Dg} {x y z : X.Obj} {f : X.Hom x y} {g : X.Hom y z}
    (hf : X.Cycle 0 f) (hg : X.Boundary 0 g) : X.Boundary 0 (X.comp x y z f g) := by
  rcases hg with ⟨s, hs1, hs2⟩
  refine ⟨X.comp x y z f s, ?_, ?_⟩
  · have h := X.comp_degree x y z 0 (0 - 1) f s hf.1 hs1
    simpa using h
  · have h := X.leibniz x y z (0 - 1) f s hs1
    simp [hf.2, hs2] at h
    exact h

private lemma hasZeroObjFunctorDg_inverts {X Y : Dg} (F : X ⟶ Y) (hF : quasiEquiv F) :
    IsIso (hasZeroObjFunctorDg.map F) := by
  rw [isIso_iff_bijective]
  refine ⟨fun (a b : PLift (HasZeroObj X)) _ => Subsingleton.elim a b, fun y0 => ?_⟩
  rcases y0.down with ⟨y, hy⟩
  rcases hF.2.2 y with ⟨x, f, g, hf_cyc, hg_cyc, hfg, _⟩
  have hfg_bdy : Y.Boundary 0 (Y.comp (F.obj x) y (F.obj x) f g) := by
    have h1 : Y.comp (F.obj x) y (F.obj x) f g =
        Y.comp (F.obj x) y (F.obj x) (Y.comp (F.obj x) y y f (Y.ident y)) g := by
      rw [Y.comp_id]
    rw [h1]
    exact boundary_comp_cycle (cycle_comp_boundary hf_cyc hy) hg_cyc
  have hid_Y_bdy : Y.Boundary 0 (Y.ident (F.obj x)) := by
    have h1 : Y.ident (F.obj x) =
        Y.comp (F.obj x) y (F.obj x) f g + -(Y.comp (F.obj x) y (F.obj x) f g - Y.ident (F.obj x)) := by
      abel
    rw [h1]
    exact boundary_add hfg_bdy (boundary_neg hfg)
  have hid_X_bdy : X.Boundary 0 (X.ident x) :=
    hF.1 x x 0 (X.ident x) ⟨X.id_degree x, X.id_closed x⟩ (by rwa [F.map_id])
  exact ⟨PLift.up ⟨x, hid_X_bdy⟩, rfl⟩

private noncomputable def hasZeroObjFunctor : Hqe ⥤ Type :=
  Localization.Construction.lift hasZeroObjFunctorDg
    (fun _ _ F hF => hasZeroObjFunctorDg_inverts F hF)

/-! ### 2. `Q.obj emptyDg` is initial in `Hqe` -/

private noncomputable def initial_Q_emptyDg (Y : Hqe) : Unique (Q.obj emptyDg ⟶ Y) where
  default := Q.map (emptyMap Y.as.obj)
  uniq f := by
    rcases Y with ⟨Y₀⟩
    refine Quot.inductionOn f fun p => ?_
    clear f
    dsimp only at p ⊢
    induction p using Quiver.Path.rec with
    | nil =>
      change 𝟙 (Q.obj emptyDg) = Q.map (emptyMap emptyDg)
      rw [← Q.map_id]
      congr 1
      exact emptyMap_unique (𝟙 emptyDg)
    | @cons Y₁ Y₂ p e ih =>
      let f₁ : Q.obj emptyDg ⟶ Q.obj Y₁.obj := Quot.mk _ p
      let f₂ : Q.obj Y₁.obj ⟶ Q.obj Y₂.obj := Quot.mk _ (Quiver.Path.cons Quiver.Path.nil e)
      change f₁ ≫ f₂ = Q.map (emptyMap Y₂.obj)
      have ih' : f₁ = Q.map (emptyMap Y₁.obj) := ih
      rw [ih']
      dsimp only [f₂]
      clear f₂
      match e with
      | Sum.inl g =>
        change Q.map (emptyMap Y₁.obj) ≫ Q.map g = Q.map (emptyMap Y₂.obj)
        rw [← Q.map_comp]
        congr 1
        exact emptyMap_unique _
      | Sum.inr ⟨g, hg⟩ =>
        have : IsIso (Q.map g) := quasiEquiv.Q_inverts g hg
        let ginv : Q.obj Y₁.obj ⟶ Q.obj Y₂.obj :=
          Quot.mk _ (Quiver.Path.nil.cons (Sum.inr ⟨g, hg⟩))
        change Q.map (emptyMap Y₁.obj) ≫ ginv = Q.map (emptyMap Y₂.obj)
        rw [← cancel_mono (Q.map g), Category.assoc]
        have hinv : ginv ≫ Q.map g = 𝟙 (Q.obj Y₁.obj) :=
          (Localization.Construction.wIso g hg).inv_hom_id
        rw [hinv, Category.comp_id, ← Q.map_comp]
        congr 1
        exact (emptyMap_unique _).symm

/-! ### 3. `IsRHom (Q.obj B) (Q.obj emptyDg)` for any `B` with `¬ HasZeroObj B` -/

private lemma isRHom_emptyDg_of_no_zeroObj (B : Dg) (hB : ¬ HasZeroObj B) :
    IsRHom (Q.obj B) (Q.obj emptyDg) := by
  have hequiv : ∀ X : Hqe, (tensorA.obj X ⟶ Q.obj B) ≃ (X ⟶ Q.obj emptyDg) := by
    intro X
    by_cases hX : Nonempty X.as.obj.Obj
    · have h1 : IsEmpty (tensorA.obj X ⟶ Q.obj B) := ⟨fun f => by
        have hX0 : HasZeroObj (zeroHoms X.as.obj.Obj) := by
          rcases hX with ⟨x⟩
          exact ⟨x, 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
        have hB0 : PLift (HasZeroObj B) := hasZeroObjFunctor.map f (PLift.up hX0)
        exact hB hB0.down⟩
      have h2 : IsEmpty (X ⟶ Q.obj emptyDg) := ⟨fun f => by
        have hE0 : PLift (Nonempty emptyDg.Obj) := nonemptyFunctor.map f (PLift.up hX)
        rcases hE0.down with ⟨e0⟩
        exact Empty.elim e0⟩
      exact Equiv.equivOfIsEmpty _ _
    · have hX_empty : IsEmpty X.as.obj.Obj := not_nonempty_iff.mp hX
      let eX := eq_emptyDg_iso hX_empty
      let eTX := eq_emptyDg_iso (X := zeroHoms X.as.obj.Obj) hX_empty
      haveI := initial_Q_emptyDg (Q.obj B)
      haveI hU1 : Unique (tensorA.obj X ⟶ Q.obj B) :=
        Equiv.unique (Iso.homCongr (Q.mapIso eTX) (Iso.refl (Q.obj B)))
      haveI := initial_Q_emptyDg (Q.obj emptyDg)
      haveI hU2 : Unique (X ⟶ Q.obj emptyDg) :=
        Equiv.unique (Iso.homCongr (Q.mapIso eX) (Iso.refl (Q.obj emptyDg)))
      exact ⟨fun _ => default, fun _ => default, fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩
  refine ⟨hequiv, fun X Y f g => ?_⟩
  by_cases hX : Nonempty X.as.obj.Obj
  · exfalso
    have hY' : PLift (Nonempty Y.as.obj.Obj) := nonemptyFunctor.map f (PLift.up hX)
    rcases hY'.down with ⟨y⟩
    have hY0 : HasZeroObj (zeroHoms Y.as.obj.Obj) := ⟨y, 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    have hB0 : PLift (HasZeroObj B) := hasZeroObjFunctor.map g (PLift.up hY0)
    exact hB hB0.down
  · have hX_empty : IsEmpty X.as.obj.Obj := not_nonempty_iff.mp hX
    let eX := eq_emptyDg_iso hX_empty
    haveI := initial_Q_emptyDg (Q.obj emptyDg)
    haveI : Unique (X ⟶ Q.obj emptyDg) :=
      Equiv.unique (Iso.homCongr (Q.mapIso eX) (Iso.refl (Q.obj emptyDg)))
    exact Subsingleton.elim _ _

/-! ### 4. Two non-isomorphic dg categories `oneZ, twoZ` with `¬ HasZeroObj` -/

private def oneZ : Dg where
  Obj := Unit
  Hom _ _ := ModuleCat.of ℤ ℤ
  proj _ _ n := if n = 0 then LinearMap.id else 0
  d _ _ := 0
  ident _ := (1 : ℤ)
  comp _ _ _ := LinearMap.mul ℤ ℤ
  project _ _ n m f := by
    by_cases hm : m = 0
    · subst hm; by_cases hn : n = 0 <;> simp [hn]
    · by_cases hn : n = 0 <;> simp [hn, hm]
  decompose _ _ f := ⟨{0}, by simp⟩
  d_sq _ _ _ := rfl
  d_degree _ _ _ _ _ := by simp
  id_degree _ := by simp
  id_closed _ := rfl
  id_comp _ _ f := one_mul f
  comp_id _ _ f := mul_one f
  assoc _ _ _ _ f g h := mul_assoc f g h
  comp_degree _ _ _ n m f g hf hg := by
    by_cases hn : n = 0
    · subst hn
      by_cases hm : m = 0
      · subst hm; simp
      · simp [hm] at hg; subst hg; simp
    · simp [hn] at hf; subst hf; simp
  leibniz _ _ _ _ _ _ _ := by simp

private lemma not_hasZeroObj_oneZ : ¬ HasZeroObj oneZ := by
  rintro ⟨_, _, _, hs_d⟩
  change (0 : ℤ) = 1 at hs_d
  exact zero_ne_one hs_d

private abbrev twoZHom : Bool → Bool → ModuleCat.{0} ℤ
  | false, false => ModuleCat.of ℤ ℤ
  | true, true => ModuleCat.of ℤ ℤ
  | false, true => ModuleCat.of ℤ PUnit
  | true, false => ModuleCat.of ℤ PUnit

private def twoZ : Dg where
  Obj := Bool
  Hom := twoZHom
  proj _ _ n := if n = 0 then LinearMap.id else 0
  d _ _ := 0
  ident
    | false => (1 : ℤ)
    | true => (1 : ℤ)
  comp
    | false, false, false => LinearMap.mul ℤ ℤ
    | true, true, true => LinearMap.mul ℤ ℤ
    | false, false, true => 0
    | false, true, false => 0
    | false, true, true => 0
    | true, false, false => 0
    | true, false, true => 0
    | true, true, false => 0
  project _ _ n m f := by
    by_cases hm : m = 0
    · subst hm; by_cases hn : n = 0 <;> simp [hn]
    · by_cases hn : n = 0 <;> simp [hn, hm]
  decompose _ _ f := ⟨{0}, by simp⟩
  d_sq _ _ _ := rfl
  d_degree _ _ _ _ _ := by simp
  id_degree b := by cases b <;> rfl
  id_closed b := by cases b <;> rfl
  id_comp a b f := by
    cases a <;> cases b
    · change (1 : ℤ) * f = f; exact one_mul f
    · exact Subsingleton.elim PUnit.unit f
    · exact Subsingleton.elim PUnit.unit f
    · change (1 : ℤ) * f = f; exact one_mul f
  comp_id a b f := by
    cases a <;> cases b
    · change (f : ℤ) * 1 = f; exact mul_one f
    · exact Subsingleton.elim PUnit.unit f
    · exact Subsingleton.elim PUnit.unit f
    · change (f : ℤ) * 1 = f; exact mul_one f
  assoc w x y z f g h := by
    cases w <;> cases x <;> cases y <;> cases z <;> simp [mul_assoc]
  comp_degree a b c n m f g hf hg := by
    by_cases hn : n = 0
    · subst hn
      by_cases hm : m = 0
      · subst hm; simp
      · simp [hm] at hg; subst hg; simp
    · simp [hn] at hf; subst hf; simp
  leibniz _ _ _ _ _ _ _ := by simp

private lemma not_hasZeroObj_twoZ : ¬ HasZeroObj twoZ := by
  rintro ⟨b, _, _, hs_d⟩
  cases b
  · change (0 : ℤ) = 1 at hs_d; exact zero_ne_one hs_d
  · change (0 : ℤ) = 1 at hs_d; exact zero_ne_one hs_d

/-- `H⁰`-isomorphism classes of objects, descending to `Hqe ⥤ Type`. -/
private def h0IsoRel (X : Dg) (x y : X.Obj) : Prop :=
  ∃ (f : X.Hom x y) (g : X.Hom y x),
    X.Cycle 0 f ∧ X.Cycle 0 g ∧
    X.Boundary 0 (X.comp x y x f g - X.ident x) ∧
    X.Boundary 0 (X.comp y x y g f - X.ident y)

private lemma h0IsoRel_equiv (X : Dg) : Equivalence (h0IsoRel X) where
  refl x := ⟨X.ident x, X.ident x, ⟨X.id_degree x, X.id_closed x⟩, ⟨X.id_degree x, X.id_closed x⟩,
    ⟨0, by simp, by simp [X.id_comp]⟩, ⟨0, by simp, by simp [X.id_comp]⟩⟩
  symm := fun ⟨f, g, hf, hg, hfg, hgf⟩ => ⟨g, f, hg, hf, hgf, hfg⟩
  trans := fun {x y z} ⟨f₁, g₁, hf₁, hg₁, hfg₁, hgf₁⟩ ⟨f₂, g₂, hf₂, hg₂, hfg₂, hgf₂⟩ => by
    refine ⟨X.comp x y z f₁ f₂, X.comp z y x g₂ g₁, ?_, ?_, ?_, ?_⟩
    · refine ⟨by simpa using X.comp_degree x y z 0 0 f₁ f₂ hf₁.1 hf₂.1, ?_⟩
      have h := X.leibniz x y z 0 f₁ f₂ hf₂.1
      simp [hf₁.2, hf₂.2] at h; exact h
    · refine ⟨by simpa using X.comp_degree z y x 0 0 g₂ g₁ hg₂.1 hg₁.1, ?_⟩
      have h := X.leibniz z y x 0 g₂ g₁ hg₁.1
      simp [hg₁.2, hg₂.2] at h; exact h
    · have h1 : X.comp x z x (X.comp x y z f₁ f₂) (X.comp z y x g₂ g₁) - X.ident x =
          X.comp x y x (X.comp x y y f₁ (X.comp y z y f₂ g₂ - X.ident y)) g₁ +
          (X.comp x y x f₁ g₁ - X.ident x) := by
        simp only [map_sub, LinearMap.sub_apply, X.comp_id, X.assoc]
        abel
      rw [h1]
      exact boundary_add (boundary_comp_cycle (cycle_comp_boundary hf₁ hfg₂) hg₁) hfg₁
    · have h1 : X.comp z x z (X.comp z y x g₂ g₁) (X.comp x y z f₁ f₂) - X.ident z =
          X.comp z y z (X.comp z y y g₂ (X.comp y x y g₁ f₁ - X.ident y)) f₂ +
          (X.comp z y z g₂ f₂ - X.ident z) := by
        simp only [map_sub, LinearMap.sub_apply, X.comp_id, X.assoc]
        abel
      rw [h1]
      exact boundary_add (boundary_comp_cycle (cycle_comp_boundary hg₂ hgf₁) hf₂) hgf₂

private def h0Setoid (X : Dg) : Setoid X.Obj := ⟨h0IsoRel X, h0IsoRel_equiv X⟩

private def h0ClassesFunctorDg : Dg ⥤ Type where
  obj X := _root_.Quotient (h0Setoid X)
  map F := TypeCat.ofHom (_root_.Quotient.map F.obj (fun x y hxy => by
    rcases hxy with ⟨f, g, hf, hg, hfg, hgf⟩
    exact ⟨F.hom x y f, F.hom y x g, map_cycle F hf, map_cycle F hg,
      by simpa [F.map_comp, F.map_id] using map_boundary F hfg,
      by simpa [F.map_comp, F.map_id] using map_boundary F hgf⟩))
  map_id X := by
    ext q
    exact _root_.Quotient.inductionOn q fun x => rfl
  map_comp F G := by
    ext q
    exact _root_.Quotient.inductionOn q fun x => rfl

private lemma h0ClassesFunctorDg_inverts {X Y : Dg} (F : X ⟶ Y) (hF : quasiEquiv F) :
    IsIso (h0ClassesFunctorDg.map F) := by
  rw [isIso_iff_bijective]
  constructor
  · intro (q₁ : _root_.Quotient (h0Setoid X)) (q₂ : _root_.Quotient (h0Setoid X)) hq
    refine _root_.Quotient.inductionOn₂ q₁ q₂ (fun x y hxy => ?_) hq
    have hrel : h0IsoRel Y (F.obj x) (F.obj y) := _root_.Quotient.exact hxy
    rcases hrel with ⟨f', g', hf', hg', hfg', hgf'⟩
    rcases hF.2.1 x y 0 f' hf' with ⟨f, hf_cyc, hf_bdy⟩
    rcases hF.2.1 y x 0 g' hg' with ⟨g, hg_cyc, hg_bdy⟩
    apply _root_.Quotient.sound
    refine ⟨f, g, hf_cyc, hg_cyc, ?_, ?_⟩
    · apply hF.1 x x 0 (X.comp x y x f g - X.ident x)
      · refine ⟨?_, ?_⟩
        · rw [map_sub, X.id_degree]
          congr 1; simpa using X.comp_degree x y x 0 0 f g hf_cyc.1 hg_cyc.1
        · rw [map_sub, X.id_closed, sub_zero]
          have h := X.leibniz x y x 0 f g hg_cyc.1
          simp [hf_cyc.2, hg_cyc.2] at h; exact h
      · rw [map_sub, F.map_comp, F.map_id]
        have hdecomp : Y.comp (F.obj x) (F.obj y) (F.obj x) (F.hom x y f) (F.hom y x g) - Y.ident (F.obj x) =
            (Y.comp (F.obj x) (F.obj y) (F.obj x) f' g' - Y.ident (F.obj x)) +
            -(Y.comp (F.obj x) (F.obj y) (F.obj x) (f' - F.hom x y f) g') +
            -(Y.comp (F.obj x) (F.obj y) (F.obj x) (F.hom x y f) (g' - F.hom y x g)) := by
          simp only [map_sub, LinearMap.sub_apply]; abel
        rw [hdecomp]
        exact boundary_add (boundary_add hfg' (boundary_neg (boundary_comp_cycle hf_bdy hg')))
          (boundary_neg (cycle_comp_boundary (map_cycle F hf_cyc) hg_bdy))
    · apply hF.1 y y 0 (X.comp y x y g f - X.ident y)
      · refine ⟨?_, ?_⟩
        · rw [map_sub, X.id_degree]
          congr 1; simpa using X.comp_degree y x y 0 0 g f hg_cyc.1 hf_cyc.1
        · rw [map_sub, X.id_closed, sub_zero]
          have h := X.leibniz y x y 0 g f hf_cyc.1
          simp [hg_cyc.2, hf_cyc.2] at h; exact h
      · rw [map_sub, F.map_comp, F.map_id]
        have hdecomp : Y.comp (F.obj y) (F.obj x) (F.obj y) (F.hom y x g) (F.hom x y f) - Y.ident (F.obj y) =
            (Y.comp (F.obj y) (F.obj x) (F.obj y) g' f' - Y.ident (F.obj y)) +
            -(Y.comp (F.obj y) (F.obj x) (F.obj y) (g' - F.hom y x g) f') +
            -(Y.comp (F.obj y) (F.obj x) (F.obj y) (F.hom y x g) (f' - F.hom x y f)) := by
          simp only [map_sub, LinearMap.sub_apply]; abel
        rw [hdecomp]
        exact boundary_add (boundary_add hgf' (boundary_neg (boundary_comp_cycle hg_bdy hf')))
          (boundary_neg (cycle_comp_boundary (map_cycle F hg_cyc) hf_bdy))
  · intro (q : _root_.Quotient (h0Setoid Y))
    refine _root_.Quotient.inductionOn q fun y => ?_
    rcases hF.2.2 y with ⟨x, f, g, hf, hg, hfg, hgf⟩
    exact ⟨_root_.Quotient.mk _ x, _root_.Quotient.sound ⟨f, g, hf, hg, hfg, hgf⟩⟩

private noncomputable def h0ClassesFunctor : Hqe ⥤ Type :=
  Localization.Construction.lift h0ClassesFunctorDg
    (fun _ _ F hF => h0ClassesFunctorDg_inverts F hF)

private lemma not_iso_oneZ_twoZ :
    ¬ Nonempty (Q.obj oneZ ≅ Q.obj twoZ) := by
  rintro ⟨e⟩
  have he : h0ClassesFunctor.obj (Q.obj oneZ) ≅
      h0ClassesFunctor.obj (Q.obj twoZ) := h0ClassesFunctor.mapIso e
  haveI hsub : Subsingleton (h0ClassesFunctor.obj (Q.obj oneZ)) :=
    ⟨fun a b => _root_.Quotient.inductionOn₂ a b fun () () => rfl⟩
  haveI hsubB : Subsingleton (_root_.Quotient (h0Setoid twoZ)) :=
    he.toEquiv.symm.subsingleton
  have htf : (_root_.Quotient.mk (h0Setoid twoZ) false : _root_.Quotient (h0Setoid twoZ)) =
      _root_.Quotient.mk (h0Setoid twoZ) true := Subsingleton.elim _ _
  rcases _root_.Quotient.exact htf with ⟨_, _, _, _, ⟨_, _, hs_d⟩, _⟩
  change (0 : ℤ) = 0 - 1 at hs_d
  norm_num at hs_d

private lemma main_proof : type_of% @OMA.S_mo_254697.main := by
  refine ⟨not_iso_A_emptyDg, Q.obj oneZ, Q.obj twoZ,
    Q.obj emptyDg, Q.obj emptyDg,
    isRHom_emptyDg_of_no_zeroObj oneZ not_hasZeroObj_oneZ,
    isRHom_emptyDg_of_no_zeroObj twoZ not_hasZeroObj_twoZ,
    ⟨Iso.refl _⟩, not_iso_oneZ_twoZ⟩

end OMA.P_mo_254697

theorem OMA.solution : type_of% @OMA.S_mo_254697.main :=
  OMA.P_mo_254697.main_proof
