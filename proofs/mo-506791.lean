import OMAStatements.S_mo_506791
import Mathlib

namespace W236_506791
open CategoryTheory CategoryTheory.Limits OMA.S_mo_506791

def fn {X Y : Family.{u}} (f : X ⟶ Y) : X.index → Y.index := FamilyMap.toFun f

lemma lab {X Y : Family.{u}} (f : X ⟶ Y) (i : X.index) : Y.label (fn f i) ≤ X.label i :=
  FamilyMap.label_le f i

def mkHom {X Y : Family.{u}} (g : X.index → Y.index) (h : ∀ i, Y.label (g i) ≤ X.label i) :
    X ⟶ Y := (⟨g, h⟩ : FamilyMap X Y)

@[simp] lemma fn_mkHom {X Y : Family.{u}} (g : X.index → Y.index)
    (h : ∀ i, Y.label (g i) ≤ X.label i) : fn (mkHom g h) = g := rfl

lemma fn_comp {X Y Z : Family.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) : fn (f ≫ g) = fn g ∘ fn f := rfl

lemma fn_id (X : Family.{u}) : fn (𝟙 X) = id := rfl

lemma hom_ext' {X Y : Family.{u}} {f g : X ⟶ Y} (h : fn f = fn g) : f = g := by
  change FamilyMap X Y at f g
  cases f; cases g; cases h; rfl

lemma iso_label {X Y : Family.{u}} (e : X ≅ Y) (i : X.index) :
    Y.label (fn e.hom i) = X.label i := by
  have h1 := lab e.hom i
  have h2 := lab e.inv (fn e.hom i)
  have h3 : fn e.inv (fn e.hom i) = i := by
    have := congrArg fn e.hom_inv_id
    exact congrFun this i
  rw [h3] at h2
  omega

lemma iso_bij {X Y : Family.{u}} (e : X ≅ Y) : Function.Bijective (fn e.hom) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨fn e.inv, ?_, ?_⟩
  · intro i; exact congrFun (congrArg fn e.hom_inv_id) i
  · intro i; exact congrFun (congrArg fn e.inv_hom_id) i

def sig {J : Type u} (X : Discrete J ⥤ Family.{u}) : Family.{u} :=
  ⟨Σ j : J, (X.obj ⟨j⟩).index, fun p => (X.obj ⟨p.1⟩).label p.2⟩

def sigCocone {J : Type u} (X : Discrete J ⥤ Family.{u}) : Cocone X where
  pt := sig X
  ι := { app := fun j => mkHom (X := X.obj j) (Y := sig X) (fun i => ⟨j.as, i⟩) (fun _ => le_rfl)
         naturality := by
           rintro ⟨j⟩ ⟨j'⟩ ⟨⟨h⟩⟩
           simp only at h
           subst h
           simp }

def sigIsColimit {J : Type u} (X : Discrete J ⥤ Family.{u}) : IsColimit (sigCocone X) where
  desc s := mkHom (X := sig X) (fun p => fn (s.ι.app ⟨p.1⟩) p.2) (fun p => lab (s.ι.app ⟨p.1⟩) p.2)
  fac s j := by
    apply hom_ext'; rfl
  uniq s m hm := by
    apply hom_ext'
    funext p
    have := congrArg fn (hm ⟨p.1⟩)
    exact congrFun this p.2

lemma part1 : HasCoproducts.{u} Family.{u} :=
  fun J => ⟨fun X => ⟨⟨⟨sigCocone X, sigIsColimit X⟩⟩⟩⟩

lemma part2 : steps.{u}.ContainsIdentities :=
  ⟨fun X => ⟨Function.bijective_id, fun i => by
    change X.label i ≤ X.label i + 1; omega⟩⟩

lemma part3 : steps.{u}.IsStableUnderCoproducts.{u} := by
  refine ⟨fun J => ⟨?_⟩⟩
  intro X₁ X₂ c₁ c₂ h₁ h₂ f hf φ hφ
  let e₁ := h₁.coconePointUniqueUpToIso (sigIsColimit X₁)
  let e₂ := h₂.coconePointUniqueUpToIso (sigIsColimit X₂)
  let ψ := e₁.inv ≫ φ ≫ e₂.hom
  have hψ : ∀ (j : J) (i : (X₁.obj ⟨j⟩).index), fn ψ ⟨j, i⟩ = ⟨j, fn (f.app ⟨j⟩) i⟩ := by
    intro j i
    have : (sigCocone X₁).ι.app ⟨j⟩ ≫ ψ = f.app ⟨j⟩ ≫ (sigCocone X₂).ι.app ⟨j⟩ := by
      simp only [ψ, e₁, e₂]
      rw [IsColimit.comp_coconePointUniqueUpToIso_inv_assoc, reassoc_of% (hφ ⟨j⟩)]
      rw [IsColimit.comp_coconePointUniqueUpToIso_hom]
    exact congrFun (congrArg fn this) i
  have hφeq : fn φ = fn e₂.inv ∘ fn ψ ∘ fn e₁.hom := by
    simp only [ψ, ← fn_comp]
    congr 1
    simp
  have hψb : Function.Bijective (fn ψ) := by
    constructor
    · rintro ⟨j, i⟩ ⟨j', i'⟩ h
      rw [hψ, hψ] at h
      obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.mp h
      have := (hf ⟨j⟩).1.1 (eq_of_heq h')
      subst this; rfl
    · rintro ⟨j, y⟩
      obtain ⟨i, rfl⟩ := (hf ⟨j⟩).1.2 y
      exact ⟨⟨j, i⟩, hψ j i⟩
  constructor
  · change Function.Bijective (fn φ)
    rw [hφeq]
    exact (iso_bij e₂.symm).comp (hψb.comp (iso_bij e₁))
  · intro x
    change _ ≤ c₂.pt.label (fn φ x) + 1
    rw [hφeq]
    have a1 := iso_label e₁ x
    have a2 := iso_label e₂.symm (fn ψ (fn e₁.hom x))
    simp only [Iso.symm_hom] at a2
    simp only [Function.comp_apply]
    rw [a2, ← a1]
    generalize fn e₁.hom x = p
    obtain ⟨j, i⟩ := p
    rw [hψ]
    exact (hf ⟨j⟩).2 i



/-- identity on indices, lowering labels. -/
def sMap (Y : Family.{u}) (l : Y.index → ℤ) (h1 : ∀ i, l i ≤ Y.label i) :
    Y ⟶ (⟨Y.index, l⟩ : Family.{u}) :=
  mkHom (X := Y) (Y := ⟨Y.index, l⟩) id h1

lemma isIso_Q_s (B : ℕ) : ∀ (Y : Family.{u}) (l : Y.index → ℤ) (h1 : ∀ i, l i ≤ Y.label i)
    (_ : ∀ i, Y.label i ≤ l i + B), IsIso (steps.{u}.Q.map (sMap Y l h1)) := by
  induction B with
  | zero =>
    intro Y l h1 h2
    apply MorphismProperty.Q_inverts
    refine ⟨Function.bijective_id, fun i => ?_⟩
    have := h2 i
    change Y.label i ≤ l i + 1
    push_cast at this; omega
  | succ B ih =>
    intro Y l h1 h2
    let m : Y.index → ℤ := fun i => max (l i) (Y.label i - B)
    have hm1 : ∀ i, m i ≤ Y.label i := fun i => max_le (h1 i) (by omega)
    have hm2 : ∀ i, Y.label i ≤ m i + B := fun i => by
      have : Y.label i - B ≤ m i := le_max_right (l i) (Y.label i - B)
      omega
    have hlm : ∀ i, l i ≤ m i := fun i => le_max_left _ _
    have hstep : steps.{u} (sMap (⟨Y.index, m⟩ : Family.{u}) l hlm) := by
      refine ⟨Function.bijective_id, fun i => ?_⟩
      change m i ≤ l i + 1
      have := h2 i; push_cast at this
      exact max_le (by omega) (by omega)
    have hcomp : sMap Y l h1 = sMap Y m hm1 ≫ sMap (⟨Y.index, m⟩ : Family.{u}) l hlm :=
      hom_ext' (funext fun _ => rfl)
    rw [hcomp, Functor.map_comp]
    haveI := ih Y m hm1 hm2
    haveI := MorphismProperty.Q_inverts _ _ hstep
    infer_instance

/-- the formal inverse. -/
noncomputable def sInv (Y : Family.{u}) (l : Y.index → ℤ) (h1 : ∀ i, l i ≤ Y.label i)
    (h2 : ∃ B : ℕ, ∀ i, Y.label i ≤ l i + B) :
    steps.{u}.Q.obj (⟨Y.index, l⟩ : Family.{u}) ⟶ steps.{u}.Q.obj Y :=
  @inv _ _ _ _ (steps.{u}.Q.map (sMap Y l h1)) (isIso_Q_s h2.choose Y l h1 h2.choose_spec)

lemma sInv_spec (Y : Family.{u}) (l : Y.index → ℤ) (h1 : ∀ i, l i ≤ Y.label i)
    (h2 : ∃ B : ℕ, ∀ i, Y.label i ≤ l i + B) :
    steps.{u}.Q.map (sMap Y l h1) ≫ sInv Y l h1 h2 = 𝟙 _ ∧ sInv Y l h1 h2 ≫ steps.{u}.Q.map (sMap Y l h1) = 𝟙 _ := by
  haveI := isIso_Q_s h2.choose Y l h1 h2.choose_spec
  exact ⟨IsIso.hom_inv_id _, IsIso.inv_hom_id _⟩

def fam (X : steps.{u}.Localization) : Family.{u} := X.as.obj

def P : MorphismProperty steps.{u}.Localization := fun X Y a =>
  ∃ (l : (fam Y).index → ℤ) (h1 : ∀ i, l i ≤ (fam Y).label i)
    (h2 : ∃ B : ℕ, ∀ i, (fam Y).label i ≤ l i + B) (f : fam X ⟶ (⟨(fam Y).index, l⟩ : Family.{u})),
    a = steps.{u}.Q.map f ≫ sInv (fam Y) l h1 h2

lemma P_comp : P.{u}.IsStableUnderComposition := by
  constructor
  rintro X Y Z a b ⟨l, h1, h2, f, rfl⟩ ⟨m, k1, k2, g, rfl⟩
  obtain ⟨B, hB⟩ := h2
  obtain ⟨C, hC⟩ := k2
  let Zt : Family.{u} := ⟨(fam Z).index, fun z => m z - B⟩
  let g' : (⟨(fam Y).index, l⟩ : Family.{u}) ⟶ Zt := mkHom (X := ⟨(fam Y).index, l⟩) (Y := Zt)
    (fun y => @fn (fam Y) ⟨(fam Z).index, m⟩ g y) (fun y => by
      have : m (@fn (fam Y) ⟨(fam Z).index, m⟩ g y) ≤ _ := lab g y
      have := hB y
      change m (@fn (fam Y) ⟨(fam Z).index, m⟩ g y) - B ≤ l y; omega)
  have hm' : ∀ z, m z - B ≤ m z := fun z => by omega
  let t : (⟨(fam Z).index, m⟩ : Family.{u}) ⟶ Zt := sMap ⟨(fam Z).index, m⟩ (fun z => m z - B) hm'
  have ht : ∀ z, (fam Z).label z ≤ m z - B + ((C + B : ℕ) : ℤ) := fun z => by
    have := hC z; push_cast; omega
  have hsq : sMap (fam Y) l h1 ≫ g' = g ≫ t := hom_ext' (funext fun _ => rfl)
  have hst : sMap (fam Z) m k1 ≫ t = sMap (fam Z) (fun z => m z - B) (fun z => (hm' z).trans (k1 z)) :=
    hom_ext' (funext fun _ => rfl)
  have eB := sInv_spec (fam Y) l h1 ⟨B, hB⟩
  have eC := sInv_spec (fam Z) m k1 ⟨C, hC⟩
  have eT := sInv_spec (fam Z) (fun z => m z - B) (fun z => (hm' z).trans (k1 z)) ⟨C + B, ht⟩
  refine ⟨fun z => m z - B, fun z => (hm' z).trans (k1 z), ⟨C + B, ht⟩, f ≫ g', ?_⟩
  have hQsq := congrArg steps.{u}.Q.map hsq
  rw [Functor.map_comp, Functor.map_comp] at hQsq
  have hQst := congrArg steps.{u}.Q.map hst
  rw [Functor.map_comp] at hQst
  have k1' : sInv (fam Z) m k1 ⟨C, hC⟩ = steps.{u}.Q.map t ≫
      sInv (fam Z) (fun z => m z - B) (fun z => (hm' z).trans (k1 z)) ⟨C + B, ht⟩ := by
    calc sInv (fam Z) m k1 ⟨C, hC⟩ = sInv (fam Z) m k1 ⟨C, hC⟩ ≫
          (steps.{u}.Q.map (sMap (fam Z) (fun z => m z - B) (fun z => (hm' z).trans (k1 z))) ≫
          sInv (fam Z) (fun z => m z - B) (fun z => (hm' z).trans (k1 z)) ⟨C + B, ht⟩) := by
            rw [eT.1, Category.comp_id]
      _ = sInv (fam Z) m k1 ⟨C, hC⟩ ≫ steps.{u}.Q.map (sMap (fam Z) m k1) ≫ steps.{u}.Q.map t ≫
          sInv (fam Z) (fun z => m z - B) (fun z => (hm' z).trans (k1 z)) ⟨C + B, ht⟩ := by
            rw [← hQst]; simp only [Category.assoc]
      _ = _ := by rw [← Category.assoc (sInv (fam Z) m k1 ⟨C, hC⟩), eC.2, Category.id_comp]
  have k2 : sInv (fam Y) l h1 ⟨B, hB⟩ ≫ steps.{u}.Q.map g ≫ sInv (fam Z) m k1 ⟨C, hC⟩ =
      steps.{u}.Q.map g' ≫
      sInv (fam Z) (fun z => m z - B) (fun z => (hm' z).trans (k1 z)) ⟨C + B, ht⟩ := by
    rw [k1', ← Category.assoc (steps.{u}.Q.map g), ← hQsq]
    simp only [Category.assoc]
    rw [← Category.assoc (sInv (fam Y) l h1 ⟨B, hB⟩), eB.2, Category.id_comp]
  rw [Functor.map_comp]
  exact (Category.assoc _ _ _).trans ((congrArg (steps.{u}.Q.map f ≫ ·) k2).trans
    (Category.assoc _ _ _).symm)


lemma P_top : P.{u} = ⊤ := by
  haveI := P_comp.{u}
  apply Localization.Construction.morphismProperty_eq_top
  · intro X Y f
    have e := sInv_spec Y Y.label (fun _ => le_rfl) ⟨0, fun i => le_add_of_nonneg_right (Int.natCast_nonneg 0)⟩
    have hid : sMap Y Y.label (fun _ => le_rfl) = 𝟙 Y := hom_ext' (funext fun _ => rfl)
    refine ⟨Y.label, fun _ => le_rfl, ⟨0, fun i => le_add_of_nonneg_right (Int.natCast_nonneg 0)⟩, f, ?_⟩
    have h0 : sInv Y Y.label (fun _ => le_rfl) ⟨0, fun i => le_add_of_nonneg_right (Int.natCast_nonneg 0)⟩ = 𝟙 _ := by
      have := e.1
      rw [hid, CategoryTheory.Functor.map_id, Category.id_comp] at this
      exact this
    exact ((congrArg (steps.{u}.Q.map f ≫ ·) h0).trans (Category.comp_id _)).symm
  · intro X Y w hw
    let eq := Equiv.ofBijective _ hw.1
    have h1 : ∀ i, X.label i - 1 ≤ X.label i := fun i => by omega
    have h2 : ∃ B : ℕ, ∀ i, X.label i ≤ X.label i - 1 + B := ⟨1, fun i => by push_cast; omega⟩
    let w' : Y ⟶ (⟨X.index, fun i => X.label i - 1⟩ : Family.{u}) :=
      mkHom (X := Y) (Y := ⟨X.index, fun i => X.label i - 1⟩) (fun y => eq.symm y) (fun y => by
        have := hw.2 (eq.symm y)
        have e2 : fn w (eq.symm y) = y := eq.apply_symm_apply y
        change X.label (eq.symm y) ≤ Y.label (fn w (eq.symm y)) + 1 at this
        rw [e2] at this
        change X.label (eq.symm y) - 1 ≤ Y.label y
        omega)
    have hww : w ≫ w' = sMap X (fun i => X.label i - 1) h1 :=
      hom_ext' (funext fun i => eq.symm_apply_apply i)
    have e := sInv_spec X (fun i => X.label i - 1) h1 h2
    refine ⟨fun i => X.label i - 1, h1, h2, w', ?_⟩
    apply Iso.inv_ext
    change steps.{u}.Q.map w ≫ _ = _
    refine (Category.assoc _ _ _).symm.trans ?_
    exact (congrArg (· ≫ sInv X (fun i => X.label i - 1) h1 h2)
      ((steps.{u}.Q.map_comp w w').symm.trans (congrArg steps.{u}.Q.map hww))).trans e.1

lemma part4 : LocallySmall.{u} steps.{u}.Localization := by
  refine ⟨fun X Y => ?_⟩
  let D := Σ (l : (fam Y).index → ℤ), PLift (∀ i, l i ≤ (fam Y).label i) ×
    PLift (∃ B : ℕ, ∀ i, (fam Y).label i ≤ l i + B) ×
    (fam X ⟶ (⟨(fam Y).index, l⟩ : Family.{u}))
  let F : D → (X ⟶ Y) := fun d =>
    steps.{u}.Q.map d.2.2.2 ≫ sInv (fam Y) d.1 d.2.1.down d.2.2.1.down
  refine small_of_surjective (f := F) ?_
  intro a
  have : P.{u} a := by rw [P_top]; trivial
  obtain ⟨l, h1, h2, f, hf⟩ := this
  exact ⟨⟨l, ⟨h1⟩, ⟨h2⟩, f⟩, hf.symm⟩


structure LC where
  fam : Family.{u}

instance : Category.{u} LC.{u} where
  Hom X Y := {g : X.fam.index → Y.fam.index // ∃ B : ℕ, ∀ i, Y.fam.label (g i) ≤ X.fam.label i + B}
  id X := ⟨id, 0, fun i => le_add_of_nonneg_right (Int.natCast_nonneg 0)⟩
  comp f g := ⟨g.1 ∘ f.1, by
    obtain ⟨B, hB⟩ := f.2
    obtain ⟨C, hC⟩ := g.2
    exact ⟨B + C, fun i => by
      have := hC (f.1 i); have := hB i
      simp only [Function.comp_apply]; push_cast; omega⟩⟩
  id_comp f := Subtype.ext rfl
  comp_id f := Subtype.ext rfl
  assoc f g h := Subtype.ext rfl

def Φ : Family.{u} ⥤ LC.{u} where
  obj X := ⟨X⟩
  map f := ⟨fn f, 0, fun i => by have := lab f i; push_cast; omega⟩
  map_id _ := Subtype.ext rfl
  map_comp _ _ := Subtype.ext rfl

lemma hΦ : steps.{u}.IsInvertedBy Φ.{u} := by
  intro X Y w hw
  let eq := Equiv.ofBijective _ hw.1
  refine ⟨⟨⟨fun y => eq.symm y, 1, fun y => ?_⟩, ?_, ?_⟩⟩
  · have := hw.2 (eq.symm y)
    have e2 : fn w (eq.symm y) = y := eq.apply_symm_apply y
    change X.label (eq.symm y) ≤ Y.label (fn w (eq.symm y)) + 1 at this
    rw [e2] at this
    change X.label (eq.symm y) ≤ Y.label y + ((1 : ℕ) : ℤ)
    push_cast; exact this
  · exact Subtype.ext (funext fun i => eq.symm_apply_apply i)
  · exact Subtype.ext (funext fun i => eq.apply_symm_apply i)

def pt (a : ℤ) : Family.{u} := ⟨PUnit, fun _ => a⟩

lemma part5 : ¬ PreservesColimitsOfShape (Discrete (ULift.{u} ℕ)) steps.{u}.Q := by
  intro hpres
  let D : Discrete (ULift.{u} ℕ) ⥤ Family.{u} := Discrete.functor (fun n => pt.{u} (-(n.down : ℤ)))
  haveI : HasColimitsOfShape (Discrete (ULift.{u} ℕ)) Family.{u} := part1.{u} (ULift.{u} ℕ)
  let c := colimit.cocone D
  have hc : IsColimit (steps.{u}.Q.mapCocone c) :=
    isColimitOfPreserves steps.{u}.Q (colimit.isColimit D)
  let legs : ∀ n : ULift.{u} ℕ, steps.{u}.Q.obj (pt.{u} (-(n.down : ℤ))) ⟶ steps.{u}.Q.obj (pt.{u} 0) :=
    fun n => sInv (pt.{u} 0) (fun _ => -(n.down : ℤ)) (fun _ => by change _ ≤ (0 : ℤ); omega)
      ⟨n.down, fun _ => by change (0 : ℤ) ≤ _; omega⟩
  let s : Cocone (D ⋙ steps.{u}.Q) := ⟨steps.{u}.Q.obj (pt.{u} 0), Discrete.natTrans (fun n => legs n.as)⟩
  let φ := hc.desc s
  let G := Localization.Construction.lift Φ.{u} hΦ.{u}
  have hfac : steps.{u}.Q ⋙ G = Φ := Localization.Construction.fac Φ.{u} hΦ.{u}
  let χ : Φ.obj c.pt ⟶ Φ.obj (pt.{u} 0) := eqToHom (Functor.congr_obj hfac c.pt).symm ≫ G.map φ ≫
    eqToHom (Functor.congr_obj hfac (pt.{u} 0))
  obtain ⟨B, hB⟩ := χ.2
  have h1 := hB (fn (c.ι.app ⟨⟨B + 1⟩⟩) PUnit.unit)
  have h2 := lab (c.ι.app ⟨⟨B + 1⟩⟩) PUnit.unit
  change (0 : ℤ) ≤ _ at h1
  change c.pt.label (fn (c.ι.app ⟨⟨B + 1⟩⟩) PUnit.unit) ≤ -(((B + 1 : ℕ)) : ℤ) at h2
  change (0 : ℤ) ≤ c.pt.label (fn (c.ι.app ⟨⟨B + 1⟩⟩) PUnit.unit) + B at h1
  push_cast at h2
  omega

end W236_506791

theorem OMA.solution : type_of% @OMA.S_mo_506791.main :=
  ⟨W236_506791.part1, W236_506791.part2, W236_506791.part3, W236_506791.part4,
    W236_506791.part5⟩
