import OMAStatements.S_mo_467924
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_467924.Pf
open OMA.S_mo_467924

theorem fstEq {C D : SmallCat} {X Y : (prodCat C D).Obj} (e : X = Y) :
    (@eqToHom (prodCat C D) X Y e).1 = eqToHom (congrArg Prod.fst e) := by cases e; rfl

theorem sndEq {C D : SmallCat} {X Y : (prodCat C D).Obj} (e : X = Y) :
    (@eqToHom (prodCat C D) X Y e).2 = eqToHom (congrArg Prod.snd e) := by cases e; rfl

def toLax {C : SmallCat} (D : DuoidalStr C) : MonoidInLaxMonCat C where
  diam := D.diam
  star := D.star
  starLax := {
    mu := fun X Y => D.zeta X.1 X.2 Y.1 Y.2
    eps := D.deltaI
    mu_nat := fun f g => D.zeta_nat f.1 f.2 g.1 g.2
    mu_assoc := fun X Y Z => by
      have := D.zeta_assoc_diam X.1 X.2 Y.1 Y.2 Z.1 Z.2
      dsimp only [StrictMonStr.tenFunctor]
      rw [fstEq, sndEq]; exact this
    mu_unit_left := fun X => by
      have := D.zeta_unit_diam_left X.1 X.2
      dsimp only [StrictMonStr.tenFunctor]
      rw [fstEq, sndEq]; exact this
    mu_unit_right := fun X => by
      have := D.zeta_unit_diam_right X.1 X.2
      dsimp only [StrictMonStr.tenFunctor]
      rw [fstEq, sndEq]; exact this }
  jLax := {
    mu := fun _ _ => D.muJ
    eps := D.iota
    mu_nat := fun _ _ => by
      show C.comp (C.id _) D.muJ = C.comp D.muJ (D.diam.tenMap (C.id _) (C.id _))
      rw [C.id_comp, D.diam.ten_id, C.comp_id]
    mu_assoc := fun _ _ _ => by
      show C.comp (C.id _) _ = _
      rw [C.id_comp]; exact D.muJ_assoc
    mu_unit_left := fun _ => by
      show C.comp (C.id _) _ = _
      rw [C.id_comp]; exact D.muJ_unit_left
    mu_unit_right := fun _ => by
      show C.comp (C.id _) _ = _
      rw [C.id_comp]; exact D.muJ_unit_right }
  assoc_mu := D.zeta_assoc_star
  assoc_eps := D.deltaI_coassoc
  unit_left_mu := D.zeta_unit_star_left
  unit_left_eps := D.deltaI_counit_left
  unit_right_mu := D.zeta_unit_star_right
  unit_right_eps := D.deltaI_counit_right

def ofLax {C : SmallCat} (M : MonoidInLaxMonCat C) : DuoidalStr C where
  diam := M.diam
  star := M.star
  zeta := fun A B D E => M.starLax.mu (A, B) (D, E)
  deltaI := M.starLax.eps
  muJ := M.jLax.mu PUnit.unit PUnit.unit
  iota := M.jLax.eps
  zeta_nat := fun {A B D E A' B' D' E'} f g h k =>
    M.starLax.mu_nat (X := (A, B)) (Y := (D, E)) (X' := (A', B')) (Y' := (D', E')) (f, g) (h, k)
  zeta_assoc_diam := fun A B D E F G => by
    have := M.starLax.mu_assoc (A, B) (D, E) (F, G)
    dsimp only [StrictMonStr.tenFunctor] at this
    rw [fstEq, sndEq] at this; exact this
  zeta_assoc_star := M.assoc_mu
  zeta_unit_diam_left := fun A B => by
    have := M.starLax.mu_unit_left (A, B)
    dsimp only [StrictMonStr.tenFunctor] at this
    rw [fstEq, sndEq] at this; exact this
  zeta_unit_diam_right := fun A B => by
    have := M.starLax.mu_unit_right (A, B)
    dsimp only [StrictMonStr.tenFunctor] at this
    rw [fstEq, sndEq] at this; exact this
  zeta_unit_star_left := M.unit_left_mu
  zeta_unit_star_right := M.unit_right_mu
  muJ_assoc := by
    have := M.jLax.mu_assoc PUnit.unit PUnit.unit PUnit.unit
    change C.comp (C.id _) _ = _ at this
    rw [C.id_comp] at this; exact this
  muJ_unit_left := by
    have := M.jLax.mu_unit_left PUnit.unit
    change C.comp (C.id _) _ = _ at this
    rw [C.id_comp] at this; exact this
  muJ_unit_right := by
    have := M.jLax.mu_unit_right PUnit.unit
    change C.comp (C.id _) _ = _ at this
    rw [C.id_comp] at this; exact this
  deltaI_coassoc := M.assoc_eps
  deltaI_counit_left := M.unit_left_eps
  deltaI_counit_right := M.unit_right_eps

def bijLax (C : SmallCat) : Bijection (DuoidalStr C) (MonoidInLaxMonCat C) where
  toFun := toLax
  invFun := ofLax
  left_inv := fun D => by cases D; rfl
  right_inv := fun M => by cases M; rfl

def toOplax {C : SmallCat} (D : DuoidalStr C) : MonoidInOplaxMonCat C where
  diam := D.diam
  star := D.star
  diamOplax := {
    delta := fun X Y => D.zeta X.1 Y.1 X.2 Y.2
    eta := D.muJ
    delta_nat := fun f g => D.zeta_nat f.1 g.1 f.2 g.2
    delta_coassoc := fun X Y Z => by
      have := D.zeta_assoc_star X.1 Y.1 Z.1 X.2 Y.2 Z.2
      dsimp only [StrictMonStr.tenFunctor]
      rw [fstEq, sndEq]; exact this
    delta_counit_left := fun X => by
      have := D.zeta_unit_star_left X.1 X.2
      dsimp only [StrictMonStr.tenFunctor]
      rw [fstEq, sndEq]; exact this
    delta_counit_right := fun X => by
      have := D.zeta_unit_star_right X.1 X.2
      dsimp only [StrictMonStr.tenFunctor]
      rw [fstEq, sndEq]; exact this }
  iOplax := {
    delta := fun _ _ => D.deltaI
    eta := D.iota
    delta_nat := fun _ _ => by
      show C.comp (D.star.tenMap (C.id _) (C.id _)) D.deltaI = C.comp D.deltaI (C.id _)
      rw [D.star.ten_id, C.id_comp, C.comp_id]
    delta_coassoc := fun _ _ _ => by
      exact D.deltaI_coassoc.trans (congrArg _ (C.comp_id _).symm)
    delta_counit_left := fun _ => D.deltaI_counit_left
    delta_counit_right := fun _ => D.deltaI_counit_right }
  assoc_delta := D.zeta_assoc_diam
  assoc_eta := D.muJ_assoc
  unit_left_delta := D.zeta_unit_diam_left
  unit_left_eta := D.muJ_unit_left
  unit_right_delta := D.zeta_unit_diam_right
  unit_right_eta := D.muJ_unit_right

def ofOplax {C : SmallCat} (M : MonoidInOplaxMonCat C) : DuoidalStr C where
  diam := M.diam
  star := M.star
  zeta := fun A B D E => M.diamOplax.delta (A, D) (B, E)
  deltaI := M.iOplax.delta PUnit.unit PUnit.unit
  muJ := M.diamOplax.eta
  iota := M.iOplax.eta
  zeta_nat := fun {A B D E A' B' D' E'} f g h k =>
    M.diamOplax.delta_nat (X := (A, D)) (Y := (B, E)) (X' := (A', D')) (Y' := (B', E')) (f, h) (g, k)
  zeta_assoc_diam := M.assoc_delta
  zeta_assoc_star := fun A B D A' B' D' => by
    have := M.diamOplax.delta_coassoc (A, A') (B, B') (D, D')
    dsimp only [StrictMonStr.tenFunctor] at this
    rw [fstEq, sndEq] at this; exact this
  zeta_unit_diam_left := M.unit_left_delta
  zeta_unit_diam_right := M.unit_right_delta
  zeta_unit_star_left := fun A B => by
    have := M.diamOplax.delta_counit_left (A, B)
    dsimp only [StrictMonStr.tenFunctor] at this
    rw [fstEq, sndEq] at this; exact this
  zeta_unit_star_right := fun A B => by
    have := M.diamOplax.delta_counit_right (A, B)
    dsimp only [StrictMonStr.tenFunctor] at this
    rw [fstEq, sndEq] at this; exact this
  muJ_assoc := M.assoc_eta
  muJ_unit_left := M.unit_left_eta
  muJ_unit_right := M.unit_right_eta
  deltaI_coassoc := by
    have := M.iOplax.delta_coassoc PUnit.unit PUnit.unit PUnit.unit
    change _ = C.comp _ (C.comp _ (C.id _)) at this
    rw [C.comp_id] at this; exact this
  deltaI_counit_left := M.iOplax.delta_counit_left PUnit.unit
  deltaI_counit_right := M.iOplax.delta_counit_right PUnit.unit

def bijOplax (C : SmallCat) : Bijection (DuoidalStr C) (MonoidInOplaxMonCat C) where
  toFun := toOplax
  invFun := ofOplax
  left_inv := fun D => by cases D; rfl
  right_inv := fun M => by cases M; rfl

/-! ## Bool example -/

def orMon : StrictMonStr boolCat where
  tenObj := or
  tenMap := fun {A B A' B'} f g => ⟨by
    rcases f with ⟨hf⟩; rcases g with ⟨hg⟩
    cases A <;> cases A' <;> cases B <;> cases B' <;> simp_all⟩
  unit := false
  ten_id := fun _ _ => rfl
  ten_comp := fun _ _ _ _ => rfl
  assoc_obj := fun a b c => Bool.or_assoc a b c
  unit_left_obj := fun a => Bool.false_or a
  unit_right_obj := fun a => Bool.or_false a
  assoc_map := fun _ _ _ => rfl
  unit_left_map := fun _ => rfl
  unit_right_map := fun _ => rfl

def andMon : StrictMonStr boolCat where
  tenObj := and
  tenMap := fun {A B A' B'} f g => ⟨by
    rcases f with ⟨hf⟩; rcases g with ⟨hg⟩
    cases A <;> cases A' <;> cases B <;> cases B' <;> simp_all⟩
  unit := true
  ten_id := fun _ _ => rfl
  ten_comp := fun _ _ _ _ => rfl
  assoc_obj := fun a b c => Bool.and_assoc a b c
  unit_left_obj := fun a => Bool.true_and a
  unit_right_obj := fun a => Bool.and_true a
  assoc_map := fun _ _ _ => rfl
  unit_left_map := fun _ => rfl
  unit_right_map := fun _ => rfl

def boolDuo : DuoidalStr boolCat where
  diam := orMon
  star := andMon
  zeta := fun a b c d => ⟨(by cases a <;> cases b <;> cases c <;> cases d <;> decide :
    (a && b || c && d) = false ∨ ((a || c) && (b || d)) = true)⟩
  deltaI := ⟨Or.inl rfl⟩
  muJ := ⟨Or.inr rfl⟩
  iota := ⟨Or.inl rfl⟩
  zeta_nat := fun _ _ _ _ => rfl
  zeta_assoc_diam := fun _ _ _ _ _ _ => rfl
  zeta_assoc_star := fun _ _ _ _ _ _ => rfl
  zeta_unit_diam_left := fun _ _ => rfl
  zeta_unit_diam_right := fun _ _ => rfl
  zeta_unit_star_left := fun _ _ => rfl
  zeta_unit_star_right := fun _ _ => rfl
  muJ_assoc := rfl
  muJ_unit_left := rfl
  muJ_unit_right := rfl
  deltaI_coassoc := rfl
  deltaI_counit_left := rfl
  deltaI_counit_right := rfl

theorem partBool : ∃ D : DuoidalStr boolCat,
      D.diam.tenObj = or ∧ D.star.tenObj = and ∧
      D.diam.unit ≠ D.star.unit ∧
      (¬ ∃ inv : boolCat.Hom
          (D.star.tenObj (D.diam.tenObj false true) (D.diam.tenObj true false))
          (D.diam.tenObj (D.star.tenObj false true) (D.star.tenObj true false)),
        boolCat.comp (D.zeta false true true false) inv =
          boolCat.id (D.star.tenObj (D.diam.tenObj false true) (D.diam.tenObj true false))) ∧
      (¬ ∃ ζ_rev : (a b c d : Bool) →
          boolCat.Hom (and (or a b) (or c d)) (or (and a c) (and b d)), True) := by
  refine ⟨boolDuo, rfl, rfl, Bool.false_ne_true, ?_, ?_⟩
  · rintro ⟨⟨h⟩, -⟩
    change true = false ∨ false = true at h
    rcases h with h | h <;> exact Bool.noConfusion h
  · rintro ⟨ζ, -⟩
    have h := (ζ false true true false).down
    change true = false ∨ false = true at h
    rcases h with h | h <;> exact Bool.noConfusion h

/-! ## Linearity -/

theorem partLin :
    (DuoidTerm.diam (.star (.var (0 : Fin 4)) (.var 1)) (.star (.var 2) (.var 3))).IsLinear ∧
     (DuoidTerm.star (.diam (.var (0 : Fin 4)) (.var 2)) (.diam (.var 1) (.var 3))).IsLinear ∧
     (DuoidTerm.unitD : DuoidTerm 0).IsLinear ∧
     (DuoidTerm.star .unitD .unitD : DuoidTerm 0).IsLinear ∧
     (DuoidTerm.diam .unitS .unitS : DuoidTerm 0).IsLinear ∧
     (DuoidTerm.unitS : DuoidTerm 0).IsLinear := by
  refine ⟨?_, ?_, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

/-! ## Strict collapse -/

theorem partStrict {C : SmallCat} (D : DuoidalStr C) (h : IsStrictDuoidal D) :
    (∀ A B, D.diam.tenObj A B = D.star.tenObj A B) ∧
    (∀ A B, D.diam.tenObj A B = D.diam.tenObj B A) := by
  have e1 : ∀ A B, D.diam.tenObj A B = D.star.tenObj A B := by
    intro A B
    have := h.zeta_obj A D.star.unit D.star.unit B
    rw [D.star.unit_right_obj, D.star.unit_left_obj, ← h.unit_eq, D.diam.unit_right_obj,
      D.diam.unit_left_obj] at this
    exact this
  refine ⟨e1, fun A B => ?_⟩
  have := h.zeta_obj D.star.unit A B D.star.unit
  rw [D.star.unit_right_obj, D.star.unit_left_obj, ← h.unit_eq, D.diam.unit_right_obj,
    D.diam.unit_left_obj] at this
  rw [this, e1]


/-! ## Category bridge -/

instance catOf (C : SmallCat) : CategoryTheory.Category C.Obj where
  Hom := C.Hom
  id := C.id
  comp f g := C.comp g f
  id_comp f := C.comp_id f
  comp_id f := C.id_comp f
  assoc f g h := C.comp_assoc h g f

open scoped CategoryTheory

theorem compE {C : SmallCat} {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y) :
    C.comp g f = (f ≫ g : X ⟶ Z) := rfl

theorem idE {C : SmallCat} (X : C.Obj) : C.id X = (𝟙 X : X ⟶ X) := rfl

theorem eqE {C : SmallCat} {X Y : C.Obj} (h : X = Y) :
    OMA.S_mo_467924.eqToHom h = (CategoryTheory.eqToHom h : X ⟶ Y) := by
  cases h; rfl

theorem tenC {C : SmallCat} (M : StrictMonStr C) {A B A' B' A'' B'' : C.Obj}
    (f : A ⟶ A') (f' : A' ⟶ A'') (g : B ⟶ B') (g' : B' ⟶ B'') :
    M.tenMap (f ≫ f') (g ≫ g') =
      (M.tenMap f g ≫ M.tenMap f' g' : M.tenObj A B ⟶ M.tenObj A'' B'') := M.ten_comp f' f g' g

@[simp] theorem tenI {C : SmallCat} (M : StrictMonStr C) (A B : C.Obj) :
    M.tenMap (𝟙 A) (𝟙 B) = (𝟙 (M.tenObj A B) : M.tenObj A B ⟶ M.tenObj A B) := M.ten_id A B

@[simp] theorem tenEE {C : SmallCat} (M : StrictMonStr C) {A A' B B' : C.Obj}
    (h : A = A') (k : B = B') :
    M.tenMap (CategoryTheory.eqToHom h) (CategoryTheory.eqToHom k) =
      (CategoryTheory.eqToHom (by rw [h, k]) : M.tenObj A B ⟶ M.tenObj A' B') := by
  cases h; cases k; simp

@[simp] theorem tenEI {C : SmallCat} (M : StrictMonStr C) {A A' : C.Obj} (B : C.Obj)
    (h : A = A') :
    M.tenMap (CategoryTheory.eqToHom h) (𝟙 B) =
      (CategoryTheory.eqToHom (by rw [h]) : M.tenObj A B ⟶ M.tenObj A' B) := by
  cases h; simp

@[simp] theorem tenIE {C : SmallCat} (M : StrictMonStr C) (A : C.Obj) {B B' : C.Obj}
    (h : B = B') :
    M.tenMap (𝟙 A) (CategoryTheory.eqToHom h) =
      (CategoryTheory.eqToHom (by rw [h]) : M.tenObj A B ⟶ M.tenObj A B') := by
  cases h; simp

theorem tenIC {C : SmallCat} (M : StrictMonStr C) (A : C.Obj) {B B' B'' : C.Obj}
    (g : B ⟶ B') (g' : B' ⟶ B'') :
    M.tenMap (𝟙 A) (g ≫ g') =
      (M.tenMap (𝟙 A) g ≫ M.tenMap (𝟙 A) g' : M.tenObj A B ⟶ M.tenObj A B'') := by
  rw [← tenC, CategoryTheory.Category.comp_id]

theorem tenCI {C : SmallCat} (M : StrictMonStr C) {A A' A'' : C.Obj} (B : C.Obj)
    (f : A ⟶ A') (f' : A' ⟶ A'') :
    M.tenMap (f ≫ f') (𝟙 B) =
      (M.tenMap f (𝟙 B) ≫ M.tenMap f' (𝟙 B) : M.tenObj A B ⟶ M.tenObj A'' B) := by
  rw [← tenC, CategoryTheory.Category.comp_id]

theorem zetaCongr {C : SmallCat} (D : DuoidalStr C) {A A' B B' E E' F F' : C.Obj}
    (h1 : A = A') (h2 : B = B') (h3 : E = E') (h4 : F = F') :
    D.zeta A B E F =
      (CategoryTheory.eqToHom (by rw [h1, h2, h3, h4]) ≫ D.zeta A' B' E' F' ≫
        CategoryTheory.eqToHom (by rw [h1, h2, h3, h4]) :
        D.diam.tenObj (D.star.tenObj A B) (D.star.tenObj E F) ⟶
          D.star.tenObj (D.diam.tenObj A E) (D.diam.tenObj B F)) := by
  cases h1; cases h2; cases h3; cases h4; simp

theorem solveL {C : SmallCat} {X X' Y Y' : C.Obj} (a : X = X') (b : Y' = Y) (f : X' ⟶ Y')
    (g : X ⟶ Y) (h : CategoryTheory.eqToHom a ≫ f ≫ CategoryTheory.eqToHom b = g) :
    f = CategoryTheory.eqToHom a.symm ≫ g ≫ CategoryTheory.eqToHom b.symm := by
  subst h; simp

theorem postE {C : SmallCat} {X Y Z : C.Obj} (f : X ⟶ Y) (p : Y = Z) (q : X = Z)
    (h : f ≫ CategoryTheory.eqToHom p = CategoryTheory.eqToHom q) :
    f = CategoryTheory.eqToHom (q.trans p.symm) := by
  have := congrArg (· ≫ CategoryTheory.eqToHom p.symm) h
  simpa using this

/-! ## Normal invertible: braiding -/

section NI
variable {C : SmallCat} (D : DuoidalStr C) (N : IsNormalInvertible D)
include N

theorem dJr (A : C.Obj) : D.diam.tenObj A D.star.unit = A := by
  rw [← N.unit_eq]; exact D.diam.unit_right_obj A

theorem dJl (A : C.Obj) : D.diam.tenObj D.star.unit A = A := by
  rw [← N.unit_eq]; exact D.diam.unit_left_obj A

theorem Z4 (A B : C.Obj) : D.zeta A D.star.unit B D.star.unit = (CategoryTheory.eqToHom (by
    simp only [D.star.unit_right_obj, dJr D N]) :
      D.diam.tenObj (D.star.tenObj A D.star.unit) (D.star.tenObj B D.star.unit) ⟶
      D.star.tenObj (D.diam.tenObj A B) (D.diam.tenObj D.star.unit D.star.unit)) := by
  have h := D.zeta_unit_star_right A B
  rw [N.muJ_id] at h
  simp only [compE, idE, eqE, tenIE, tenEE, CategoryTheory.Category.assoc,
    CategoryTheory.eqToHom_trans] at h
  exact postE _ _ _ h

theorem Z3 (A B : C.Obj) : D.zeta D.star.unit A D.star.unit B = (CategoryTheory.eqToHom (by
    simp only [D.star.unit_left_obj, dJl D N]) :
      D.diam.tenObj (D.star.tenObj D.star.unit A) (D.star.tenObj D.star.unit B) ⟶
      D.star.tenObj (D.diam.tenObj D.star.unit D.star.unit) (D.diam.tenObj A B)) := by
  have h := D.zeta_unit_star_left A B
  rw [N.muJ_id] at h
  simp only [compE, idE, eqE, tenEI, tenEE, CategoryTheory.Category.assoc,
    CategoryTheory.eqToHom_trans] at h
  exact postE _ _ _ h


end NI

theorem tenCongrIL {C : SmallCat} (M : StrictMonStr C) {X X' Y Y' : C.Obj} (h : X = X')
    (f : Y ⟶ Y') :
    M.tenMap (𝟙 X) f = (CategoryTheory.eqToHom (by rw [h]) ≫ M.tenMap (𝟙 X') f ≫
      CategoryTheory.eqToHom (by rw [h]) : M.tenObj X Y ⟶ M.tenObj X Y') := by
  cases h; simp

theorem tenCongrIR {C : SmallCat} (M : StrictMonStr C) {X X' Y Y' : C.Obj} (h : Y = Y')
    (f : X ⟶ X') :
    M.tenMap f (𝟙 Y) = (CategoryTheory.eqToHom (by rw [h]) ≫ M.tenMap f (𝟙 Y') ≫
      CategoryTheory.eqToHom (by rw [h]) : M.tenObj X Y ⟶ M.tenObj X' Y) := by
  cases h; simp

theorem unitR {C : SmallCat} (M : StrictMonStr C) {U A A' : C.Obj} (hU : U = M.unit)
    (f : A ⟶ A') :
    M.tenMap f (𝟙 U) = (CategoryTheory.eqToHom (by rw [hU, M.unit_right_obj]) ≫ f ≫
      CategoryTheory.eqToHom (by rw [hU, M.unit_right_obj]) : M.tenObj A U ⟶ M.tenObj A' U) := by
  subst hU
  have h := M.unit_right_map f
  simp only [compE, idE, eqE] at h
  have := congrArg (· ≫ CategoryTheory.eqToHom (M.unit_right_obj A').symm) h
  simpa using this

theorem unitL {C : SmallCat} (M : StrictMonStr C) {U A A' : C.Obj} (hU : U = M.unit)
    (f : A ⟶ A') :
    M.tenMap (𝟙 U) f = (CategoryTheory.eqToHom (by rw [hU, M.unit_left_obj]) ≫ f ≫
      CategoryTheory.eqToHom (by rw [hU, M.unit_left_obj]) : M.tenObj U A ⟶ M.tenObj U A') := by
  subst hU
  have h := M.unit_left_map f
  simp only [compE, idE, eqE] at h
  have := congrArg (· ≫ CategoryTheory.eqToHom (M.unit_left_obj A').symm) h
  simpa using this

theorem conjE {C : SmallCat} {X X' Y Y' : C.Obj} (p : X' = X) (q : Y = Y') (f g : X ⟶ Y)
    (h : CategoryTheory.eqToHom p ≫ f ≫ CategoryTheory.eqToHom q =
      CategoryTheory.eqToHom p ≫ g ≫ CategoryTheory.eqToHom q) : f = g := by
  have := congrArg (fun k => CategoryTheory.eqToHom p.symm ≫ k ≫ CategoryTheory.eqToHom q.symm) h
  simpa using this

theorem F1 {C : SmallCat} (D : DuoidalStr C) (A B E F G H : C.Obj) :
    D.diam.tenMap (D.zeta A B E F) (𝟙 (D.star.tenObj G H)) ≫
      D.zeta (D.diam.tenObj A E) (D.diam.tenObj B F) G H ≫
      CategoryTheory.eqToHom (by rw [D.diam.assoc_obj, D.diam.assoc_obj]) =
    (CategoryTheory.eqToHom (D.diam.assoc_obj _ _ _) ≫
      D.diam.tenMap (𝟙 (D.star.tenObj A B)) (D.zeta E F G H) ≫
      D.zeta A B (D.diam.tenObj E G) (D.diam.tenObj F H) :
      D.diam.tenObj (D.diam.tenObj (D.star.tenObj A B) (D.star.tenObj E F)) (D.star.tenObj G H) ⟶
        _) := by
  have h := D.zeta_assoc_diam A B E F G H
  simp only [compE, idE, eqE, tenEE, CategoryTheory.Category.assoc] at h
  exact h

section NI2
variable {C : SmallCat} (D : DuoidalStr C) (N : IsNormalInvertible D)
include N

def phi (A B : C.Obj) : D.diam.tenObj A B ⟶ D.star.tenObj A B :=
  CategoryTheory.eqToHom (by simp only [D.star.unit_right_obj, D.star.unit_left_obj]) ≫
    D.zeta A D.star.unit D.star.unit B ≫
    CategoryTheory.eqToHom (by simp only [dJr D N, dJl D N])

def phiInv (A B : C.Obj) : D.star.tenObj A B ⟶ D.diam.tenObj A B :=
  CategoryTheory.eqToHom (by simp only [dJr D N, dJl D N]) ≫
    N.zeta_inv A D.star.unit D.star.unit B ≫
    CategoryTheory.eqToHom (by simp only [D.star.unit_right_obj, D.star.unit_left_obj])

def gam (A B : C.Obj) : D.diam.tenObj A B ⟶ D.star.tenObj B A :=
  CategoryTheory.eqToHom (by simp only [D.star.unit_right_obj, D.star.unit_left_obj]) ≫
    D.zeta D.star.unit A B D.star.unit ≫
    CategoryTheory.eqToHom (by simp only [dJr D N, dJl D N])

def gamInv (A B : C.Obj) : D.star.tenObj B A ⟶ D.diam.tenObj A B :=
  CategoryTheory.eqToHom (by simp only [dJr D N, dJl D N]) ≫
    N.zeta_inv D.star.unit A B D.star.unit ≫
    CategoryTheory.eqToHom (by simp only [D.star.unit_right_obj, D.star.unit_left_obj])

theorem zhi_assoc (A B E F : C.Obj) {Z : C.Obj}
    (h : D.diam.tenObj (D.star.tenObj A B) (D.star.tenObj E F) ⟶ Z) :
    @CategoryTheory.CategoryStruct.comp C.Obj _ (D.diam.tenObj (D.star.tenObj A B) (D.star.tenObj E F))
      (D.star.tenObj (D.diam.tenObj A E) (D.diam.tenObj B F)) Z (D.zeta A B E F)
      (N.zeta_inv A B E F ≫ h) = h := by
  have := N.zeta_inv_hom A B E F
  simp only [compE, idE] at this
  rw [← CategoryTheory.Category.assoc, this, CategoryTheory.Category.id_comp]

theorem zih_assoc (A B E F : C.Obj) {Z : C.Obj}
    (h : D.star.tenObj (D.diam.tenObj A E) (D.diam.tenObj B F) ⟶ Z) :
    @CategoryTheory.CategoryStruct.comp C.Obj _ (D.star.tenObj (D.diam.tenObj A E) (D.diam.tenObj B F))
      (D.diam.tenObj (D.star.tenObj A B) (D.star.tenObj E F)) Z (N.zeta_inv A B E F)
      (D.zeta A B E F ≫ h) = h := by
  have := N.zeta_hom_inv A B E F
  simp only [compE, idE] at this
  rw [← CategoryTheory.Category.assoc, this, CategoryTheory.Category.id_comp]

theorem phi_inv (A B : C.Obj) : phi D N A B ≫ phiInv D N A B = 𝟙 _ := by
  simp [phi, phiInv, zhi_assoc D N]

theorem inv_phi (A B : C.Obj) : phiInv D N A B ≫ phi D N A B = 𝟙 _ := by
  simp [phi, phiInv, zih_assoc D N]

theorem gam_inv (A B : C.Obj) : gam D N A B ≫ gamInv D N A B = 𝟙 _ := by
  simp [gam, gamInv, zhi_assoc D N]

theorem inv_gam (A B : C.Obj) : gamInv D N A B ≫ gam D N A B = 𝟙 _ := by
  simp [gam, gamInv, zih_assoc D N]


def ka1 (B E A : C.Obj) : D.diam.tenObj B (D.star.tenObj E A) ⟶ D.star.tenObj (D.diam.tenObj B E) A :=
  CategoryTheory.eqToHom (by simp only [D.star.unit_right_obj]) ≫
    D.zeta B D.star.unit E A ≫ CategoryTheory.eqToHom (by simp only [dJl D N])

def ka2 (B A E : C.Obj) : D.diam.tenObj (D.star.tenObj B A) E ⟶ D.star.tenObj (D.diam.tenObj B E) A :=
  CategoryTheory.eqToHom (by simp only [D.star.unit_right_obj]) ≫
    D.zeta B A E D.star.unit ≫ CategoryTheory.eqToHom (by simp only [dJr D N])

def ka3 (A E B : C.Obj) : D.diam.tenObj A (D.star.tenObj E B) ⟶ D.star.tenObj E (D.diam.tenObj A B) :=
  CategoryTheory.eqToHom (by simp only [D.star.unit_left_obj]) ≫
    D.zeta D.star.unit A E B ≫ CategoryTheory.eqToHom (by simp only [dJl D N])

def ka4 (E A B : C.Obj) : D.diam.tenObj (D.star.tenObj E A) B ⟶ D.star.tenObj E (D.diam.tenObj A B) :=
  CategoryTheory.eqToHom (by simp only [D.star.unit_left_obj]) ≫
    D.zeta E A D.star.unit B ≫ CategoryTheory.eqToHom (by simp only [dJr D N])

theorem transE {X X' Y Y' : C.Obj} {L R : X' ⟶ Y'} (h : L = R) (p : X = X') (q : Y' = Y) :
    CategoryTheory.eqToHom p ≫ L ≫ CategoryTheory.eqToHom q =
      CategoryTheory.eqToHom p ≫ R ≫ CategoryTheory.eqToHom q := by rw [h]

theorem relC (B E A : C.Obj) :
    phi D N (D.diam.tenObj B E) A = CategoryTheory.eqToHom (D.diam.assoc_obj B E A) ≫
      D.diam.tenMap (𝟙 B) (phi D N E A) ≫ ka1 D N B E A := by
  have h := F1 D B D.star.unit E D.star.unit D.star.unit A
  rw [Z4 D N B E, zetaCongr D (rfl : D.diam.tenObj B E = _) (dJl D N D.star.unit)
    (rfl : D.star.unit = _) (rfl : A = _), tenCongrIL D.diam (D.star.unit_right_obj B),
    zetaCongr D (rfl : B = _) (rfl : D.star.unit = _) (dJr D N E) (dJl D N A)] at h
  have h2 := transE D N h (X := D.diam.tenObj (D.diam.tenObj B E) A)
    (Y := D.star.tenObj (D.diam.tenObj B E) A)
    (by simp only [D.star.unit_right_obj, D.star.unit_left_obj])
    (by simp only [dJr D N, dJl D N])
  simp only [phi, ka1, compE, idE, eqE, CategoryTheory.Category.assoc, CategoryTheory.eqToHom_trans, CategoryTheory.eqToHom_trans_assoc, CategoryTheory.eqToHom_refl, CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id, tenEE, tenEI, tenIE, tenI, tenIC, tenCI] at h2 ⊢
  exact h2


theorem relA (A B E : C.Obj) :
    gam D N A (D.diam.tenObj B E) = CategoryTheory.eqToHom (D.diam.assoc_obj A B E).symm ≫
      D.diam.tenMap (gam D N A B) (𝟙 E) ≫ ka2 D N B A E := by
  have h := F1 D D.star.unit A B D.star.unit E D.star.unit
  rw [Z4 D N B E, zetaCongr D (dJl D N B) (dJr D N A) (rfl : E = _) (rfl : D.star.unit = _),
    tenCongrIR D.diam (D.star.unit_right_obj E),
    zetaCongr D (rfl : D.star.unit = _) (rfl : A = _) (rfl : D.diam.tenObj B E = _) (dJl D N D.star.unit)] at h
  have h2 := transE D N h (X := D.diam.tenObj A (D.diam.tenObj B E))
    (Y := D.star.tenObj (D.diam.tenObj B E) A)
    (by simp only [D.star.unit_right_obj, D.star.unit_left_obj, dJr D N, dJl D N, D.diam.assoc_obj])
    (by simp only [D.star.unit_right_obj, D.star.unit_left_obj, dJr D N, dJl D N, D.diam.assoc_obj])
  simp only [gam, ka2, compE, idE, eqE, CategoryTheory.Category.assoc, CategoryTheory.eqToHom_trans, CategoryTheory.eqToHom_trans_assoc, CategoryTheory.eqToHom_refl, CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id, tenEE, tenEI, tenIE, tenI, tenIC, tenCI] at h2 ⊢
  exact h2.symm

theorem relB (B A E : C.Obj) :
    D.diam.tenMap (phi D N B A) (𝟙 E) ≫ ka2 D N B A E = CategoryTheory.eqToHom (D.diam.assoc_obj B A E) ≫
      D.diam.tenMap (𝟙 B) (gam D N A E) ≫ ka1 D N B E A := by
  have h := F1 D B D.star.unit D.star.unit A E D.star.unit
  rw [tenCongrIR D.diam (D.star.unit_right_obj E),
    zetaCongr D (dJr D N B) (dJl D N A) (rfl : E = _) (rfl : D.star.unit = _),
    tenCongrIL D.diam (D.star.unit_right_obj B),
    zetaCongr D (rfl : B = _) (rfl : D.star.unit = _) (dJl D N E) (dJr D N A)] at h
  have h2 := transE D N h (X := D.diam.tenObj (D.diam.tenObj B A) E)
    (Y := D.star.tenObj (D.diam.tenObj B E) A)
    (by simp only [D.star.unit_right_obj, D.star.unit_left_obj, dJr D N, dJl D N, D.diam.assoc_obj])
    (by simp only [D.star.unit_right_obj, D.star.unit_left_obj, dJr D N, dJl D N, D.diam.assoc_obj])
  simp only [phi, gam, ka1, ka2, compE, idE, eqE, CategoryTheory.Category.assoc, CategoryTheory.eqToHom_trans, CategoryTheory.eqToHom_trans_assoc, CategoryTheory.eqToHom_refl, CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id, tenEE, tenEI, tenIE, tenI, tenIC, tenCI] at h2 ⊢
  exact h2

theorem relD (A B E : C.Obj) :
    gam D N (D.diam.tenObj A B) E = CategoryTheory.eqToHom (D.diam.assoc_obj A B E) ≫
      D.diam.tenMap (𝟙 A) (gam D N B E) ≫ ka3 D N A E B := by
  have h := F1 D D.star.unit A D.star.unit B E D.star.unit
  rw [Z3 D N A B, zetaCongr D (dJl D N D.star.unit) (rfl : D.diam.tenObj A B = _) (rfl : E = _) (rfl : D.star.unit = _),
    tenCongrIL D.diam (D.star.unit_left_obj A),
    zetaCongr D (rfl : D.star.unit = _) (rfl : A = _) (dJl D N E) (dJr D N B)] at h
  have h2 := transE D N h (X := D.diam.tenObj (D.diam.tenObj A B) E)
    (Y := D.star.tenObj E (D.diam.tenObj A B))
    (by simp only [D.star.unit_right_obj, D.star.unit_left_obj, dJr D N, dJl D N, D.diam.assoc_obj])
    (by simp only [D.star.unit_right_obj, D.star.unit_left_obj, dJr D N, dJl D N, D.diam.assoc_obj])
  simp only [gam, ka3, compE, idE, eqE, CategoryTheory.Category.assoc, CategoryTheory.eqToHom_trans, CategoryTheory.eqToHom_trans_assoc, CategoryTheory.eqToHom_refl, CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id, tenEE, tenEI, tenIE, tenI, tenIC, tenCI] at h2 ⊢
  exact h2

theorem relE (A E B : C.Obj) :
    D.diam.tenMap (gam D N A E) (𝟙 B) ≫ ka4 D N E A B = CategoryTheory.eqToHom (D.diam.assoc_obj A E B) ≫
      D.diam.tenMap (𝟙 A) (phi D N E B) ≫ ka3 D N A E B := by
  have h := F1 D D.star.unit A E D.star.unit D.star.unit B
  rw [tenCongrIR D.diam (D.star.unit_left_obj B),
    zetaCongr D (dJl D N E) (dJr D N A) (rfl : D.star.unit = _) (rfl : B = _),
    tenCongrIL D.diam (D.star.unit_left_obj A),
    zetaCongr D (rfl : D.star.unit = _) (rfl : A = _) (dJr D N E) (dJl D N B)] at h
  have h2 := transE D N h (X := D.diam.tenObj (D.diam.tenObj A E) B)
    (Y := D.star.tenObj E (D.diam.tenObj A B))
    (by simp only [D.star.unit_right_obj, D.star.unit_left_obj, dJr D N, dJl D N, D.diam.assoc_obj])
    (by simp only [D.star.unit_right_obj, D.star.unit_left_obj, dJr D N, dJl D N, D.diam.assoc_obj])
  simp only [phi, gam, ka3, ka4, compE, idE, eqE, CategoryTheory.Category.assoc, CategoryTheory.eqToHom_trans, CategoryTheory.eqToHom_trans_assoc, CategoryTheory.eqToHom_refl, CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id, tenEE, tenEI, tenIE, tenI, tenIC, tenCI] at h2 ⊢
  exact h2

theorem relF (E A B : C.Obj) :
    D.diam.tenMap (phi D N E A) (𝟙 B) ≫ ka4 D N E A B = CategoryTheory.eqToHom (D.diam.assoc_obj E A B) ≫
      phi D N E (D.diam.tenObj A B) := by
  have h := F1 D E D.star.unit D.star.unit A D.star.unit B
  rw [tenCongrIR D.diam (D.star.unit_left_obj B),
    zetaCongr D (dJr D N E) (dJl D N A) (rfl : D.star.unit = _) (rfl : B = _),
    Z3 D N A B,
    zetaCongr D (rfl : E = _) (rfl : D.star.unit = _) (dJl D N D.star.unit) (rfl : D.diam.tenObj A B = _)] at h
  have h2 := transE D N h (X := D.diam.tenObj (D.diam.tenObj E A) B)
    (Y := D.star.tenObj E (D.diam.tenObj A B))
    (by simp only [D.star.unit_right_obj, D.star.unit_left_obj, dJr D N, dJl D N, D.diam.assoc_obj])
    (by simp only [D.star.unit_right_obj, D.star.unit_left_obj, dJr D N, dJl D N, D.diam.assoc_obj])
  simp only [phi, ka4, compE, idE, eqE, CategoryTheory.Category.assoc, CategoryTheory.eqToHom_trans, CategoryTheory.eqToHom_trans_assoc, CategoryTheory.eqToHom_refl, CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id, tenEE, tenEI, tenIE, tenI, tenIC, tenCI] at h2 ⊢
  exact h2


def br (A B : C.Obj) : D.diam.tenObj A B ⟶ D.diam.tenObj B A := gam D N A B ≫ phiInv D N B A

def brInv (A B : C.Obj) : D.diam.tenObj B A ⟶ D.diam.tenObj A B := phi D N B A ≫ gamInv D N A B

theorem phi_inv_assoc (A B : C.Obj) {Z : C.Obj} (h : D.diam.tenObj A B ⟶ Z) :
    phi D N A B ≫ phiInv D N A B ≫ h = h := by
  rw [← CategoryTheory.Category.assoc, phi_inv, CategoryTheory.Category.id_comp]

theorem inv_phi_assoc (A B : C.Obj) {Z : C.Obj} (h : D.star.tenObj A B ⟶ Z) :
    phiInv D N A B ≫ phi D N A B ≫ h = h := by
  rw [← CategoryTheory.Category.assoc, inv_phi, CategoryTheory.Category.id_comp]

theorem tI_inv_phi (X A B : C.Obj) {Z : C.Obj} (h : D.diam.tenObj X (D.star.tenObj A B) ⟶ Z) :
    D.diam.tenMap (𝟙 X) (phiInv D N A B) ≫ D.diam.tenMap (𝟙 X) (phi D N A B) ≫ h = h := by
  rw [← CategoryTheory.Category.assoc, ← tenIC, inv_phi, tenI, CategoryTheory.Category.id_comp]

theorem tC_inv_phi (X A B : C.Obj) {Z : C.Obj} (h : D.diam.tenObj (D.star.tenObj A B) X ⟶ Z) :
    D.diam.tenMap (phiInv D N A B) (𝟙 X) ≫ D.diam.tenMap (phi D N A B) (𝟙 X) ≫ h = h := by
  rw [← CategoryTheory.Category.assoc, ← tenCI, inv_phi, tenI, CategoryTheory.Category.id_comp]

theorem cancelPhi {X A B : C.Obj} (f g : X ⟶ D.diam.tenObj A B)
    (h : f ≫ phi D N A B = g ≫ phi D N A B) : f = g := by
  have := congrArg (· ≫ phiInv D N A B) h
  simpa only [CategoryTheory.Category.assoc, phi_inv, CategoryTheory.Category.comp_id] using this

theorem br_phi (A B : C.Obj) : br D N A B ≫ phi D N B A = gam D N A B := by
  rw [br, CategoryTheory.Category.assoc, inv_phi, CategoryTheory.Category.comp_id]

theorem hexA (A B E : C.Obj) :
    CategoryTheory.eqToHom (D.diam.assoc_obj A B E).symm ≫
      D.diam.tenMap (br D N A B) (𝟙 E) ≫ CategoryTheory.eqToHom (D.diam.assoc_obj B A E) ≫
      D.diam.tenMap (𝟙 B) (br D N A E) ≫ CategoryTheory.eqToHom (D.diam.assoc_obj B E A).symm =
    br D N A (D.diam.tenObj B E) := by
  apply cancelPhi D N
  rw [br_phi, relA, CategoryTheory.Category.assoc, relC]
  simp only [br, tenIC, tenCI, CategoryTheory.Category.assoc, CategoryTheory.eqToHom_trans_assoc,
    CategoryTheory.eqToHom_refl, CategoryTheory.Category.id_comp, tI_inv_phi]
  rw [← relB]
  simp only [CategoryTheory.Category.assoc, tC_inv_phi]

theorem hexB (A B E : C.Obj) :
    CategoryTheory.eqToHom (D.diam.assoc_obj A B E) ≫
      D.diam.tenMap (𝟙 A) (br D N B E) ≫ CategoryTheory.eqToHom (D.diam.assoc_obj A E B).symm ≫
      D.diam.tenMap (br D N A E) (𝟙 B) ≫ CategoryTheory.eqToHom (D.diam.assoc_obj E A B) =
    br D N (D.diam.tenObj A B) E := by
  apply cancelPhi D N
  rw [br_phi, relD]
  simp only [CategoryTheory.Category.assoc]
  rw [← relF]
  simp only [br, tenIC, tenCI, CategoryTheory.Category.assoc, tC_inv_phi]
  rw [relE]
  simp only [CategoryTheory.Category.assoc, CategoryTheory.eqToHom_trans_assoc,
    CategoryTheory.eqToHom_refl, CategoryTheory.Category.id_comp, tI_inv_phi]


theorem zetaNat (A B E F A' B' E' F' : C.Obj) (f : A ⟶ A') (g : B ⟶ B') (h : E ⟶ E') (k : F ⟶ F') :
    (D.zeta A B E F ≫ D.star.tenMap (D.diam.tenMap f h) (D.diam.tenMap g k) :
      D.diam.tenObj (D.star.tenObj A B) (D.star.tenObj E F) ⟶
        D.star.tenObj (D.diam.tenObj A' E') (D.diam.tenObj B' F')) =
      (D.diam.tenMap (D.star.tenMap f g) (D.star.tenMap h k) ≫ D.zeta A' B' E' F' :
      D.diam.tenObj (D.star.tenObj A B) (D.star.tenObj E F) ⟶
        D.star.tenObj (D.diam.tenObj A' E') (D.diam.tenObj B' F')) :=
  D.zeta_nat f g h k

theorem phiNat {A B A' B' : C.Obj} (f : A ⟶ A') (g : B ⟶ B') :
    phi D N A B ≫ D.star.tenMap f g = D.diam.tenMap f g ≫ phi D N A' B' := by
  have h := zetaNat D N _ _ _ _ _ _ _ _ f (𝟙 D.star.unit) (𝟙 D.star.unit) g
  rw [unitR D.diam N.unit_eq.symm, unitL D.diam N.unit_eq.symm, unitR D.star rfl,
    unitL D.star rfl] at h
  have h2 := transE D N h (X := D.diam.tenObj A B) (Y := D.star.tenObj A' B')
    (by simp only [D.star.unit_right_obj, D.star.unit_left_obj])
    (by simp only [dJr D N, dJl D N])
  simp only [phi, compE, idE, eqE, CategoryTheory.Category.assoc, CategoryTheory.eqToHom_trans, CategoryTheory.eqToHom_trans_assoc, CategoryTheory.eqToHom_refl, CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id, tenEE, tenEI, tenIE, tenI, tenIC, tenCI, tenC] at h2 ⊢
  exact h2

theorem gamNat {A B A' B' : C.Obj} (f : A ⟶ A') (g : B ⟶ B') :
    gam D N A B ≫ D.star.tenMap g f = D.diam.tenMap f g ≫ gam D N A' B' := by
  have h := zetaNat D N _ _ _ _ _ _ _ _ (𝟙 D.star.unit) f g (𝟙 D.star.unit)
  rw [unitR D.diam N.unit_eq.symm, unitL D.diam N.unit_eq.symm, unitR D.star rfl,
    unitL D.star rfl] at h
  have h2 := transE D N h (X := D.diam.tenObj A B) (Y := D.star.tenObj B' A')
    (by simp only [D.star.unit_right_obj, D.star.unit_left_obj])
    (by simp only [dJr D N, dJl D N])
  simp only [gam, compE, idE, eqE, CategoryTheory.Category.assoc, CategoryTheory.eqToHom_trans, CategoryTheory.eqToHom_trans_assoc, CategoryTheory.eqToHom_refl, CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id, tenEE, tenEI, tenIE, tenI, tenIC, tenCI, tenC] at h2 ⊢
  exact h2

theorem phiInvNat {A B A' B' : C.Obj} (f : A ⟶ A') (g : B ⟶ B') :
    phiInv D N A B ≫ D.diam.tenMap f g = D.star.tenMap f g ≫ phiInv D N A' B' := by
  apply cancelPhi D N
  rw [CategoryTheory.Category.assoc, ← phiNat, CategoryTheory.Category.assoc, inv_phi,
    CategoryTheory.Category.comp_id, inv_phi_assoc]

theorem brNat {A B A' B' : C.Obj} (f : A ⟶ A') (g : B ⟶ B') :
    br D N A B ≫ D.diam.tenMap g f = D.diam.tenMap f g ≫ br D N A' B' := by
  rw [br, br, CategoryTheory.Category.assoc, phiInvNat, ← CategoryTheory.Category.assoc,
    gamNat, CategoryTheory.Category.assoc]

def braidingOf : Braiding D.diam where
  braid A B := {
    hom := br D N A B
    inv := brInv D N A B
    hom_inv := by
      show brInv D N A B ≫ br D N A B = 𝟙 _
      simp only [br, brInv, CategoryTheory.Category.assoc]
      rw [← CategoryTheory.Category.assoc (gamInv D N A B), inv_gam,
        CategoryTheory.Category.id_comp, phi_inv]
    inv_hom := by
      show br D N A B ≫ brInv D N A B = 𝟙 _
      simp only [br, brInv, CategoryTheory.Category.assoc, inv_phi_assoc, gam_inv] }
  braid_nat f g := (brNat D N f g)
  hex1 A B E := by
    have := hexA D N A B E
    simp only [compE, idE, eqE, CategoryTheory.Category.assoc] at this ⊢
    exact this
  hex2 A B E := by
    have := hexB D N A B E
    simp only [compE, idE, eqE, CategoryTheory.Category.assoc] at this ⊢
    exact this

theorem partNI : (∀ A B, Nonempty (Iso (D.diam.tenObj A B) (D.star.tenObj A B))) ∧
    Nonempty (Braiding D.diam) :=
  ⟨fun A B => ⟨Iso.mk (phi D N A B) (phiInv D N A B) (inv_phi D N A B) (phi_inv D N A B)⟩,
    ⟨braidingOf D N⟩⟩

end NI2


/-! ## Strict algebra from a duoidal structure -/

structure RawD (C : SmallCat) where
  T : C.Obj → C.Obj → C.Obj
  Tm : {A B A' B' : C.Obj} → C.Hom A A' → C.Hom B B' → C.Hom (T A B) (T A' B')
  I : C.Obj
  S : C.Obj → C.Obj → C.Obj
  Sm : {A B A' B' : C.Obj} → C.Hom A A' → C.Hom B B' → C.Hom (S A B) (S A' B')
  J : C.Obj
  z : (A B E F : C.Obj) → C.Hom (T (S A B) (S E F)) (S (T A E) (T B F))
  dI : C.Hom I (S I I)
  mJ : C.Hom (T J J) J
  io : C.Hom I J
  Tassoc : ∀ A B E, T (T A B) E = T A (T B E)
  Tul : ∀ A, T I A = A
  Tur : ∀ A, T A I = A
  Sassoc : ∀ A B E, S (S A B) E = S A (S B E)
  Sul : ∀ A, S J A = A
  Sur : ∀ A, S A J = A

def toRaw {C : SmallCat} (D : DuoidalStr C) : RawD C where
  T := D.diam.tenObj
  Tm := D.diam.tenMap
  I := D.diam.unit
  S := D.star.tenObj
  Sm := D.star.tenMap
  J := D.star.unit
  z := D.zeta
  dI := D.deltaI
  mJ := D.muJ
  io := D.iota
  Tassoc := D.diam.assoc_obj
  Tul := D.diam.unit_left_obj
  Tur := D.diam.unit_right_obj
  Sassoc := D.star.assoc_obj
  Sul := D.star.unit_left_obj
  Sur := D.star.unit_right_obj

section Raw
variable {C : SmallCat} (R : RawD C)

def rObj {n : Nat} : DuoidTerm n → (Fin n → C.Obj) → C.Obj
  | .var i, x => x i
  | .unitD, _ => R.I
  | .unitS, _ => R.J
  | .diam a b, x => R.T (rObj a x) (rObj b x)
  | .star a b, x => R.S (rObj a x) (rObj b x)

def rMap {n : Nat} : (t : DuoidTerm n) → {x y : Fin n → C.Obj} →
    (∀ i, C.Hom (x i) (y i)) → C.Hom (rObj R t x) (rObj R t y)
  | .var i, _, _, f => f i
  | .unitD, _, _, _ => C.id _
  | .unitS, _, _, _ => C.id _
  | .diam a b, _, _, f => R.Tm (rMap a f) (rMap b f)
  | .star a b, _, _, f => R.Sm (rMap a f) (rMap b f)

def rRaw {n : Nat} : {t1 t2 : DuoidTerm n} → DuoidCell t1 t2 → (x : Fin n → C.Obj) →
    C.Hom (rObj R t1 x) (rObj R t2 x)
  | _, _, .id _, x => C.id _
  | _, _, .comp β α, x => C.comp (rRaw β x) (rRaw α x)
  | _, _, .diamMap α β, x => R.Tm (rRaw α x) (rRaw β x)
  | _, _, .starMap α β, x => R.Sm (rRaw α x) (rRaw β x)
  | _, _, .assocD a b c, x => OMA.S_mo_467924.eqToHom (R.Tassoc _ _ _)
  | _, _, .assocD_inv a b c, x => OMA.S_mo_467924.eqToHom (R.Tassoc _ _ _).symm
  | _, _, .unitDL a, x => OMA.S_mo_467924.eqToHom (R.Tul _)
  | _, _, .unitDL_inv a, x => OMA.S_mo_467924.eqToHom (R.Tul _).symm
  | _, _, .unitDR a, x => OMA.S_mo_467924.eqToHom (R.Tur _)
  | _, _, .unitDR_inv a, x => OMA.S_mo_467924.eqToHom (R.Tur _).symm
  | _, _, .assocS a b c, x => OMA.S_mo_467924.eqToHom (R.Sassoc _ _ _)
  | _, _, .assocS_inv a b c, x => OMA.S_mo_467924.eqToHom (R.Sassoc _ _ _).symm
  | _, _, .unitSL a, x => OMA.S_mo_467924.eqToHom (R.Sul _)
  | _, _, .unitSL_inv a, x => OMA.S_mo_467924.eqToHom (R.Sul _).symm
  | _, _, .unitSR a, x => OMA.S_mo_467924.eqToHom (R.Sur _)
  | _, _, .unitSR_inv a, x => OMA.S_mo_467924.eqToHom (R.Sur _).symm
  | _, _, .interchange a b c d, x => R.z _ _ _ _
  | _, _, .deltaI, _ => R.dI
  | _, _, .muJ, _ => R.mJ
  | _, _, .iota, _ => R.io

end Raw

section Alg
variable {C : SmallCat} (D : DuoidalStr C)

abbrev aObj {n : Nat} (t : DuoidTerm n) (x : Fin n → C.Obj) : C.Obj := rObj (toRaw D) t x

abbrev aMap {n : Nat} (t : DuoidTerm n) {x y : Fin n → C.Obj} (f : ∀ i, C.Hom (x i) (y i)) :
    C.Hom (aObj D t x) (aObj D t y) := rMap (toRaw D) t f

abbrev aRaw {n : Nat} {t1 t2 : DuoidTerm n} (α : DuoidCell t1 t2) (x : Fin n → C.Obj) :
    C.Hom (aObj D t1 x) (aObj D t2 x) := rRaw (toRaw D) α x

theorem aRaw_resp {n : Nat} {t1 t2 : DuoidTerm n} {α β : DuoidCell t1 t2} (h : DuoidCellEq α β)
    (x : Fin n → C.Obj) : aRaw D α x = aRaw D β x := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ i1 i2 => exact i1.trans i2
  | comp_cong _ _ i1 i2 => exact congrArg₂ (fun a b => C.comp a b) i1 i2
  | diam_cong _ _ i1 i2 => exact congrArg₂ (fun a b => D.diam.tenMap a b) i1 i2
  | star_cong _ _ i1 i2 => exact congrArg₂ (fun a b => D.star.tenMap a b) i1 i2
  | id_comp α => exact C.id_comp _
  | comp_id α => exact C.comp_id _
  | comp_assoc γ β α => exact C.comp_assoc _ _ _
  | diam_id a b => exact D.diam.ten_id _ _
  | diam_comp α2 α1 β2 β1 => exact D.diam.ten_comp _ _ _ _
  | star_id a b => exact D.star.ten_id _ _
  | star_comp α2 α1 β2 β1 => exact D.star.ten_comp _ _ _ _
  | interchange_nat f g h k => exact D.zeta_nat _ _ _ _
  | zeta_assoc_diam => exact D.zeta_assoc_diam _ _ _ _ _ _
  | zeta_assoc_star => exact D.zeta_assoc_star _ _ _ _ _ _
  | zeta_unit_diam_left => exact D.zeta_unit_diam_left _ _
  | zeta_unit_diam_right => exact D.zeta_unit_diam_right _ _
  | zeta_unit_star_left => exact D.zeta_unit_star_left _ _
  | zeta_unit_star_right => exact D.zeta_unit_star_right _ _
  | muJ_assoc => exact D.muJ_assoc
  | muJ_unit_left => exact D.muJ_unit_left
  | muJ_unit_right => exact D.muJ_unit_right
  | deltaI_coassoc => exact D.deltaI_coassoc
  | deltaI_counit_left => exact D.deltaI_counit_left
  | deltaI_counit_right => exact D.deltaI_counit_right

def aCell {n : Nat} {t1 t2 : DuoidTerm n} (α : DuoidHom t1 t2) (x : Fin n → C.Obj) :
    C.Hom (aObj D t1 x) (aObj D t2 x) :=
  Quot.lift (fun β => aRaw D β x) (fun _ _ h => aRaw_resp D h x) α

end Alg

theorem idc {C : SmallCat} {X Y : C.Obj} (g : X ⟶ Y) : g = 𝟙 X ≫ g :=
  (CategoryTheory.Category.id_comp g).symm

section Alg2
variable {C : SmallCat} (D : DuoidalStr C)

theorem aMap_id {n : Nat} (t : DuoidTerm n) (x : Fin n → C.Obj) :
    aMap D t (fun i => C.id (x i)) = C.id (aObj D t x) := by
  induction t with
  | var i => rfl
  | unitD => rfl
  | unitS => rfl
  | diam a b iha ihb =>
    show D.diam.tenMap (aMap D a _) (aMap D b _) = _
    rw [iha, ihb, D.diam.ten_id]; rfl
  | star a b iha ihb =>
    show D.star.tenMap (aMap D a _) (aMap D b _) = _
    rw [iha, ihb, D.star.ten_id]; rfl

theorem aMap_comp {n : Nat} (t : DuoidTerm n) {x y z : Fin n → C.Obj}
    (g : ∀ i, C.Hom (y i) (z i)) (f : ∀ i, C.Hom (x i) (y i)) :
    aMap D t (fun i => C.comp (g i) (f i)) = C.comp (aMap D t g) (aMap D t f) := by
  induction t with
  | var i => rfl
  | unitD => exact (C.id_comp _).symm
  | unitS => exact (C.id_comp _).symm
  | diam a b iha ihb =>
    show D.diam.tenMap (aMap D a _) (aMap D b _) = _
    rw [iha, ihb, D.diam.ten_comp]; rfl
  | star a b iha ihb =>
    show D.star.tenMap (aMap D a _) (aMap D b _) = _
    rw [iha, ihb, D.star.ten_comp]; rfl

theorem aObj_subst {k n : Nat} (t : DuoidTerm k) (σ : Fin k → DuoidTerm n) (x : Fin n → C.Obj) :
    aObj D (t.subst σ) x = aObj D t (fun i => aObj D (σ i) x) := by
  induction t with
  | var i => rfl
  | unitD => rfl
  | unitS => rfl
  | diam a b iha ihb => exact congrArg₂ D.diam.tenObj iha ihb
  | star a b iha ihb => exact congrArg₂ D.star.tenObj iha ihb

theorem aMap_subst {k n : Nat} (t : DuoidTerm k) (σ : Fin k → DuoidTerm n)
    {x y : Fin n → C.Obj} (f : ∀ j, C.Hom (x j) (y j)) :
    (aMap D (t.subst σ) f ≫ CategoryTheory.eqToHom (aObj_subst D t σ y) :
      aObj D (t.subst σ) x ⟶ _) =
    CategoryTheory.eqToHom (aObj_subst D t σ x) ≫ aMap D t (fun i => aMap D (σ i) f) := by
  induction t with
  | var i =>
    show _ ≫ CategoryTheory.eqToHom rfl = CategoryTheory.eqToHom rfl ≫ _
    rw [CategoryTheory.eqToHom_refl, CategoryTheory.eqToHom_refl, CategoryTheory.Category.comp_id]
    exact idc (C := C) _
  | unitD =>
    show _ ≫ CategoryTheory.eqToHom rfl = CategoryTheory.eqToHom rfl ≫ _
    rw [CategoryTheory.eqToHom_refl, CategoryTheory.eqToHom_refl, CategoryTheory.Category.comp_id]
    exact idc (C := C) _
  | unitS =>
    show _ ≫ CategoryTheory.eqToHom rfl = CategoryTheory.eqToHom rfl ≫ _
    rw [CategoryTheory.eqToHom_refl, CategoryTheory.eqToHom_refl, CategoryTheory.Category.comp_id]
    exact idc (C := C) _
  | diam a b iha ihb =>
    have e1 : (CategoryTheory.eqToHom (aObj_subst D (.diam a b) σ y) : _ ⟶ _) =
        D.diam.tenMap (CategoryTheory.eqToHom (aObj_subst D a σ y))
          (CategoryTheory.eqToHom (aObj_subst D b σ y)) := (tenEE _ _ _).symm
    have e2 : (CategoryTheory.eqToHom (aObj_subst D (.diam a b) σ x) : _ ⟶ _) =
        D.diam.tenMap (CategoryTheory.eqToHom (aObj_subst D a σ x))
          (CategoryTheory.eqToHom (aObj_subst D b σ x)) := (tenEE _ _ _).symm
    rw [e1, e2]
    erw [← tenC, ← tenC, iha, ihb]
  | star a b iha ihb =>
    have e1 : (CategoryTheory.eqToHom (aObj_subst D (.star a b) σ y) : _ ⟶ _) =
        D.star.tenMap (CategoryTheory.eqToHom (aObj_subst D a σ y))
          (CategoryTheory.eqToHom (aObj_subst D b σ y)) := (tenEE _ _ _).symm
    have e2 : (CategoryTheory.eqToHom (aObj_subst D (.star a b) σ x) : _ ⟶ _) =
        D.star.tenMap (CategoryTheory.eqToHom (aObj_subst D a σ x))
          (CategoryTheory.eqToHom (aObj_subst D b σ x)) := (tenEE _ _ _).symm
    rw [e1, e2]
    erw [← tenC, ← tenC, iha, ihb]

end Alg2

theorem flipE {C : SmallCat} {X X' Y Y' : C.Obj} (p : X = X') (q : Y = Y') (g : X ⟶ Y)
    (f : X' ⟶ Y') (h : g ≫ CategoryTheory.eqToHom q = CategoryTheory.eqToHom p ≫ f) :
    CategoryTheory.eqToHom p.symm ≫ g = f ≫ CategoryTheory.eqToHom q.symm := by
  subst p q
  simpa using h

section Alg3
variable {C : SmallCat} (D : DuoidalStr C)

theorem aRaw_nat {n : Nat} {t1 t2 : DuoidTerm n} (α : DuoidCell t1 t2) {x y : Fin n → C.Obj}
    (f : ∀ i, C.Hom (x i) (y i)) :
    C.comp (aMap D t2 f) (aRaw D α x) = C.comp (aRaw D α y) (aMap D t1 f) := by
  induction α with
  | id t =>
    show C.comp _ (C.id _) = C.comp (C.id _) _
    rw [C.comp_id, C.id_comp]
  | comp β α ihβ ihα =>
    show C.comp _ (C.comp (aRaw D β x) (aRaw D α x)) = C.comp (C.comp (aRaw D β y) (aRaw D α y)) _
    rw [C.comp_assoc, ihβ, ← C.comp_assoc, ihα, C.comp_assoc]
  | diamMap α β ihα ihβ =>
    show C.comp (D.diam.tenMap _ _) (D.diam.tenMap _ _) = C.comp (D.diam.tenMap _ _) (D.diam.tenMap _ _)
    rw [← D.diam.ten_comp, ← D.diam.ten_comp, ihα, ihβ]
  | starMap α β ihα ihβ =>
    show C.comp (D.star.tenMap _ _) (D.star.tenMap _ _) = C.comp (D.star.tenMap _ _) (D.star.tenMap _ _)
    rw [← D.star.ten_comp, ← D.star.ten_comp, ihα, ihβ]
  | assocD a b c => exact (D.diam.assoc_map _ _ _).symm
  | assocD_inv a b c =>
    have h := D.diam.assoc_map (aMap D a f) (aMap D b f) (aMap D c f)
    simp only [compE, eqE] at h
    have h2 := flipE _ _ _ _ h
    rw [← eqE, ← eqE] at h2
    exact h2
  | unitDL a => exact (D.diam.unit_left_map _).symm
  | unitDL_inv a =>
    have h := D.diam.unit_left_map (aMap D a f)
    simp only [compE, eqE] at h
    have h2 := flipE _ _ _ _ h
    rw [← eqE, ← eqE] at h2
    exact h2
  | unitDR a => exact (D.diam.unit_right_map _).symm
  | unitDR_inv a =>
    have h := D.diam.unit_right_map (aMap D a f)
    simp only [compE, eqE] at h
    have h2 := flipE _ _ _ _ h
    rw [← eqE, ← eqE] at h2
    exact h2
  | assocS a b c => exact (D.star.assoc_map _ _ _).symm
  | assocS_inv a b c =>
    have h := D.star.assoc_map (aMap D a f) (aMap D b f) (aMap D c f)
    simp only [compE, eqE] at h
    have h2 := flipE _ _ _ _ h
    rw [← eqE, ← eqE] at h2
    exact h2
  | unitSL a => exact (D.star.unit_left_map _).symm
  | unitSL_inv a =>
    have h := D.star.unit_left_map (aMap D a f)
    simp only [compE, eqE] at h
    have h2 := flipE _ _ _ _ h
    rw [← eqE, ← eqE] at h2
    exact h2
  | unitSR a => exact (D.star.unit_right_map _).symm
  | unitSR_inv a =>
    have h := D.star.unit_right_map (aMap D a f)
    simp only [compE, eqE] at h
    have h2 := flipE _ _ _ _ h
    rw [← eqE, ← eqE] at h2
    exact h2
  | interchange a b c d => exact D.zeta_nat _ _ _ _
  | deltaI =>
    show C.comp (D.star.tenMap (C.id _) (C.id _)) D.deltaI = C.comp D.deltaI (C.id _)
    rw [D.star.ten_id, C.id_comp, C.comp_id]
  | muJ =>
    show C.comp (C.id _) D.muJ = C.comp D.muJ (D.diam.tenMap (C.id _) (C.id _))
    rw [D.diam.ten_id, C.id_comp, C.comp_id]
  | iota =>
    show C.comp (C.id _) D.iota = C.comp D.iota (C.id _)
    rw [C.id_comp, C.comp_id]

end Alg3

theorem tenEE' {C : SmallCat} (M : StrictMonStr C) {A A' B B' : C.Obj}
    (h : A = A') (k : B = B') (h' : M.tenObj A B = M.tenObj A' B') :
    OMA.S_mo_467924.eqToHom h' =
      M.tenMap (OMA.S_mo_467924.eqToHom h) (OMA.S_mo_467924.eqToHom k) := by
  cases h; cases k
  show C.id _ = M.tenMap (C.id _) (C.id _)
  rw [M.ten_id]

theorem eqEq {C : SmallCat} {X Y Z W : C.Obj} (p : X = Y) (q : Y = Z) (r : X = W) (s : W = Z) :
    C.comp (OMA.S_mo_467924.eqToHom q) (OMA.S_mo_467924.eqToHom p) =
      C.comp (OMA.S_mo_467924.eqToHom s) (OMA.S_mo_467924.eqToHom r) := by
  subst p q r; cases s; rfl

theorem tenGen {C : SmallCat} (M : StrictMonStr C) {A1 A1' A2 A2' B1 B1' B2 B2' : C.Obj}
    (pa1 : A1' = A1) (pa2 : A2' = A2) (pb1 : B1' = B1) (pb2 : B2' = B2)
    (f' : C.Hom A1' A2') (f : C.Hom A1 A2) (g' : C.Hom B1' B2') (g : C.Hom B1 B2)
    (hf : C.comp (OMA.S_mo_467924.eqToHom pa2) f' = C.comp f (OMA.S_mo_467924.eqToHom pa1))
    (hg : C.comp (OMA.S_mo_467924.eqToHom pb2) g' = C.comp g (OMA.S_mo_467924.eqToHom pb1))
    (e : M.tenObj A2' B2' = M.tenObj A2 B2) (e' : M.tenObj A1' B1' = M.tenObj A1 B1) :
    C.comp (OMA.S_mo_467924.eqToHom e) (M.tenMap f' g') =
      C.comp (M.tenMap f g) (OMA.S_mo_467924.eqToHom e') := by
  subst pa1 pa2 pb1 pb2
  change C.comp (C.id _) f' = C.comp f (C.id _) at hf
  change C.comp (C.id _) g' = C.comp g (C.id _) at hg
  rw [C.id_comp, C.comp_id] at hf hg
  subst hf hg
  change C.comp (C.id _) _ = C.comp _ (C.id _)
  rw [C.id_comp, C.comp_id]

theorem zetaGen {C : SmallCat} (D : DuoidalStr C) {A A' B B' E E' F F' : C.Obj}
    (h1 : A' = A) (h2 : B' = B) (h3 : E' = E) (h4 : F' = F)
    (e : D.star.tenObj (D.diam.tenObj A' E') (D.diam.tenObj B' F') =
      D.star.tenObj (D.diam.tenObj A E) (D.diam.tenObj B F))
    (e' : D.diam.tenObj (D.star.tenObj A' B') (D.star.tenObj E' F') =
      D.diam.tenObj (D.star.tenObj A B) (D.star.tenObj E F)) :
    C.comp (OMA.S_mo_467924.eqToHom e) (D.zeta A' B' E' F') =
      C.comp (D.zeta A B E F) (OMA.S_mo_467924.eqToHom e') := by
  subst h1 h2 h3 h4
  change C.comp (C.id _) _ = C.comp _ (C.id _)
  rw [C.id_comp, C.comp_id]

section Alg4
variable {C : SmallCat} (D : DuoidalStr C)

theorem aRaw_subst {k n : Nat} {t1 t2 : DuoidTerm k} (α : DuoidCell t1 t2)
    (σ : Fin k → DuoidTerm n) (x : Fin n → C.Obj) :
    C.comp (OMA.S_mo_467924.eqToHom (aObj_subst D t2 σ x)) (aRaw D (α.subst σ) x) =
    C.comp (aRaw D α (fun i => aObj D (σ i) x)) (OMA.S_mo_467924.eqToHom (aObj_subst D t1 σ x)) := by
  induction α with
  | id t =>
    show C.comp _ (C.id _) = C.comp (C.id _) _
    rw [C.comp_id, C.id_comp]
  | comp β α ihβ ihα =>
    show C.comp _ (C.comp (aRaw D (β.subst σ) x) (aRaw D (α.subst σ) x)) =
      C.comp (C.comp (aRaw D β _) (aRaw D α _)) _
    rw [C.comp_assoc, ihβ, ← C.comp_assoc, ihα, C.comp_assoc]
  | @diamMap a1 a2 b1 b2 α β ihα ihβ =>
    exact tenGen D.diam (aObj_subst D a1 σ x) (aObj_subst D a2 σ x) (aObj_subst D b1 σ x)
      (aObj_subst D b2 σ x) _ _ _ _ ihα ihβ _ _
  | @starMap a1 a2 b1 b2 α β ihα ihβ =>
    exact tenGen D.star (aObj_subst D a1 σ x) (aObj_subst D a2 σ x) (aObj_subst D b1 σ x)
      (aObj_subst D b2 σ x) _ _ _ _ ihα ihβ _ _
  | assocD a b c =>
    exact eqEq _ _ _ _
  | assocD_inv a b c =>
    exact eqEq _ _ _ _
  | unitDL a =>
    exact eqEq _ _ _ _
  | unitDL_inv a =>
    exact eqEq _ _ _ _
  | unitDR a =>
    exact eqEq _ _ _ _
  | unitDR_inv a =>
    exact eqEq _ _ _ _
  | assocS a b c =>
    exact eqEq _ _ _ _
  | assocS_inv a b c =>
    exact eqEq _ _ _ _
  | unitSL a =>
    exact eqEq _ _ _ _
  | unitSL_inv a =>
    exact eqEq _ _ _ _
  | unitSR a =>
    exact eqEq _ _ _ _
  | unitSR_inv a =>
    exact eqEq _ _ _ _
  | interchange a b c d =>
    exact zetaGen D (aObj_subst D a σ x) (aObj_subst D b σ x) (aObj_subst D c σ x)
      (aObj_subst D d σ x) _ _
  | deltaI =>
    show C.comp (C.id _) D.deltaI = C.comp D.deltaI (C.id _)
    rw [C.id_comp, C.comp_id]
  | muJ =>
    show C.comp (C.id _) D.muJ = C.comp D.muJ (C.id _)
    rw [C.id_comp, C.comp_id]
  | iota =>
    show C.comp (C.id _) D.iota = C.comp D.iota (C.id _)
    rw [C.id_comp, C.comp_id]

end Alg4

def alg {C : SmallCat} (D : DuoidalStr C) : StrictDuoidAlg C where
  evalObj := aObj D
  evalMap := aMap D
  evalCell := aCell D
  evalMap_id := aMap_id D
  evalMap_comp := aMap_comp D
  evalObj_var := fun _ _ => rfl
  evalMap_var := by
    intro n i x y f
    show C.comp (C.id _) (f i) = C.comp (f i) (C.id _)
    rw [C.id_comp, C.comp_id]
  evalObj_subst := aObj_subst D
  evalMap_subst := by
    intro k n t σ x y f
    rw [eqE, eqE]
    exact aMap_subst D t σ f
  evalCell_id := fun _ _ => rfl
  evalCell_comp := fun _ _ _ => rfl
  evalCell_nat := by
    intro n t1 t2 α x y f
    induction α using Quot.ind with
    | mk α => exact aRaw_nat D α f
  evalCell_subst := fun α σ x => aRaw_subst D α σ x
  evalCell_diam := fun α β x => by
    show C.comp (C.id _) (D.diam.tenMap (aRaw D α x) (aRaw D β x)) =
      C.comp (D.diam.tenMap (C.comp (C.id _) (C.comp (aRaw D α x) (C.id _)))
        (C.comp (C.id _) (C.comp (aRaw D β x) (C.id _)))) (C.id _)
    simp only [C.id_comp, C.comp_id]
  evalCell_star := fun α β x => by
    show C.comp (C.id _) (D.star.tenMap (aRaw D α x) (aRaw D β x)) =
      C.comp (D.star.tenMap (C.comp (C.id _) (C.comp (aRaw D α x) (C.id _)))
        (C.comp (C.id _) (C.comp (aRaw D β x) (C.id _)))) (C.id _)
    simp only [C.id_comp, C.comp_id]
  strict_assocD_obj := fun _ _ _ _ => D.diam.assoc_obj _ _ _
  strict_assocD_cell := fun _ _ _ _ => rfl
  strict_assocD_inv_cell := fun _ _ _ _ => rfl
  strict_unitDL_obj := fun _ _ => D.diam.unit_left_obj _
  strict_unitDL_cell := fun _ _ => rfl
  strict_unitDL_inv_cell := fun _ _ => rfl
  strict_unitDR_obj := fun _ _ => D.diam.unit_right_obj _
  strict_unitDR_cell := fun _ _ => rfl
  strict_unitDR_inv_cell := fun _ _ => rfl
  strict_assocS_obj := fun _ _ _ _ => D.star.assoc_obj _ _ _
  strict_assocS_cell := fun _ _ _ _ => rfl
  strict_assocS_inv_cell := fun _ _ _ _ => rfl
  strict_unitSL_obj := fun _ _ => D.star.unit_left_obj _
  strict_unitSL_cell := fun _ _ => rfl
  strict_unitSL_inv_cell := fun _ _ => rfl
  strict_unitSR_obj := fun _ _ => D.star.unit_right_obj _
  strict_unitSR_cell := fun _ _ => rfl
  strict_unitSR_inv_cell := fun _ _ => rfl

/-! ## Read-off of a strict algebra -/

section RD
variable {C : SmallCat} (P : StrictDuoidAlg C)

def tD : DuoidTerm 2 := .diam (.var 0) (.var 1)
def tS : DuoidTerm 2 := .star (.var 0) (.var 1)

def fam2 {A B A' B' : C.Obj} (f : C.Hom A A') (g : C.Hom B B') :
    ∀ i : Fin 2, C.Hom (![A, B] i) (![A', B'] i) :=
  fun i => Fin.cases (motive := fun i => C.Hom (![A, B] i) (![A', B'] i)) f
    (fun j => Fin.cases (motive := fun j : Fin 1 => C.Hom (![A, B] j.succ) (![A', B'] j.succ)) g
      (fun k => k.elim0) j) i

def rdT (A B : C.Obj) : C.Obj := P.evalObj tD ![A, B]
def rdS (A B : C.Obj) : C.Obj := P.evalObj tS ![A, B]
def rdTm {A B A' B' : C.Obj} (f : C.Hom A A') (g : C.Hom B B') : C.Hom (rdT P A B) (rdT P A' B') :=
  P.evalMap tD (fam2 f g)
def rdSm {A B A' B' : C.Obj} (f : C.Hom A A') (g : C.Hom B B') : C.Hom (rdS P A B) (rdS P A' B') :=
  P.evalMap tS (fam2 f g)
def rdI : C.Obj := P.evalObj (.unitD : DuoidTerm 0) ![]
def rdJ : C.Obj := P.evalObj (.unitS : DuoidTerm 0) ![]

theorem evV {n : Nat} (i : Fin n) (x : Fin n → C.Obj) : P.evalObj (.var i) x = x i :=
  P.evalObj_var i x

theorem evD {n : Nat} (a b : DuoidTerm n) (x : Fin n → C.Obj) :
    P.evalObj (.diam a b) x = rdT P (P.evalObj a x) (P.evalObj b x) :=
  (P.evalObj_subst tD (pairTerm a b) x).trans
    (congrArg (P.evalObj tD) (funext fun i => by fin_cases i <;> rfl))

theorem evS {n : Nat} (a b : DuoidTerm n) (x : Fin n → C.Obj) :
    P.evalObj (.star a b) x = rdS P (P.evalObj a x) (P.evalObj b x) :=
  (P.evalObj_subst tS (pairTerm a b) x).trans
    (congrArg (P.evalObj tS) (funext fun i => by fin_cases i <;> rfl))

theorem evUD {n : Nat} (x : Fin n → C.Obj) : P.evalObj .unitD x = rdI P :=
  (P.evalObj_subst (.unitD : DuoidTerm 0) (fun i => i.elim0) x).trans
    (congrArg (P.evalObj .unitD) (funext fun i => i.elim0))

theorem evUS {n : Nat} (x : Fin n → C.Obj) : P.evalObj .unitS x = rdJ P :=
  (P.evalObj_subst (.unitS : DuoidTerm 0) (fun i => i.elim0) x).trans
    (congrArg (P.evalObj .unitS) (funext fun i => i.elim0))

theorem rdTassoc (A B E : C.Obj) : rdT P (rdT P A B) E = rdT P A (rdT P B E) := by
  have h := P.strict_assocD_obj (.var 0) (.var 1) (.var 2) ![A, B, E]
  simp only [evD, evV] at h
  exact h

theorem rdSassoc (A B E : C.Obj) : rdS P (rdS P A B) E = rdS P A (rdS P B E) := by
  have h := P.strict_assocS_obj (.var 0) (.var 1) (.var 2) ![A, B, E]
  simp only [evS, evV] at h
  exact h

theorem rdTul (A : C.Obj) : rdT P (rdI P) A = A := by
  have h := P.strict_unitDL_obj (.var 0) ![A]
  simp only [evD, evV, evUD] at h
  exact h

theorem rdTur (A : C.Obj) : rdT P A (rdI P) = A := by
  have h := P.strict_unitDR_obj (.var 0) ![A]
  simp only [evD, evV, evUD] at h
  exact h

theorem rdSul (A : C.Obj) : rdS P (rdJ P) A = A := by
  have h := P.strict_unitSL_obj (.var 0) ![A]
  simp only [evS, evV, evUS] at h
  exact h

theorem rdSur (A : C.Obj) : rdS P A (rdJ P) = A := by
  have h := P.strict_unitSR_obj (.var 0) ![A]
  simp only [evS, evV, evUS] at h
  exact h

def tZ1 : DuoidTerm 4 := .diam (.star (.var 0) (.var 1)) (.star (.var 2) (.var 3))
def tZ2 : DuoidTerm 4 := .star (.diam (.var 0) (.var 2)) (.diam (.var 1) (.var 3))

theorem evZ1 (A B E F : C.Obj) : P.evalObj tZ1 ![A, B, E, F] = rdT P (rdS P A B) (rdS P E F) := by
  simp only [tZ1, evD, evS, evV]; rfl

theorem evZ2 (A B E F : C.Obj) : P.evalObj tZ2 ![A, B, E, F] = rdS P (rdT P A E) (rdT P B F) := by
  simp only [tZ2, evD, evS, evV]; rfl

def cInt : DuoidHom tZ1 tZ2 := Quot.mk _ (.interchange (.var 0) (.var 1) (.var 2) (.var 3))

def rdZ (A B E F : C.Obj) : C.Hom (rdT P (rdS P A B) (rdS P E F)) (rdS P (rdT P A E) (rdT P B F)) :=
  C.comp (OMA.S_mo_467924.eqToHom (evZ2 P A B E F))
    (C.comp (P.evalCell (cInt) ![A, B, E, F]) (OMA.S_mo_467924.eqToHom (evZ1 P A B E F).symm))

theorem evDI : P.evalObj (.star .unitD .unitD : DuoidTerm 0) ![] = rdS P (rdI P) (rdI P) := by
  rw [evS]; rfl

theorem evMJ : P.evalObj (.diam .unitS .unitS : DuoidTerm 0) ![] = rdT P (rdJ P) (rdJ P) := by
  rw [evD]; rfl

def rdDI : C.Hom (rdI P) (rdS P (rdI P) (rdI P)) :=
  C.comp (OMA.S_mo_467924.eqToHom (evDI P)) (P.evalCell (Quot.mk _ .deltaI) ![])

def rdMJ : C.Hom (rdT P (rdJ P) (rdJ P)) (rdJ P) :=
  C.comp (P.evalCell (Quot.mk _ .muJ) ![]) (OMA.S_mo_467924.eqToHom (evMJ P).symm)

def rdIO : C.Hom (rdI P) (rdJ P) := P.evalCell (Quot.mk _ .iota) ![]

def rdRaw : RawD C where
  T := rdT P
  Tm := rdTm P
  I := rdI P
  S := rdS P
  Sm := rdSm P
  J := rdJ P
  z := rdZ P
  dI := rdDI P
  mJ := rdMJ P
  io := rdIO P
  Tassoc := rdTassoc P
  Tul := rdTul P
  Tur := rdTur P
  Sassoc := rdSassoc P
  Sul := rdSul P
  Sur := rdSur P

theorem hO {n : Nat} (t : DuoidTerm n) (x : Fin n → C.Obj) :
    P.evalObj t x = rObj (rdRaw P) t x := by
  induction t with
  | var i => exact evV P i x
  | unitD => exact evUD P x
  | unitS => exact evUS P x
  | diam a b iha ihb => exact (evD P a b x).trans (congrArg₂ (rdT P) iha ihb)
  | star a b iha ihb => exact (evS P a b x).trans (congrArg₂ (rdS P) iha ihb)

end RD

/-! ## HEq helpers -/

theorem hcomp {C : SmallCat} {X Y Z X' Y' Z' : C.Obj} (hx : X = X') (hy : Y = Y') (hz : Z = Z')
    {g : C.Hom Y Z} {f : C.Hom X Y} {g' : C.Hom Y' Z'} {f' : C.Hom X' Y'}
    (hg : HEq g g') (hf : HEq f f') : HEq (C.comp g f) (C.comp g' f') := by
  subst hx hy hz; cases hg; cases hf; rfl

theorem hid {C : SmallCat} {X X' : C.Obj} (h : X = X') : HEq (C.id X) (C.id X') := by
  subst h; rfl

theorem hE {C : SmallCat} {X Y X' Y' : C.Obj} (p : X = Y) (p' : X' = Y') (hx : X = X') :
    HEq (OMA.S_mo_467924.eqToHom p) (OMA.S_mo_467924.eqToHom p') := by
  subst hx; subst p; subst p'; rfl

theorem hL {C : SmallCat} {X Y Z : C.Obj} (p : Y = Z) (f : C.Hom X Y) :
    HEq (C.comp (OMA.S_mo_467924.eqToHom p) f) f := by
  subst p
  show HEq (C.comp (C.id _) f) f
  rw [C.id_comp]

theorem hR {C : SmallCat} {X Y Z : C.Obj} (p : X = Y) (f : C.Hom Y Z) :
    HEq (C.comp f (OMA.S_mo_467924.eqToHom p)) f := by
  subst p
  show HEq (C.comp f (C.id _)) f
  rw [C.comp_id]

theorem hEqn {C : SmallCat} {X Y X' Y' : C.Obj} (p : X = X') (q : Y = Y') (f : C.Hom X Y)
    (g : C.Hom X' Y')
    (h : C.comp (OMA.S_mo_467924.eqToHom q) f = C.comp g (OMA.S_mo_467924.eqToHom p)) :
    HEq f g := by
  subst p q
  change C.comp (C.id _) f = C.comp g (C.id _) at h
  rw [C.id_comp, C.comp_id] at h
  subst h; rfl

section RD2
variable {C : SmallCat} (P : StrictDuoidAlg C)

theorem PMcongr {n : Nat} (t : DuoidTerm n) {x1 y1 x2 y2 : Fin n → C.Obj} (hx : x1 = x2)
    (hy : y1 = y2) {f1 : ∀ i, C.Hom (x1 i) (y1 i)} {f2 : ∀ i, C.Hom (x2 i) (y2 i)}
    (hf : ∀ i, HEq (f1 i) (f2 i)) : HEq (P.evalMap t f1) (P.evalMap t f2) := by
  subst hx hy
  have : f1 = f2 := funext fun i => eq_of_heq (hf i)
  subst this; rfl

theorem PCcongr {n : Nat} {t1 t2 : DuoidTerm n} (α : DuoidHom t1 t2) {x1 x2 : Fin n → C.Obj}
    (hx : x1 = x2) : HEq (P.evalCell α x1) (P.evalCell α x2) := by
  subst hx; rfl

theorem TmCongr {A B A' B' A2 B2 A2' B2' : C.Obj} (h1 : A = A2) (h2 : B = B2) (h3 : A' = A2')
    (h4 : B' = B2') {f : C.Hom A A'} {g : C.Hom B B'} {f2 : C.Hom A2 A2'} {g2 : C.Hom B2 B2'}
    (hf : HEq f f2) (hg : HEq g g2) : HEq (rdTm P f g) (rdTm P f2 g2) := by
  subst h1 h2 h3 h4; cases hf; cases hg; rfl

theorem SmCongr {A B A' B' A2 B2 A2' B2' : C.Obj} (h1 : A = A2) (h2 : B = B2) (h3 : A' = A2')
    (h4 : B' = B2') {f : C.Hom A A'} {g : C.Hom B B'} {f2 : C.Hom A2 A2'} {g2 : C.Hom B2 B2'}
    (hf : HEq f f2) (hg : HEq g g2) : HEq (rdSm P f g) (rdSm P f2 g2) := by
  subst h1 h2 h3 h4; cases hf; cases hg; rfl

theorem hM {n : Nat} (t : DuoidTerm n) {x y : Fin n → C.Obj} (f : ∀ i, C.Hom (x i) (y i)) :
    HEq (P.evalMap t f) (rMap (rdRaw P) t f) := by
  induction t with
  | var i => exact hEqn (evV P i x) (evV P i y) _ _ (P.evalMap_var i f)
  | unitD =>
    refine (hEqn _ _ _ _ (P.evalMap_subst (.unitD : DuoidTerm 0) (fun i => i.elim0) f)).trans ?_
    refine (PMcongr P _ (funext fun i => i.elim0) (funext fun i => i.elim0)
      (f2 := fun i => C.id ((![] : Fin 0 → C.Obj) i)) (fun i => i.elim0)).trans ?_
    exact heq_of_eq (P.evalMap_id _ _)
  | unitS =>
    refine (hEqn _ _ _ _ (P.evalMap_subst (.unitS : DuoidTerm 0) (fun i => i.elim0) f)).trans ?_
    refine (PMcongr P _ (funext fun i => i.elim0) (funext fun i => i.elim0)
      (f2 := fun i => C.id ((![] : Fin 0 → C.Obj) i)) (fun i => i.elim0)).trans ?_
    exact heq_of_eq (P.evalMap_id _ _)
  | diam a b iha ihb =>
    refine (hEqn _ _ _ _ (P.evalMap_subst tD (pairTerm a b) f)).trans ?_
    refine (PMcongr P tD (funext fun i => by fin_cases i <;> rfl)
      (funext fun i => by fin_cases i <;> rfl)
      (f2 := fam2 (P.evalMap a f) (P.evalMap b f)) (fun i => by fin_cases i <;> exact HEq.rfl)).trans ?_
    exact TmCongr P (hO P a x) (hO P b x) (hO P a y) (hO P b y) iha ihb
  | star a b iha ihb =>
    refine (hEqn _ _ _ _ (P.evalMap_subst tS (pairTerm a b) f)).trans ?_
    refine (PMcongr P tS (funext fun i => by fin_cases i <;> rfl)
      (funext fun i => by fin_cases i <;> rfl)
      (f2 := fam2 (P.evalMap a f) (P.evalMap b f)) (fun i => by fin_cases i <;> exact HEq.rfl)).trans ?_
    exact SmCongr P (hO P a x) (hO P b x) (hO P a y) (hO P b y) iha ihb

theorem hC {n : Nat} {t1 t2 : DuoidTerm n} (α : DuoidCell t1 t2) (x : Fin n → C.Obj) :
    HEq (P.evalCell (Quot.mk _ α : DuoidHom t1 t2) x) (rRaw (rdRaw P) α x) := by
  induction α with
  | id t => rw [P.evalCell_id]; exact hid (hO P t x)
  | comp β α ihβ ihα =>
    rw [P.evalCell_comp]; exact hcomp (hO P _ x) (hO P _ x) (hO P _ x) ihβ ihα
  | @diamMap a1 a2 b1 b2 α β ihα ihβ =>
    refine (hEqn _ _ _ _ (P.evalCell_diam α β x)).trans ?_
    refine (PMcongr P tD (funext fun i => by fin_cases i <;> rfl)
      (funext fun i => by fin_cases i <;> rfl)
      (f2 := fam2 (P.evalCell (Quot.mk _ α) x) (P.evalCell (Quot.mk _ β) x)) ?_).trans ?_
    · intro i
      fin_cases i
      · exact (hL _ _).trans (hR _ _)
      · exact (hL _ _).trans (hR _ _)
    exact TmCongr P (hO P a1 x) (hO P b1 x) (hO P a2 x) (hO P b2 x) ihα ihβ
  | @starMap a1 a2 b1 b2 α β ihα ihβ =>
    refine (hEqn _ _ _ _ (P.evalCell_star α β x)).trans ?_
    refine (PMcongr P tS (funext fun i => by fin_cases i <;> rfl)
      (funext fun i => by fin_cases i <;> rfl)
      (f2 := fam2 (P.evalCell (Quot.mk _ α) x) (P.evalCell (Quot.mk _ β) x)) ?_).trans ?_
    · intro i
      fin_cases i
      · exact (hL _ _).trans (hR _ _)
      · exact (hL _ _).trans (hR _ _)
    exact SmCongr P (hO P a1 x) (hO P b1 x) (hO P a2 x) (hO P b2 x) ihα ihβ
  | assocD a b c => rw [P.strict_assocD_cell]; exact hE _ _ (hO P _ x)
  | assocD_inv a b c => rw [P.strict_assocD_inv_cell]; exact hE _ _ (hO P _ x)
  | unitDL a => rw [P.strict_unitDL_cell]; exact hE _ _ (hO P _ x)
  | unitDL_inv a => rw [P.strict_unitDL_inv_cell]; exact hE _ _ (hO P _ x)
  | unitDR a => rw [P.strict_unitDR_cell]; exact hE _ _ (hO P _ x)
  | unitDR_inv a => rw [P.strict_unitDR_inv_cell]; exact hE _ _ (hO P _ x)
  | assocS a b c => rw [P.strict_assocS_cell]; exact hE _ _ (hO P _ x)
  | assocS_inv a b c => rw [P.strict_assocS_inv_cell]; exact hE _ _ (hO P _ x)
  | unitSL a => rw [P.strict_unitSL_cell]; exact hE _ _ (hO P _ x)
  | unitSL_inv a => rw [P.strict_unitSL_inv_cell]; exact hE _ _ (hO P _ x)
  | unitSR a => rw [P.strict_unitSR_cell]; exact hE _ _ (hO P _ x)
  | unitSR_inv a => rw [P.strict_unitSR_inv_cell]; exact hE _ _ (hO P _ x)
  | interchange a b c d =>
    have h := P.evalCell_subst (.interchange (.var 0) (.var 1) (.var 2) (.var 3)) ![a, b, c, d] x
    refine (hEqn _ _ _ _ h).trans ?_
    refine (PCcongr P cInt (x2 := ![rObj (rdRaw P) a x, rObj (rdRaw P) b x,
      rObj (rdRaw P) c x, rObj (rdRaw P) d x]) (funext fun i => by
        fin_cases i
        · exact hO P a x
        · exact hO P b x
        · exact hO P c x
        · exact hO P d x)).trans ?_
    exact ((hL _ _).trans (hR _ _)).symm
  | deltaI =>
    have h := P.evalCell_subst (.deltaI : DuoidCell (.unitD : DuoidTerm 0) _) (fun i => i.elim0) x
    refine (hEqn _ _ _ _ h).trans ?_
    refine (PCcongr P _ (x2 := ![]) (funext fun i => i.elim0)).trans ?_
    exact (hL _ _).symm
  | muJ =>
    have h := P.evalCell_subst (.muJ : DuoidCell (.diam .unitS .unitS : DuoidTerm 0) _)
      (fun i => i.elim0) x
    refine (hEqn _ _ _ _ h).trans ?_
    refine (PCcongr P _ (x2 := ![]) (funext fun i => i.elim0)).trans ?_
    exact (hR _ _).symm
  | iota =>
    have h := P.evalCell_subst (.iota : DuoidCell (.unitD : DuoidTerm 0) _) (fun i => i.elim0) x
    refine (hEqn _ _ _ _ h).trans ?_
    exact PCcongr P _ (x2 := ![]) (funext fun i => i.elim0)

end RD2

section RD3
variable {C : SmallCat} (P : StrictDuoidAlg C)

theorem cellEq {n : Nat} {t1 t2 : DuoidTerm n} {α β : DuoidCell t1 t2} (h : DuoidCellEq α β)
    (x : Fin n → C.Obj) : rRaw (rdRaw P) α x = rRaw (rdRaw P) β x := by
  have e : (Quot.mk _ α : DuoidHom t1 t2) = Quot.mk _ β := Quot.sound h
  have := (hC P α x).symm.trans
    ((heq_of_eq (congrArg (fun q => P.evalCell q x) e)).trans (hC P β x))
  exact eq_of_heq this

theorem natR {n : Nat} {t1 t2 : DuoidTerm n} (α : DuoidCell t1 t2) {x y : Fin n → C.Obj}
    (f : ∀ i, C.Hom (x i) (y i)) :
    C.comp (rMap (rdRaw P) t2 f) (rRaw (rdRaw P) α x) =
      C.comp (rRaw (rdRaw P) α y) (rMap (rdRaw P) t1 f) := by
  have h := P.evalCell_nat (Quot.mk _ α) f
  apply eq_of_heq
  exact (hcomp (hO P t1 x) (hO P t2 x) (hO P t2 y) (hM P t2 f) (hC P α x)).symm.trans
    ((heq_of_eq h).trans (hcomp (hO P t1 x) (hO P t1 y) (hO P t2 y) (hC P α y) (hM P t1 f)))

def fam1 {A A' : C.Obj} (f : C.Hom A A') : ∀ i : Fin 1, C.Hom (![A] i) (![A'] i) :=
  fun i => Fin.cases (motive := fun i => C.Hom (![A] i) (![A'] i)) f (fun k => k.elim0) i

def fam3 {A B E A' B' E' : C.Obj} (f : C.Hom A A') (g : C.Hom B B') (h : C.Hom E E') :
    ∀ i : Fin 3, C.Hom (![A, B, E] i) (![A', B', E'] i) :=
  fun i => Fin.cases (motive := fun i => C.Hom (![A, B, E] i) (![A', B', E'] i)) f
    (fun j => Fin.cases (motive := fun j : Fin 2 => C.Hom (![A, B, E] j.succ) (![A', B', E'] j.succ)) g
      (fun k => Fin.cases
        (motive := fun k : Fin 1 => C.Hom (![A, B, E] k.succ.succ) (![A', B', E'] k.succ.succ)) h
        (fun l => l.elim0) k) j) i

def fam4 {A B E F A' B' E' F' : C.Obj} (f : C.Hom A A') (g : C.Hom B B') (h : C.Hom E E')
    (k : C.Hom F F') : ∀ i : Fin 4, C.Hom (![A, B, E, F] i) (![A', B', E', F'] i) :=
  fun i => Fin.cases (motive := fun i => C.Hom (![A, B, E, F] i) (![A', B', E', F'] i)) f
    (fun j => Fin.cases
      (motive := fun j : Fin 3 => C.Hom (![A, B, E, F] j.succ) (![A', B', E', F'] j.succ)) g
      (fun j2 => Fin.cases
        (motive := fun j2 : Fin 2 =>
          C.Hom (![A, B, E, F] j2.succ.succ) (![A', B', E', F'] j2.succ.succ)) h
        (fun j3 => Fin.cases
          (motive := fun j3 : Fin 1 =>
            C.Hom (![A, B, E, F] j3.succ.succ.succ) (![A', B', E', F'] j3.succ.succ.succ)) k
          (fun l => l.elim0) j3) j2) j) i

theorem rdTm_id (A B : C.Obj) : rdTm P (C.id A) (C.id B) = C.id (rdT P A B) := by
  have e : fam2 (C.id A) (C.id B) = fun i => C.id ((![A, B] : Fin 2 → C.Obj) i) :=
    funext fun i => by fin_cases i <;> rfl
  unfold rdTm; rw [e]; exact P.evalMap_id _ _

theorem rdSm_id (A B : C.Obj) : rdSm P (C.id A) (C.id B) = C.id (rdS P A B) := by
  have e : fam2 (C.id A) (C.id B) = fun i => C.id ((![A, B] : Fin 2 → C.Obj) i) :=
    funext fun i => by fin_cases i <;> rfl
  unfold rdSm; rw [e]; exact P.evalMap_id _ _

theorem rdTm_comp {A B A' B' A'' B'' : C.Obj} (f2 : C.Hom A' A'') (f1 : C.Hom A A')
    (g2 : C.Hom B' B'') (g1 : C.Hom B B') :
    rdTm P (C.comp f2 f1) (C.comp g2 g1) = C.comp (rdTm P f2 g2) (rdTm P f1 g1) := by
  have e : fam2 (C.comp f2 f1) (C.comp g2 g1) = fun i => C.comp (fam2 f2 g2 i) (fam2 f1 g1 i) :=
    funext fun i => by fin_cases i <;> rfl
  unfold rdTm; rw [e]; exact P.evalMap_comp _ _ _

theorem rdSm_comp {A B A' B' A'' B'' : C.Obj} (f2 : C.Hom A' A'') (f1 : C.Hom A A')
    (g2 : C.Hom B' B'') (g1 : C.Hom B B') :
    rdSm P (C.comp f2 f1) (C.comp g2 g1) = C.comp (rdSm P f2 g2) (rdSm P f1 g1) := by
  have e : fam2 (C.comp f2 f1) (C.comp g2 g1) = fun i => C.comp (fam2 f2 g2 i) (fam2 f1 g1 i) :=
    funext fun i => by fin_cases i <;> rfl
  unfold rdSm; rw [e]; exact P.evalMap_comp _ _ _

def rdMonD : StrictMonStr C where
  tenObj := rdT P
  tenMap := fun f g => rdTm P f g
  unit := rdI P
  ten_id := rdTm_id P
  ten_comp := rdTm_comp P
  assoc_obj := rdTassoc P
  unit_left_obj := rdTul P
  unit_right_obj := rdTur P
  assoc_map := fun f g h => by
    have e := natR P (.assocD (.var 0) (.var 1) (.var 2)) (fam3 f g h); exact e.symm
  unit_left_map := fun f => by have e := natR P (.unitDL (.var 0)) (fam1 f); exact e.symm
  unit_right_map := fun f => by have e := natR P (.unitDR (.var 0)) (fam1 f); exact e.symm

def rdMonS : StrictMonStr C where
  tenObj := rdS P
  tenMap := fun f g => rdSm P f g
  unit := rdJ P
  ten_id := rdSm_id P
  ten_comp := rdSm_comp P
  assoc_obj := rdSassoc P
  unit_left_obj := rdSul P
  unit_right_obj := rdSur P
  assoc_map := fun f g h => by
    have e := natR P (.assocS (.var 0) (.var 1) (.var 2)) (fam3 f g h); exact e.symm
  unit_left_map := fun f => by have e := natR P (.unitSL (.var 0)) (fam1 f); exact e.symm
  unit_right_map := fun f => by have e := natR P (.unitSR (.var 0)) (fam1 f); exact e.symm

def rd : DuoidalStr C where
  diam := rdMonD P
  star := rdMonS P
  zeta := rdZ P
  deltaI := rdDI P
  muJ := rdMJ P
  iota := rdIO P
  zeta_nat := fun f g h k =>
    natR P (.interchange (.var 0) (.var 1) (.var 2) (.var 3)) (fam4 f g h k)
  zeta_assoc_diam := fun A B D E F G => by
    have e := cellEq P (DuoidCellEq.zeta_assoc_diam (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5))
      ![A, B, D, E, F, G]
    exact e
  zeta_assoc_star := fun A B D A' B' D' => by
    have e := cellEq P (DuoidCellEq.zeta_assoc_star (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5))
      ![A, B, D, A', B', D']
    exact e
  zeta_unit_diam_left := fun A B => by
    have e := cellEq P (DuoidCellEq.zeta_unit_diam_left (.var 0) (.var 1)) ![A, B]
    exact e
  zeta_unit_diam_right := fun A B => by
    have e := cellEq P (DuoidCellEq.zeta_unit_diam_right (.var 0) (.var 1)) ![A, B]
    exact e
  zeta_unit_star_left := fun A B => by
    have e := cellEq P (DuoidCellEq.zeta_unit_star_left (.var 0) (.var 1)) ![A, B]
    exact e
  zeta_unit_star_right := fun A B => by
    have e := cellEq P (DuoidCellEq.zeta_unit_star_right (.var 0) (.var 1)) ![A, B]
    exact e
  muJ_assoc := cellEq P (DuoidCellEq.muJ_assoc (n := 0)) ![]
  muJ_unit_left := cellEq P (DuoidCellEq.muJ_unit_left (n := 0)) ![]
  muJ_unit_right := cellEq P (DuoidCellEq.muJ_unit_right (n := 0)) ![]
  deltaI_coassoc := cellEq P (DuoidCellEq.deltaI_coassoc (n := 0)) ![]
  deltaI_counit_left := cellEq P (DuoidCellEq.deltaI_counit_left (n := 0)) ![]
  deltaI_counit_right := cellEq P (DuoidCellEq.deltaI_counit_right (n := 0)) ![]

end RD3

theorem DS_ext {C : SmallCat} {D1 D2 : DuoidalStr C} (h1 : D1.diam = D2.diam)
    (h2 : D1.star = D2.star) (hz : HEq D1.zeta D2.zeta) (hd : HEq D1.deltaI D2.deltaI)
    (hm : HEq D1.muJ D2.muJ) (hi : HEq D1.iota D2.iota) : D1 = D2 := by
  cases D1; cases D2
  cases h1; cases h2; cases hz; cases hd; cases hm; cases hi; rfl

theorem left_inv {C : SmallCat} (D : DuoidalStr C) : rd (alg D) = D := by
  apply DS_ext
  · rfl
  · rfl
  · apply heq_of_eq
    funext A B E F
    show C.comp (C.id _) (C.comp (D.zeta A B E F) (C.id _)) = _
    rw [C.id_comp, C.comp_id]
  · apply heq_of_eq
    show C.comp (C.id _) D.deltaI = _
    rw [C.id_comp]
  · apply heq_of_eq
    show C.comp D.muJ (C.id _) = _
    rw [C.comp_id]
  · rfl

theorem SDA_ext {C : SmallCat} {P Q : StrictDuoidAlg C}
    (ho : ∀ (n : Nat) (t : DuoidTerm n) (x : Fin n → C.Obj), P.evalObj t x = Q.evalObj t x)
    (hm : ∀ (n : Nat) (t : DuoidTerm n) (x y : Fin n → C.Obj) (f : ∀ i, C.Hom (x i) (y i)),
      HEq (P.evalMap t f) (Q.evalMap t f))
    (hc : ∀ (n : Nat) (t1 t2 : DuoidTerm n) (α : DuoidCell t1 t2) (x : Fin n → C.Obj),
      HEq (P.evalCell (Quot.mk _ α : DuoidHom t1 t2) x) (Q.evalCell (Quot.mk _ α) x)) :
    P = Q := by
  cases P with
  | mk eo1 em1 ec1 =>
  cases Q with
  | mk eo2 em2 ec2 =>
  have e1 : @eo1 = @eo2 := by
    funext n t x; exact ho n t x
  subst e1
  have e2 : @em1 = @em2 := by
    funext n t x y f; exact eq_of_heq (hm n t x y f)
  subst e2
  have e3 : @ec1 = @ec2 := by
    funext n t1 t2 α x
    induction α using Quot.ind with
    | mk α => exact eq_of_heq (hc n t1 t2 α x)
  subst e3
  rfl

theorem right_inv {C : SmallCat} (P : StrictDuoidAlg C) : alg (rd P) = P := by
  symm
  apply SDA_ext
  · intro n t x; exact hO P t x
  · intro n t x y f; exact hM P t f
  · intro n t1 t2 α x; exact hC P α x

def bijSDA (C : SmallCat) : Bijection (DuoidalStr C) (StrictDuoidAlg C) where
  toFun := alg
  invFun := rd
  left_inv := left_inv
  right_inv := right_inv

end OMA.S_mo_467924.Pf

open OMA.S_mo_467924.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_467924.main :=
  ⟨fun C => ⟨⟨bijLax C⟩, ⟨bijOplax C⟩⟩,
   ⟨partLin.1, partLin.2.1, partLin.2.2.1, partLin.2.2.2.1, partLin.2.2.2.2.1, partLin.2.2.2.2.2,
     fun C => ⟨bijSDA C⟩⟩,
   ⟨fun D h => partStrict D h, fun D N => partNI D N⟩,
   partBool⟩
