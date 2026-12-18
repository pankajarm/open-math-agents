import OMAStatements.S_mo_498509
import Mathlib

-- Credit: @pankajarm

open OMA.S_mo_498509

namespace OMA498509H

section Adj

variable {C D : Cat} {L : Functor C D} {R : Functor D C}

def eta (adj : Adjunction L R) (A : C.Obj) : C.Hom A (R.obj (L.obj A)) := adj.unit.app A

def eps (adj : Adjunction L R) (B : D.Obj) : D.Hom (L.obj (R.obj B)) B := adj.counit.app B

theorem unit_nat (adj : Adjunction L R) {A A' : C.Obj} (f : C.Hom A A') :
    C.comp (R.map (L.map f)) (eta adj A) = C.comp (eta adj A') f :=
  adj.unit.naturality f

theorem counit_nat (adj : Adjunction L R) {B B' : D.Obj} (g : D.Hom B B') :
    D.comp g (eps adj B) = D.comp (eps adj B') (L.map (R.map g)) :=
  adj.counit.naturality g

theorem left_tri (adj : Adjunction L R) (A : C.Obj) :
    D.comp (eps adj (L.obj A)) (L.map (eta adj A)) = D.id (L.obj A) :=
  adj.left_triangle A

theorem right_tri (adj : Adjunction L R) (B : D.Obj) :
    C.comp (R.map (eps adj B)) (eta adj (R.obj B)) = C.id (R.obj B) :=
  adj.right_triangle B

def flat (adj : Adjunction L R) {A : C.Obj} {B : D.Obj} (φ : C.Hom A (R.obj B)) :
    D.Hom (L.obj A) B :=
  D.comp (eps adj B) (L.map φ)

def sharp (adj : Adjunction L R) {A : C.Obj} {B : D.Obj} (ψ : D.Hom (L.obj A) B) :
    C.Hom A (R.obj B) :=
  C.comp (R.map ψ) (eta adj A)

theorem flat_sharp (adj : Adjunction L R) {A : C.Obj} {B : D.Obj} (ψ : D.Hom (L.obj A) B) :
    flat adj (sharp adj ψ) = ψ := by
  unfold flat sharp
  rw [L.map_comp, ← D.comp_assoc, ← counit_nat, D.comp_assoc]
  rw [left_tri, D.comp_id]

theorem sharp_flat (adj : Adjunction L R) {A : C.Obj} {B : D.Obj} (φ : C.Hom A (R.obj B)) :
    sharp adj (flat adj φ) = φ := by
  unfold flat sharp
  rw [R.map_comp, C.comp_assoc, unit_nat, ← C.comp_assoc]
  rw [right_tri, C.id_comp]

theorem sharp_comp_L (adj : Adjunction L R) {A A' : C.Obj} {B : D.Obj}
    (ψ : D.Hom (L.obj A) B) (a : C.Hom A' A) :
    sharp adj (D.comp ψ (L.map a)) = C.comp (sharp adj ψ) a := by
  unfold sharp
  rw [R.map_comp, C.comp_assoc, unit_nat, C.comp_assoc]

theorem sharp_post (adj : Adjunction L R) {A : C.Obj} {B B' : D.Obj}
    (b : D.Hom B B') (ψ : D.Hom (L.obj A) B) :
    sharp adj (D.comp b ψ) = C.comp (R.map b) (sharp adj ψ) := by
  unfold sharp
  rw [R.map_comp, C.comp_assoc]

theorem flat_comp (adj : Adjunction L R) {A A' : C.Obj} {B : D.Obj}
    (φ : C.Hom A (R.obj B)) (a : C.Hom A' A) :
    flat adj (C.comp φ a) = D.comp (flat adj φ) (L.map a) := by
  unfold flat
  rw [L.map_comp, D.comp_assoc]

theorem flat_post (adj : Adjunction L R) {A : C.Obj} {B B' : D.Obj}
    (b : D.Hom B B') (φ : C.Hom A (R.obj B)) :
    flat adj (C.comp (R.map b) φ) = D.comp b (flat adj φ) := by
  unfold flat
  rw [L.map_comp, ← D.comp_assoc, ← counit_nat, D.comp_assoc]

theorem flat_inj (adj : Adjunction L R) {A : C.Obj} {B : D.Obj} (φ φ' : C.Hom A (R.obj B))
    (h : flat adj φ = flat adj φ') : φ = φ' := by
  rw [← sharp_flat adj φ, h, sharp_flat]

end Adj


section KS

variable {CX CY CX' CY' : Cat}
  {f_shriek : Functor CY CX} {f_upper : Functor CX CY}
  {f'_shriek : Functor CY' CX'} {f'_upper : Functor CX' CY'}
  {g_inv : Functor CX CX'} {g'_inv : Functor CY CY'}

def gam (γ : NatTrans (compFunctor f'_shriek g'_inv) (compFunctor g_inv f_shriek)) (Y : CY.Obj) :
    CX'.Hom (f'_shriek.obj (g'_inv.obj Y)) (g_inv.obj (f_shriek.obj Y)) := γ.app Y

theorem gam_nat (γ : NatTrans (compFunctor f'_shriek g'_inv) (compFunctor g_inv f_shriek))
    {Y Y' : CY.Obj} (h : CY.Hom Y Y') :
    CX'.comp (g_inv.map (f_shriek.map h)) (gam γ Y) =
      CX'.comp (gam γ Y') (f'_shriek.map (g'_inv.map h)) := γ.naturality h

def ksA (adj_f : Adjunction f_shriek f_upper)
    (γ : NatTrans (compFunctor f'_shriek g'_inv) (compFunctor g_inv f_shriek)) (X : CX.Obj) :
    CX'.Hom (f'_shriek.obj (g'_inv.obj (f_upper.obj X))) (g_inv.obj X) :=
  CX'.comp (g_inv.map (eps adj_f X)) (gam γ (f_upper.obj X))

theorem ks_eq (adj_f : Adjunction f_shriek f_upper) (adj_f' : Adjunction f'_shriek f'_upper)
    (γ : NatTrans (compFunctor f'_shriek g'_inv) (compFunctor g_inv f_shriek)) (X : CX.Obj) :
    ksMorphismApp adj_f adj_f' γ X = sharp adj_f' (ksA adj_f γ X) := by
  show CY'.comp (f'_upper.map (g_inv.map (eps adj_f X)))
    (CY'.comp (f'_upper.map (gam γ _)) (eta adj_f' _)) = _
  unfold sharp ksA
  rw [f'_upper.map_comp, CY'.comp_assoc]

theorem ksA_nat (adj_f : Adjunction f_shriek f_upper)
    (γ : NatTrans (compFunctor f'_shriek g'_inv) (compFunctor g_inv f_shriek))
    {X Y : CX.Obj} (h : CX.Hom X Y) :
    CX'.comp (g_inv.map h) (ksA adj_f γ X) =
      CX'.comp (ksA adj_f γ Y) (f'_shriek.map (g'_inv.map (f_upper.map h))) := by
  unfold ksA
  rw [← CX'.comp_assoc, ← g_inv.map_comp, counit_nat, g_inv.map_comp, CX'.comp_assoc,
    gam_nat, ← CX'.comp_assoc]

def muNat (adj_f : Adjunction f_shriek f_upper) (adj_f' : Adjunction f'_shriek f'_upper)
    (γ : NatTrans (compFunctor f'_shriek g'_inv) (compFunctor g_inv f_shriek)) :
    NatTrans (compFunctor g'_inv f_upper) (compFunctor f'_upper g_inv) where
  app X := ksMorphismApp adj_f adj_f' γ X
  naturality := by
    intro X Y h
    show CY'.comp (f'_upper.map (g_inv.map h)) (ksMorphismApp adj_f adj_f' γ X) =
      CY'.comp (ksMorphismApp adj_f adj_f' γ Y) (g'_inv.map (f_upper.map h))
    rw [ks_eq, ks_eq, ← sharp_post, ← sharp_comp_L, ksA_nat]

theorem pillar1 (adj_f : Adjunction f_shriek f_upper) (adj_f' : Adjunction f'_shriek f'_upper)
    (γ : NatTrans (compFunctor f'_shriek g'_inv) (compFunctor g_inv f_shriek)) :
    ∃ μ : NatTrans (compFunctor g'_inv f_upper) (compFunctor f'_upper g_inv),
        (∀ X, μ.app X = ksMorphismApp adj_f adj_f' γ X) ∧
        (∀ X, CX'.comp (adj_f'.counit.app (g_inv.obj X)) (f'_shriek.map (μ.app X)) =
          CX'.comp (g_inv.map (adj_f.counit.app X)) (γ.app (f_upper.obj X))) ∧
        (∀ (ν : NatTrans (compFunctor g'_inv f_upper) (compFunctor f'_upper g_inv)),
          (∀ X, CX'.comp (adj_f'.counit.app (g_inv.obj X)) (f'_shriek.map (ν.app X)) =
            CX'.comp (g_inv.map (adj_f.counit.app X)) (γ.app (f_upper.obj X))) →
          ∀ X, ν.app X = μ.app X) := by
  refine ⟨muNat adj_f adj_f' γ, fun X => rfl, fun X => ?_, fun ν hν X => ?_⟩
  · show flat adj_f' (ksMorphismApp adj_f adj_f' γ X) = ksA adj_f γ X
    rw [ks_eq, flat_sharp]
  · have h : flat adj_f' (ν.app X) = ksA adj_f γ X := hν X
    show ν.app X = ksMorphismApp adj_f adj_f' γ X
    rw [ks_eq, ← h]
    exact (sharp_flat adj_f' (B := g_inv.obj X) (ν.app X)).symm

end KS


theorem abHom_ext {A B : AbGrp} (f g : AbHom A B) (h : ∀ a, f.toFun a = g.toFun a) : f = g := by
  cases f; cases g; congr; funext a; exact h a

theorem sierpHom_ext {F G : SierpSheaf} (φ ψ : SierpHom F G) (h1 : φ.mapC = ψ.mapC)
    (h2 : φ.mapO = ψ.mapO) : φ = ψ := by
  cases φ; cases ψ; cases h1; cases h2; rfl

def zeroHom (A B : AbGrp) : AbHom A B :=
  ⟨fun _ => B.zero, fun _ _ => (B.zero_add B.zero).symm, rfl⟩

def iUnit : NatTrans (idFunctor AbCat) (compFunctor iUpper iShriek) where
  app M := (⟨fun x => ⟨x, rfl⟩, fun _ _ => rfl, rfl⟩ : AbHom M (kerAbGrp (iShriek.obj M).res))
  naturality := fun _ => rfl

def iCounit : NatTrans (compFunctor iShriek iUpper) (idFunctor SierpCat) where
  app F := (⟨⟨fun x => x.1, fun _ _ => rfl, rfl⟩, zeroHom _ _, fun x => x.2⟩ :
    SierpHom (iShriek.obj (iUpper.obj F)) F)
  naturality := by
    intro F G φ
    apply sierpHom_ext
    · rfl
    · apply abHom_ext
      intro a
      exact φ.mapO.map_zero

def adjI : Adjunction iShriek iUpper where
  unit := iUnit
  counit := iCounit
  left_triangle := fun _ => rfl
  right_triangle := fun _ => rfl

def adjId : Adjunction (idFunctor AbCat) (idFunctor AbCat) where
  unit := ⟨fun M => AbCat.id M, fun _ => rfl⟩
  counit := ⟨fun M => AbCat.id M, fun _ => rfl⟩
  left_triangle := fun _ => rfl
  right_triangle := fun _ => rfl

def betaI : NatIso (compFunctor iInv iShriek) (compFunctor (idFunctor AbCat) (idFunctor AbCat)) where
  hom := ⟨fun M => AbCat.id M, fun _ => rfl⟩
  inv := ⟨fun M => AbCat.id M, fun _ => rfl⟩
  inv_hom := fun _ => rfl
  hom_inv := fun _ => rfl

theorem pillar2 :
    (∃ (adj_i : Adjunction iShriek iUpper)
      (adj_id : Adjunction (idFunctor AbCat) (idFunctor AbCat))
      (β : NatIso (compFunctor iInv iShriek) (compFunctor (idFunctor AbCat) (idFunctor AbCat))),
      (∀ (F : SierpSheaf) (x : (kerAbGrp F.res).Carrier),
        (ksMorphismApp adj_i adj_id β.inv F).toFun x = x.1) ∧
      (¬ ∃ ψ : AbHom (iInv.obj constZSheaf) (iUpper.obj constZSheaf),
        AbCat.comp (ksMorphismApp adj_i adj_id β.inv constZSheaf) ψ =
          AbCat.id (iInv.obj constZSheaf))) := by
  refine ⟨adjI, adjId, betaI, fun F x => rfl, ?_⟩
  rintro ⟨ψ, hψ⟩
  have h1 := congrArg (fun h : AbHom intAbGrp intAbGrp => h.toFun (1 : Int)) hψ
  have h2 := (ψ.toFun (1 : Int)).2
  change (ψ.toFun (1 : Int)).1 = (1 : Int) at h1
  change (ψ.toFun (1 : Int)).1 = (0 : Int) at h2
  rw [h1] at h2
  have h3 : (1 : Int) = 0 := h2
  omega


section Comp

variable {CX CY CZ : Cat}
  {f_shriek : Functor CY CX} {f_upper : Functor CX CY}
  {h_shriek : Functor CZ CY} {h_upper : Functor CY CZ}

def adjComp (adj_f : Adjunction f_shriek f_upper) (adj_h : Adjunction h_shriek h_upper) :
    Adjunction (compFunctor f_shriek h_shriek) (compFunctor h_upper f_upper) where
  unit := {
    app := fun Z => CZ.comp (h_upper.map (eta adj_f (h_shriek.obj Z))) (eta adj_h Z)
    naturality := by
      intro Z Z' a
      show CZ.comp (h_upper.map (f_upper.map (f_shriek.map (h_shriek.map a))))
          (CZ.comp (h_upper.map (eta adj_f (h_shriek.obj Z))) (eta adj_h Z)) =
        CZ.comp (CZ.comp (h_upper.map (eta adj_f (h_shriek.obj Z'))) (eta adj_h Z')) a
      rw [← CZ.comp_assoc, ← h_upper.map_comp, unit_nat adj_f, h_upper.map_comp, CZ.comp_assoc,
        unit_nat adj_h, ← CZ.comp_assoc] }
  counit := {
    app := fun X => CX.comp (eps adj_f X) (f_shriek.map (eps adj_h (f_upper.obj X)))
    naturality := by
      intro X X' b
      show CX.comp b (CX.comp (eps adj_f X) (f_shriek.map (eps adj_h (f_upper.obj X)))) =
        CX.comp (CX.comp (eps adj_f X') (f_shriek.map (eps adj_h (f_upper.obj X'))))
          (f_shriek.map (h_shriek.map (h_upper.map (f_upper.map b))))
      rw [← CX.comp_assoc, counit_nat adj_f, CX.comp_assoc, ← f_shriek.map_comp,
        counit_nat adj_h, f_shriek.map_comp, ← CX.comp_assoc] }
  left_triangle := by
    intro Z
    show CX.comp (CX.comp (eps adj_f (f_shriek.obj (h_shriek.obj Z)))
        (f_shriek.map (eps adj_h (f_upper.obj (f_shriek.obj (h_shriek.obj Z))))))
      (f_shriek.map (h_shriek.map
        (CZ.comp (h_upper.map (eta adj_f (h_shriek.obj Z))) (eta adj_h Z)))) =
      CX.id (f_shriek.obj (h_shriek.obj Z))
    rw [h_shriek.map_comp, f_shriek.map_comp, CX.comp_assoc, ← CX.comp_assoc
      (f_shriek.map (eps adj_h _)), ← f_shriek.map_comp, ← counit_nat adj_h,
      f_shriek.map_comp, CX.comp_assoc (f_shriek.map (eta adj_f _)), ← CX.comp_assoc (eps adj_f _), left_tri, CX.id_comp, ← f_shriek.map_comp, left_tri,
      f_shriek.map_id]
  right_triangle := by
    intro X
    show CZ.comp (h_upper.map (f_upper.map
        (CX.comp (eps adj_f X) (f_shriek.map (eps adj_h (f_upper.obj X))))))
      (CZ.comp (h_upper.map (eta adj_f (h_shriek.obj (h_upper.obj (f_upper.obj X)))))
        (eta adj_h (h_upper.obj (f_upper.obj X)))) =
      CZ.id (h_upper.obj (f_upper.obj X))
    rw [f_upper.map_comp, h_upper.map_comp, CZ.comp_assoc, ← CZ.comp_assoc
      (h_upper.map (f_upper.map (f_shriek.map _))), ← h_upper.map_comp, unit_nat adj_f,
      h_upper.map_comp, CZ.comp_assoc, right_tri, ← CZ.comp_assoc, ← h_upper.map_comp,
      right_tri, h_upper.map_id, CZ.id_comp]

theorem eps_comp (adj_f : Adjunction f_shriek f_upper) (adj_h : Adjunction h_shriek h_upper)
    (X : CX.Obj) : eps (adjComp adj_f adj_h) X =
      CX.comp (eps adj_f X) (f_shriek.map (eps adj_h (f_upper.obj X))) := rfl

theorem sharp_compAdj (adj_f : Adjunction f_shriek f_upper) (adj_h : Adjunction h_shriek h_upper)
    {Z : CZ.Obj} {X : CX.Obj} (ψ : CX.Hom (f_shriek.obj (h_shriek.obj Z)) X) :
    sharp (adjComp adj_f adj_h) (L := compFunctor f_shriek h_shriek) (A := Z) ψ =
      sharp adj_h (sharp adj_f ψ) := by
  show CZ.comp (h_upper.map (f_upper.map ψ))
    (CZ.comp (h_upper.map (eta adj_f (h_shriek.obj Z))) (eta adj_h Z)) = _
  unfold sharp
  rw [h_upper.map_comp, CZ.comp_assoc]

end Comp


section Paste

variable {CX CY CZ CX' CY' CZ' : Cat}
  {f_shriek : Functor CY CX} {f_upper : Functor CX CY}
  {h_shriek : Functor CZ CY} {h_upper : Functor CY CZ}
  {f'_shriek : Functor CY' CX'} {f'_upper : Functor CX' CY'}
  {h'_shriek : Functor CZ' CY'} {h'_upper : Functor CY' CZ'}
  {g_inv : Functor CX CX'} {g'_inv : Functor CY CY'} {g''_inv : Functor CZ CZ'}

def gamComp (γ_f : NatTrans (compFunctor f'_shriek g'_inv) (compFunctor g_inv f_shriek))
    (γ_h : NatTrans (compFunctor h'_shriek g''_inv) (compFunctor g'_inv h_shriek)) :
    NatTrans (compFunctor (compFunctor f'_shriek h'_shriek) g''_inv)
      (compFunctor g_inv (compFunctor f_shriek h_shriek)) where
  app Z := CX'.comp (gam γ_f (h_shriek.obj Z)) (f'_shriek.map (gam γ_h Z))
  naturality := by
    intro Z Z' a
    show CX'.comp (g_inv.map (f_shriek.map (h_shriek.map a)))
        (CX'.comp (gam γ_f (h_shriek.obj Z)) (f'_shriek.map (gam γ_h Z))) =
      CX'.comp (CX'.comp (gam γ_f (h_shriek.obj Z')) (f'_shriek.map (gam γ_h Z')))
        (f'_shriek.map (h'_shriek.map (g''_inv.map a)))
    rw [← CX'.comp_assoc, gam_nat, CX'.comp_assoc, ← f'_shriek.map_comp, gam_nat,
      f'_shriek.map_comp, ← CX'.comp_assoc]

theorem gam_gamComp (γ_f : NatTrans (compFunctor f'_shriek g'_inv) (compFunctor g_inv f_shriek))
    (γ_h : NatTrans (compFunctor h'_shriek g''_inv) (compFunctor g'_inv h_shriek)) (Z : CZ.Obj) :
    gam (f'_shriek := compFunctor f'_shriek h'_shriek) (f_shriek := compFunctor f_shriek h_shriek)
      (gamComp γ_f γ_h) Z = CX'.comp (gam γ_f (h_shriek.obj Z)) (f'_shriek.map (gam γ_h Z)) := rfl

theorem ksA_comp (adj_f : Adjunction f_shriek f_upper) (adj_h : Adjunction h_shriek h_upper)
    (γ_f : NatTrans (compFunctor f'_shriek g'_inv) (compFunctor g_inv f_shriek))
    (γ_h : NatTrans (compFunctor h'_shriek g''_inv) (compFunctor g'_inv h_shriek)) (X : CX.Obj) :
    ksA (adjComp adj_f adj_h) (gamComp γ_f γ_h) X =
      CX'.comp (ksA adj_f γ_f X) (f'_shriek.map (ksA adj_h γ_h (f_upper.obj X))) := by
  show CX'.comp (g_inv.map (CX.comp (eps adj_f X) (f_shriek.map (eps adj_h (f_upper.obj X)))))
      (CX'.comp (gam γ_f (h_shriek.obj (h_upper.obj (f_upper.obj X))))
        (f'_shriek.map (gam γ_h (h_upper.obj (f_upper.obj X))))) =
    CX'.comp (CX'.comp (g_inv.map (eps adj_f X)) (gam γ_f (f_upper.obj X)))
      (f'_shriek.map (CY'.comp (g'_inv.map (eps adj_h (f_upper.obj X)))
        (gam γ_h (h_upper.obj (f_upper.obj X)))))
  rw [g_inv.map_comp, CX'.comp_assoc, ← CX'.comp_assoc
    (g_inv.map (f_shriek.map _)), gam_nat, f'_shriek.map_comp]
  simp only [CX'.comp_assoc]

theorem pillar4 (adj_f : Adjunction f_shriek f_upper) (adj_h : Adjunction h_shriek h_upper)
    (adj_f' : Adjunction f'_shriek f'_upper) (adj_h' : Adjunction h'_shriek h'_upper)
    (γ_f : NatTrans (compFunctor f'_shriek g'_inv) (compFunctor g_inv f_shriek))
    (γ_h : NatTrans (compFunctor h'_shriek g''_inv) (compFunctor g'_inv h_shriek)) :
    ∃ (adj_fh : Adjunction (compFunctor f_shriek h_shriek) (compFunctor h_upper f_upper))
        (adj_f'h' : Adjunction (compFunctor f'_shriek h'_shriek) (compFunctor h'_upper f'_upper))
        (γ_fh : NatTrans (compFunctor (compFunctor f'_shriek h'_shriek) g''_inv)
          (compFunctor g_inv (compFunctor f_shriek h_shriek))),
        (∀ Z, γ_fh.app Z =
          CX'.comp (γ_f.app (h_shriek.obj Z)) (f'_shriek.map (γ_h.app Z))) ∧
        (∀ X, ksMorphismApp adj_fh adj_f'h' γ_fh X =
          CZ'.comp
            (h'_upper.map (ksMorphismApp adj_f adj_f' γ_f X))
            (ksMorphismApp adj_h adj_h' γ_h (f_upper.obj X))) := by
  refine ⟨adjComp adj_f adj_h, adjComp adj_f' adj_h', gamComp γ_f γ_h, fun Z => rfl, fun X => ?_⟩
  rw [ks_eq, ks_eq, ks_eq, ← sharp_post, ← sharp_comp_L, ← ksA_comp]
  exact sharp_compAdj adj_f' adj_h' _

end Paste


section Etale

variable {CX CY CX' CY' : Cat}
  {f_shriek : Functor CY CX} {f_upper : Functor CX CY}
  {f'_shriek : Functor CY' CX'} {f'_upper : Functor CX' CY'}
  {g_shriek : Functor CX' CX} {g_inv : Functor CX CX'}
  {g'_shriek : Functor CY' CY} {g'_inv : Functor CY CY'}

def al (α : NatIso (compFunctor g_shriek f'_shriek) (compFunctor f_shriek g'_shriek)) (Y : CY'.Obj) :
    CX.Hom (g_shriek.obj (f'_shriek.obj Y)) (f_shriek.obj (g'_shriek.obj Y)) := α.hom.app Y

def alinv (α : NatIso (compFunctor g_shriek f'_shriek) (compFunctor f_shriek g'_shriek))
    (Y : CY'.Obj) : CX.Hom (f_shriek.obj (g'_shriek.obj Y)) (g_shriek.obj (f'_shriek.obj Y)) :=
  α.inv.app Y

theorem al_nat (α : NatIso (compFunctor g_shriek f'_shriek) (compFunctor f_shriek g'_shriek))
    {Y Y' : CY'.Obj} (a : CY'.Hom Y Y') :
    CX.comp (f_shriek.map (g'_shriek.map a)) (al α Y) =
      CX.comp (al α Y') (g_shriek.map (f'_shriek.map a)) := α.hom.naturality a

theorem alinv_nat (α : NatIso (compFunctor g_shriek f'_shriek) (compFunctor f_shriek g'_shriek))
    {Y Y' : CY'.Obj} (a : CY'.Hom Y Y') :
    CX.comp (g_shriek.map (f'_shriek.map a)) (alinv α Y) =
      CX.comp (alinv α Y') (f_shriek.map (g'_shriek.map a)) := α.inv.naturality a

theorem al_alinv (α : NatIso (compFunctor g_shriek f'_shriek) (compFunctor f_shriek g'_shriek))
    (Y : CY'.Obj) : CX.comp (al α Y) (alinv α Y) = CX.id _ := α.hom_inv Y

theorem alinv_al (α : NatIso (compFunctor g_shriek f'_shriek) (compFunctor f_shriek g'_shriek))
    (Y : CY'.Obj) : CX.comp (alinv α Y) (al α Y) = CX.id _ := α.inv_hom Y

def kbc (adj_g' : Adjunction g'_shriek g'_inv)
    (α : NatIso (compFunctor g_shriek f'_shriek) (compFunctor f_shriek g'_shriek)) (Y : CY.Obj) :
    CX.Hom (g_shriek.obj (f'_shriek.obj (g'_inv.obj Y))) (f_shriek.obj Y) :=
  CX.comp (f_shriek.map (eps adj_g' Y)) (al α (g'_inv.obj Y))

theorem bc_eq (adj_g : Adjunction g_shriek g_inv) (adj_g' : Adjunction g'_shriek g'_inv)
    (α : NatIso (compFunctor g_shriek f'_shriek) (compFunctor f_shriek g'_shriek)) (Y : CY.Obj) :
    bcBaseChangeApp adj_g adj_g' α.hom Y = sharp adj_g (kbc adj_g' α Y) := by
  show CX'.comp (g_inv.map (f_shriek.map (eps adj_g' Y)))
    (CX'.comp (g_inv.map (al α (g'_inv.obj Y))) (eta adj_g _)) = _
  unfold sharp kbc
  rw [g_inv.map_comp, CX'.comp_assoc]

def gamBC (adj_g : Adjunction g_shriek g_inv) (adj_g' : Adjunction g'_shriek g'_inv)
    (α : NatIso (compFunctor g_shriek f'_shriek) (compFunctor f_shriek g'_shriek)) :
    NatTrans (compFunctor f'_shriek g'_inv) (compFunctor g_inv f_shriek) where
  app Y := bcBaseChangeApp adj_g adj_g' α.hom Y
  naturality := by
    intro Y Y' h
    show CX'.comp (g_inv.map (f_shriek.map h)) (bcBaseChangeApp adj_g adj_g' α.hom Y) =
      CX'.comp (bcBaseChangeApp adj_g adj_g' α.hom Y') (f'_shriek.map (g'_inv.map h))
    rw [bc_eq, bc_eq, ← sharp_post, ← sharp_comp_L]
    congr 1
    unfold kbc
    rw [← CX.comp_assoc, ← f_shriek.map_comp, counit_nat adj_g', f_shriek.map_comp,
      CX.comp_assoc, al_nat, ← CX.comp_assoc]

def PP (adj_f : Adjunction f_shriek f_upper) (adj_g' : Adjunction g'_shriek g'_inv)
    (α : NatIso (compFunctor g_shriek f'_shriek) (compFunctor f_shriek g'_shriek)) (X : CX.Obj) :
    CX.Hom (g_shriek.obj (f'_shriek.obj (g'_inv.obj (f_upper.obj X)))) X :=
  CX.comp (eps adj_f X) (kbc adj_g' α (f_upper.obj X))

def QQ (adj_f' : Adjunction f'_shriek f'_upper) (adj_g : Adjunction g_shriek g_inv)
    (α : NatIso (compFunctor g_shriek f'_shriek) (compFunctor f_shriek g'_shriek)) (X : CX.Obj) :
    CX.Hom (f_shriek.obj (g'_shriek.obj (f'_upper.obj (g_inv.obj X)))) X :=
  CX.comp (flat adj_g (flat adj_f' (CY'.id (f'_upper.obj (g_inv.obj X)))))
    (alinv α (f'_upper.obj (g_inv.obj X)))

def nu (adj_f : Adjunction f_shriek f_upper) (adj_f' : Adjunction f'_shriek f'_upper)
    (adj_g : Adjunction g_shriek g_inv) (adj_g' : Adjunction g'_shriek g'_inv)
    (α : NatIso (compFunctor g_shriek f'_shriek) (compFunctor f_shriek g'_shriek)) (X : CX.Obj) :
    CY'.Hom (f'_upper.obj (g_inv.obj X)) (g'_inv.obj (f_upper.obj X)) :=
  sharp adj_g' (sharp adj_f (QQ adj_f' adj_g α X))

theorem ksA_bc (adj_f : Adjunction f_shriek f_upper)
    (adj_g : Adjunction g_shriek g_inv) (adj_g' : Adjunction g'_shriek g'_inv)
    (α : NatIso (compFunctor g_shriek f'_shriek) (compFunctor f_shriek g'_shriek)) (X : CX.Obj) :
    ksA adj_f (gamBC adj_g adj_g' α) X = sharp adj_g (PP adj_f adj_g' α X) := by
  show CX'.comp (g_inv.map (eps adj_f X)) (bcBaseChangeApp adj_g adj_g' α.hom (f_upper.obj X)) = _
  rw [bc_eq, ← sharp_post]
  rfl

theorem ks_bc (adj_f : Adjunction f_shriek f_upper) (adj_f' : Adjunction f'_shriek f'_upper)
    (adj_g : Adjunction g_shriek g_inv) (adj_g' : Adjunction g'_shriek g'_inv)
    (α : NatIso (compFunctor g_shriek f'_shriek) (compFunctor f_shriek g'_shriek)) (X : CX.Obj) :
    ksMorphismApp adj_f adj_f' (gamBC adj_g adj_g' α) X =
      sharp adj_f' (sharp adj_g (PP adj_f adj_g' α X)) := by
  rw [ks_eq, ksA_bc]

theorem key1 (adj_f : Adjunction f_shriek f_upper) (adj_f' : Adjunction f'_shriek f'_upper)
    (adj_g : Adjunction g_shriek g_inv) (adj_g' : Adjunction g'_shriek g'_inv)
    (α : NatIso (compFunctor g_shriek f'_shriek) (compFunctor f_shriek g'_shriek)) (X : CX.Obj) :
    CX.comp (QQ adj_f' adj_g α X)
      (f_shriek.map (g'_shriek.map (sharp adj_f' (sharp adj_g (PP adj_f adj_g' α X))))) =
    flat adj_f (flat adj_g' (CY'.id (g'_inv.obj (f_upper.obj X)))) := by
  unfold QQ
  rw [CX.comp_assoc, ← alinv_nat, ← CX.comp_assoc, ← flat_comp, ← flat_comp, CY'.id_comp,
    flat_sharp, flat_sharp]
  unfold PP kbc flat
  rw [g'_shriek.map_id, CY.comp_id, CX.comp_assoc, CX.comp_assoc, al_alinv, CX.comp_id]

theorem key2 (adj_f : Adjunction f_shriek f_upper) (adj_f' : Adjunction f'_shriek f'_upper)
    (adj_g : Adjunction g_shriek g_inv) (adj_g' : Adjunction g'_shriek g'_inv)
    (α : NatIso (compFunctor g_shriek f'_shriek) (compFunctor f_shriek g'_shriek)) (X : CX.Obj) :
    CX.comp (PP adj_f adj_g' α X)
      (g_shriek.map (f'_shriek.map (nu adj_f adj_f' adj_g adj_g' α X))) =
    flat adj_g (flat adj_f' (CY'.id (f'_upper.obj (g_inv.obj X)))) := by
  have h1 : CX.comp (PP adj_f adj_g' α X)
      (g_shriek.map (f'_shriek.map (nu adj_f adj_f' adj_g adj_g' α X))) =
      CX.comp (flat adj_f (flat adj_g' (nu adj_f adj_f' adj_g adj_g' α X)))
        (al α (f'_upper.obj (g_inv.obj X))) := by
    unfold PP kbc flat
    rw [CX.comp_assoc, CX.comp_assoc, ← al_nat, f_shriek.map_comp]
    simp only [CX.comp_assoc]
  rw [h1]
  unfold nu
  rw [flat_sharp, flat_sharp]
  unfold QQ
  rw [CX.comp_assoc, alinv_al, CX.comp_id]

theorem nu_ks (adj_f : Adjunction f_shriek f_upper) (adj_f' : Adjunction f'_shriek f'_upper)
    (adj_g : Adjunction g_shriek g_inv) (adj_g' : Adjunction g'_shriek g'_inv)
    (α : NatIso (compFunctor g_shriek f'_shriek) (compFunctor f_shriek g'_shriek)) (X : CX.Obj) :
    CY'.comp (nu adj_f adj_f' adj_g adj_g' α X)
      (ksMorphismApp adj_f adj_f' (gamBC adj_g adj_g' α) X) =
    CY'.id (g'_inv.obj (f_upper.obj X)) := by
  rw [ks_bc]
  unfold nu
  rw [← sharp_comp_L, ← sharp_comp_L, key1, sharp_flat, sharp_flat]

theorem ks_nu (adj_f : Adjunction f_shriek f_upper) (adj_f' : Adjunction f'_shriek f'_upper)
    (adj_g : Adjunction g_shriek g_inv) (adj_g' : Adjunction g'_shriek g'_inv)
    (α : NatIso (compFunctor g_shriek f'_shriek) (compFunctor f_shriek g'_shriek)) (X : CX.Obj) :
    CY'.comp (ksMorphismApp adj_f adj_f' (gamBC adj_g adj_g' α) X)
      (nu adj_f adj_f' adj_g adj_g' α X) =
    CY'.id (f'_upper.obj (g_inv.obj X)) := by
  rw [ks_bc, ← sharp_comp_L, ← sharp_comp_L, key2, sharp_flat, sharp_flat]

def muIso (adj_f : Adjunction f_shriek f_upper) (adj_f' : Adjunction f'_shriek f'_upper)
    (adj_g : Adjunction g_shriek g_inv) (adj_g' : Adjunction g'_shriek g'_inv)
    (α : NatIso (compFunctor g_shriek f'_shriek) (compFunctor f_shriek g'_shriek)) :
    NatIso (compFunctor g'_inv f_upper) (compFunctor f'_upper g_inv) where
  hom := muNat adj_f adj_f' (gamBC adj_g adj_g' α)
  inv := {
    app := fun X => nu adj_f adj_f' adj_g adj_g' α X
    naturality := by
      intro X Y h
      have hn := (muNat adj_f adj_f' (gamBC adj_g adj_g' α)).naturality h
      change CY'.comp (f'_upper.map (g_inv.map h))
          (ksMorphismApp adj_f adj_f' (gamBC adj_g adj_g' α) X) =
        CY'.comp (ksMorphismApp adj_f adj_f' (gamBC adj_g adj_g' α) Y)
          (g'_inv.map (f_upper.map h)) at hn
      show CY'.comp (g'_inv.map (f_upper.map h)) (nu adj_f adj_f' adj_g adj_g' α X) =
        CY'.comp (nu adj_f adj_f' adj_g adj_g' α Y) (f'_upper.map (g_inv.map h))
      rw [← CY'.id_comp (CY'.comp (g'_inv.map (f_upper.map h)) _), ← nu_ks adj_f adj_f' adj_g
        adj_g' α Y, CY'.comp_assoc, ← CY'.comp_assoc _ (g'_inv.map (f_upper.map h)), ← hn,
        CY'.comp_assoc, ks_nu, CY'.comp_id] }
  inv_hom := fun X => nu_ks adj_f adj_f' adj_g adj_g' α X
  hom_inv := fun X => ks_nu adj_f adj_f' adj_g adj_g' α X

theorem pillar3 (adj_f : Adjunction f_shriek f_upper) (adj_f' : Adjunction f'_shriek f'_upper)
    (adj_g : Adjunction g_shriek g_inv) (adj_g' : Adjunction g'_shriek g'_inv)
    (α : NatIso (compFunctor g_shriek f'_shriek) (compFunctor f_shriek g'_shriek)) :
    ∃ (γ : NatTrans (compFunctor f'_shriek g'_inv) (compFunctor g_inv f_shriek))
        (μIso : NatIso (compFunctor g'_inv f_upper) (compFunctor f'_upper g_inv)),
        (∀ Y, γ.app Y = bcBaseChangeApp adj_g adj_g' α.hom Y) ∧
        (∀ X, μIso.hom.app X = ksMorphismApp adj_f adj_f' γ X) ∧
        (∀ X, ksMorphismApp adj_f adj_f' γ X =
          canonicalRightMateApp adj_f adj_f' adj_g adj_g' α.hom X) := by
  refine ⟨gamBC adj_g adj_g' α, muIso adj_f adj_f' adj_g adj_g' α, fun Y => rfl, fun X => rfl,
    fun X => ?_⟩
  rw [ks_bc]
  show _ = CY'.comp (f'_upper.map (g_inv.map (CX.comp (eps adj_f X)
      (f_shriek.map (eps adj_g' (f_upper.obj X))))))
    (CY'.comp (f'_upper.map (g_inv.map (al α (g'_inv.obj (f_upper.obj X)))))
      (CY'.comp (f'_upper.map (eta adj_g (f'_shriek.obj (g'_inv.obj (f_upper.obj X)))))
        (eta adj_f' (g'_inv.obj (f_upper.obj X)))))
  unfold sharp PP kbc
  simp only [f'_upper.map_comp, g_inv.map_comp, CY'.comp_assoc]

end Etale

end OMA498509H

open OMA498509H in
theorem OMA.solution : type_of% @OMA.S_mo_498509.main := by
  refine ⟨?_, pillar2, ?_, ?_⟩
  · intros
    exact pillar1 _ _ _
  · intros
    exact pillar3 _ _ _ _ _
  · intros
    exact pillar4 _ _ _ _ _ _
