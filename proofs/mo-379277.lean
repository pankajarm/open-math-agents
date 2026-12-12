import OMAStatements.S_mo_379277
import Mathlib
-- Credit: @pankajarm

namespace OMA.P379277

open OMA.S_mo_379277

universe u v

instance grpGroup (G : Grp.{u}) : Group G.Carrier where
  mul := G.mul
  one := G.one
  inv := G.inv
  mul_assoc := G.mul_assoc
  one_mul := G.one_mul
  mul_one := G.mul_one
  inv_mul_cancel := G.inv_mul_cancel

theorem gmul (G : Grp.{u}) (a b : G.Carrier) : G.mul a b = a * b := rfl
theorem gone (G : Grp.{u}) : G.one = (1 : G.Carrier) := rfl
theorem ginv (G : Grp.{u}) (a : G.Carrier) : G.inv a = a⁻¹ := rfl

/-! ## Part 1 -/

theorem isoRel_equiv (C : Groupoid.{u}) : Equivalence (IsoRel C) :=
  ⟨fun X => ⟨C.id X⟩, fun ⟨f⟩ => ⟨C.inv f⟩, fun ⟨f⟩ ⟨g⟩ => ⟨C.comp f g⟩⟩

theorem iso_of_quot (C : Groupoid.{u}) {X Y : C.Obj}
    (h : Quot.mk (IsoRel C) X = Quot.mk (IsoRel C) Y) : Nonempty (C.Hom X Y) :=
  (isoRel_equiv C).eqvGen_iff.mp (Quot.eqvGen_exact h)

theorem inv_unique (C : Groupoid.{u}) {X Y : C.Obj} (g : C.Hom X Y) (h : C.Hom Y X)
    (hgh : C.comp g h = C.id X) : h = C.inv g := by
  calc h = C.comp (C.id Y) h := (C.id_comp h).symm
    _ = C.comp (C.comp (C.inv g) g) h := by rw [C.inv_comp]
    _ = C.comp (C.inv g) (C.comp g h) := C.comp_assoc _ _ _
    _ = C.inv g := by rw [hgh, C.comp_id]

theorem map_inv {C : Groupoid.{u}} {D : Groupoid.{v}} (F : GrpoidFunctor C D)
    {X Y : C.Obj} (f : C.Hom X Y) : F.map (C.inv f) = D.inv (F.map f) := by
  apply inv_unique
  rw [← F.map_comp, C.comp_inv, F.map_id]

theorem part1 (C : Groupoid.{u}) (D : Groupoid.{v}) (F : GrpoidFunctor C D) :
    IsEquivFunctor F ↔
        (Bijective (pi0Map F) ∧
          ∀ X : C.Obj, Bijective (fun (α : C.Hom X X) => F.map α)) := by
  constructor
  · rintro ⟨hfull, hess⟩
    refine ⟨⟨?_, ?_⟩, fun X => ⟨?_, ?_⟩⟩
    · intro a b
      induction a using Quot.ind with
      | _ X =>
      induction b using Quot.ind with
      | _ Y =>
      intro hab
      obtain ⟨g⟩ := iso_of_quot D hab
      obtain ⟨f, _, _⟩ := hfull X Y g
      exact Quot.sound ⟨f⟩
    · intro b
      induction b using Quot.ind with
      | _ Y =>
      obtain ⟨X, ⟨g⟩⟩ := hess Y
      exact ⟨Quot.mk _ X, Quot.sound ⟨g⟩⟩
    · intro a₁ a₂ h
      obtain ⟨f, _, hu⟩ := hfull X X (F.map a₁)
      exact (hu a₁ rfl).trans (hu a₂ h.symm).symm
    · intro g
      obtain ⟨f, hf, _⟩ := hfull X X g
      exact ⟨f, hf⟩
  · rintro ⟨⟨hinj, hsurj⟩, haut⟩
    refine ⟨?_, ?_⟩
    · intro X Y g
      have hq : pi0Map F (Quot.mk _ X) = pi0Map F (Quot.mk _ Y) := Quot.sound ⟨g⟩
      obtain ⟨h⟩ := iso_of_quot C (hinj _ _ hq)
      obtain ⟨a, ha⟩ := (haut X).2 (D.comp g (D.inv (F.map h)))
      simp only at ha
      refine ⟨C.comp a h, ?_, ?_⟩
      · rw [F.map_comp, ha, D.comp_assoc, D.inv_comp, D.comp_id]
      · intro f' hf'
        have h1 : F.map (C.comp f' (C.inv h)) = F.map a := by
          rw [F.map_comp, map_inv, hf', ha]
        have h2 := (haut X).1 _ _ h1
        rw [← h2, C.comp_assoc, C.inv_comp, C.comp_id]
    · intro Y
      obtain ⟨q, hq⟩ := hsurj (Quot.mk _ Y)
      induction q using Quot.ind with
      | _ X =>
      exact ⟨X, iso_of_quot D hq⟩

/-! ## Part 2 -/

section P2

variable {G : Grp.{u}} {M : Groupoid.{u}}

theorem pbunHom_ext {P Q : PBun G M} {a b : PBunHom P Q} (h : a.map = b.map) : a = b := by
  cases a; cases b; cases h; rfl

theorem pbunIso_ext {P Q : PBun G M} {a b : PBunIso P Q} (h : a.toFun.map = b.toFun.map) :
    a = b := by
  have h2 : a.invFun.map = b.invFun.map := by
    funext x q
    calc a.invFun.map x q = a.invFun.map x (b.toFun.map x (b.invFun.map x q)) := by
          rw [b.right_inv]
      _ = a.invFun.map x (a.toFun.map x (b.invFun.map x q)) := by rw [h]
      _ = b.invFun.map x q := a.left_inv _ _
  obtain ⟨a1, ai, al, ar⟩ := a
  obtain ⟨bt, bi, bl, br⟩ := b
  have e1 : a1 = bt := pbunHom_ext h
  have e2 : ai = bi := pbunHom_ext h2
  subst e1; subst e2; rfl

theorem classHom_ext {f f' : ClassifyingFun G M} {a b : ClassifyingHom f f'}
    (h : ∀ x, a.atObj x = b.atObj x) : a = b := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  have : a1 = b1 := funext h
  subst this; rfl

/-- the natural transformation underlying a bundle isomorphism of pullbacks -/
def etaOf {f f' : ClassifyingFun G M}
    (φ : (PBunGrpoid G M).Hom (pullbackPBun f) (pullbackPBun f')) : ClassifyingHom f f' where
  atObj x := φ.down.toFun.map x G.one
  nat {x y} γ := by
    have h1 := φ.down.toFun.comm_trans γ G.one
    have h2 := φ.down.toFun.equivar y G.one (f.map γ)
    change φ.down.toFun.map y (G.mul (f.map γ) G.one) =
      G.mul (f'.map γ) (φ.down.toFun.map x G.one) at h1
    change φ.down.toFun.map y (G.mul G.one (f.map γ)) =
      G.mul (φ.down.toFun.map y G.one) (f.map γ) at h2
    rw [G.mul_one] at h1
    rw [G.one_mul] at h2
    rw [← h2, h1]

theorem map_etaOf {f f' : ClassifyingFun G M}
    (φ : (PBunGrpoid G M).Hom (pullbackPBun f) (pullbackPBun f')) :
    (pullbackFunctor G M).map (etaOf φ) = φ := by
  obtain ⟨φ⟩ := φ
  apply congrArg ULift.up
  apply pbunIso_ext
  funext x g
  have h2 := φ.toFun.equivar x G.one g
  change φ.toFun.map x (G.mul G.one g) = G.mul (φ.toFun.map x G.one) g at h2
  show G.mul (φ.toFun.map x G.one) g = φ.toFun.map x g
  exact h2.symm.trans (congrArg (φ.toFun.map x) (G.one_mul g))

theorem etaOf_map {f f' : ClassifyingFun G M} (η : ClassifyingHom f f') :
    etaOf ((pullbackFunctor G M).map η) = η := by
  apply classHom_ext
  intro x
  exact G.mul_one _

section ES
variable (P : PBun G M)

/-- chosen base point -/
noncomputable def bp (x : M.Obj) : (P.fiber x).Carrier := Classical.choice (P.fiber x).nonempty

/-- coordinate relative to the base point -/
noncomputable def crd (x : M.Obj) (q : (P.fiber x).Carrier) : G.Carrier :=
  Classical.choose ((P.fiber x).free_trans (bp P x) q)

theorem crd_spec (x : M.Obj) (q : (P.fiber x).Carrier) :
    (P.fiber x).act (bp P x) (crd P x q) = q :=
  (Classical.choose_spec ((P.fiber x).free_trans (bp P x) q)).1

theorem crd_eq (x : M.Obj) (q : (P.fiber x).Carrier) (g : G.Carrier)
    (h : (P.fiber x).act (bp P x) g = q) : crd P x q = g :=
  ((Classical.choose_spec ((P.fiber x).free_trans (bp P x) q)).2 g h).symm

/-- the classifying functor of a bundle -/
noncomputable def clf : ClassifyingFun G M where
  map {x y} γ := crd P y (P.trans γ (bp P x))
  map_id x := by
    apply crd_eq
    rw [P.trans_id, (P.fiber x).act_one]
  map_comp {x y z} γ₁ γ₂ := by
    apply crd_eq
    rw [← (P.fiber z).act_mul, crd_spec, ← P.trans_act, crd_spec, P.trans_comp]

/-- the isomorphism from the pullback of the classifying functor -/
noncomputable def clfIso : (PBunGrpoid G M).Hom (pullbackPBun (clf P)) P :=
  ULift.up
    { toFun :=
        { map := fun x g => (P.fiber x).act (bp P x) g
          equivar := fun x p g => ((P.fiber x).act_mul _ _ _).symm
          comm_trans := fun {x y} γ (p : G.Carrier) => by
            change (P.fiber y).act (bp P y) (G.mul (crd P y (P.trans γ (bp P x))) p) = _
            rw [← (P.fiber y).act_mul, crd_spec, P.trans_act] }
      invFun :=
        { map := fun x q => crd P x q
          equivar := fun x p (g : G.Carrier) => by
            apply crd_eq
            change (P.fiber x).act (bp P x) (G.mul (crd P x p) g) = _
            rw [← (P.fiber x).act_mul, crd_spec]
          comm_trans := fun {x y} γ p => by
            apply crd_eq
            change (P.fiber y).act (bp P y) (G.mul (crd P y (P.trans γ (bp P x))) (crd P x p)) = _
            rw [← (P.fiber y).act_mul, crd_spec, ← P.trans_act, crd_spec] }
      left_inv := fun x p => crd_eq P x _ p rfl
      right_inv := fun x q => crd_spec P x q }

end ES

theorem part2 (G : Grp.{u}) (M : Groupoid.{u}) : IsEquivFunctor (pullbackFunctor G M) := by
  refine ⟨?_, ?_⟩
  · intro X Y φ
    refine ⟨etaOf φ, map_etaOf φ, ?_⟩
    intro η h
    rw [← etaOf_map η, h]
  · intro P
    exact ⟨clf P, ⟨clfIso P⟩⟩

theorem part3 (G : Grp.{u}) (M : Groupoid.{u}) (x₀ : M.Obj)
    (hconn : ∀ x y : M.Obj, Nonempty (M.Hom x y)) (f : ClassifyingFun G M) :
    ∃ e : (PBunGrpoid G M).Hom (pullbackPBun f) (pullbackPBun f) →
        MonodromyCentralizer f x₀, Bijective e := by
  refine ⟨fun φ => ⟨(etaOf φ).atObj x₀, fun γ => (etaOf φ).nat γ⟩, ?_, ?_⟩
  · intro φ₁ φ₂ h
    have h0 : (etaOf φ₁).atObj x₀ = (etaOf φ₂).atObj x₀ := congrArg Subtype.val h
    rw [← map_etaOf φ₁, ← map_etaOf φ₂]
    congr 1
    apply classHom_ext
    intro x
    obtain ⟨δ⟩ := hconn x₀ x
    have n1 := (etaOf φ₁).nat δ
    have n2 := (etaOf φ₂).nat δ
    rw [gmul, gmul] at n1 n2
    rw [h0, ← n2] at n1
    exact mul_right_cancel n1
  · rintro ⟨c, hc⟩
    have finv : ∀ {x y : M.Obj} (δ : M.Hom x y), f.map (M.inv δ) = (f.map δ)⁻¹ := by
      intro x y δ
      have h := f.map_comp δ (M.inv δ)
      rw [M.comp_inv, f.map_id, gmul, gone] at h
      exact eq_inv_of_mul_eq_one_left h.symm
    let δ : ∀ x, M.Hom x₀ x := fun x => Classical.choice (hconn x₀ x)
    let η : ClassifyingHom f f :=
      { atObj := fun x => f.map (δ x) * c * (f.map (δ x))⁻¹
        nat := fun {x y} γ => by
          have h := hc (M.comp (δ x) (M.comp γ (M.inv (δ y))))
          rw [f.map_comp, f.map_comp, finv] at h
          simp only [gmul] at h ⊢
          set A := f.map (δ y)
          set B := f.map γ
          set Cx := f.map (δ x)
          calc A * c * A⁻¹ * B = A * (c * (A⁻¹ * B * Cx)) * Cx⁻¹ := by group
            _ = A * ((A⁻¹ * B * Cx) * c) * Cx⁻¹ := by rw [h]
            _ = B * (Cx * c * Cx⁻¹) := by group }
    refine ⟨(pullbackFunctor G M).map η, ?_⟩
    apply Subtype.ext
    change G.mul (f.map (δ x₀) * c * (f.map (δ x₀))⁻¹) G.one = c
    rw [gmul, gone, mul_one]
    have h := hc (δ x₀)
    rw [gmul, gmul] at h
    rw [← h, mul_inv_cancel_right]

end P2

theorem solution' :
    (∀ (C : Groupoid.{u}) (D : Groupoid.{v}) (F : GrpoidFunctor C D),
      IsEquivFunctor F ↔
        (Bijective (pi0Map F) ∧
          ∀ X : C.Obj, Bijective (fun (α : C.Hom X X) => F.map α))) ∧
    (∀ (G : Grp.{u}) (M : Groupoid.{u}),
      IsEquivFunctor (pullbackFunctor G M)) ∧
    (∀ (G : Grp.{u}) (M : Groupoid.{u}) (x₀ : M.Obj),
      (∀ x y : M.Obj, Nonempty (M.Hom x y)) →
      ∀ (f : ClassifyingFun G M),
        ∃ e : (PBunGrpoid G M).Hom (pullbackPBun f) (pullbackPBun f) →
            MonodromyCentralizer f x₀,
          Bijective e) :=
  ⟨part1, part2, part3⟩

end OMA.P379277

theorem OMA.solution : type_of% @OMA.S_mo_379277.main := OMA.P379277.solution'
