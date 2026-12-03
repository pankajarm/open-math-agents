import OMAStatements.S_mo_413724
import Mathlib

namespace OMA.P413724

open CategoryTheory Bicategory
open scoped Lax.LaxTrans
open OMA.S_mo_413724

universe u

theorem obj_eq (a : TerminalTwo) : a = point := by
  rcases a with ⟨⟨⟨⟩⟩⟩
  rfl

theorem hom_eq {a b : TerminalTwo} (f g : a ⟶ b) : f = g := by
  rcases f with ⟨⟨⟨hf⟩⟩⟩
  rcases g with ⟨⟨⟨hg⟩⟩⟩
  rfl

/-- the canonical unit 2-cell -/
def eps (M : Monads.{u}) {a b : TerminalTwo} (f : a ⟶ b) :
    𝟙 (M.obj point) ⟶ M.map f :=
  M.mapId point ≫ M.map₂ (eqToHom (hom_eq _ _))

theorem whisk_app {A X : Cat.{u, u}} (F : A ⟶ X) {H : A ⟶ A} (θ : 𝟙 A ⟶ H) (c : A) :
    ((ρ_ F).hom ≫ (λ_ F).inv ≫ θ ▷ F).toNatTrans.app c = F.toFunctor.map (θ.toNatTrans.app c) := by
  simp [Cat.Hom₂.comp_app, Cat.whiskerRight_app]

theorem unit_mu (M : Monads.{u}) (x : M.obj point) :
    (M.mapId point).toNatTrans.app ((M.map (𝟙 point)).toFunctor.obj x) ≫
      (M.mapComp (𝟙 point) (𝟙 point)).toNatTrans.app x = eqToHom (by simp) := by
  have hR := M.map₂_rightUnitor (𝟙 point)
  have hR2 : M.map₂ (ρ_ (𝟙 point)).inv = eqToHom (by simp) := by
    rw [← PrelaxFunctor.map₂_eqToHom]
    congr 1
    exact hom_eq _ _
  rw [hR2] at hR
  have hR' := congrArg (fun t => t.toNatTrans.app x) hR
  simp only [Cat.Hom₂.comp_app, Cat.eqToHom_app, Cat.whiskerLeft_app, Cat.rightUnitor_inv_app] at hR'
  rw [eq_comm, eqToHom_comp_iff, eqToHom_trans] at hR'
  exact hR'

def mk (M : Monads.{u}) (X : Cat.{u, u}) (F : M.obj point ⟶ X) : M ⟶ trivial X where
  app _ := F
  naturality f := NatTrans.toCatHom₂ (Functor.whiskerRight (eps M f).toNatTrans F.toFunctor)
  naturality_naturality := by
    intro a b f g η
    have hfg : f = g := hom_eq _ _
    subst hfg
    obtain rfl : η = 𝟙 _ := by rcases η with ⟨⟨h⟩⟩; rfl
    apply Cat.Hom₂.ext
    ext c
    show F.toFunctor.map ((eps M f).toNatTrans.app c) ≫ F.toFunctor.map ((M.map₂ (𝟙 f)).toNatTrans.app c) =
      𝟙 _ ≫ F.toFunctor.map ((eps M f).toNatTrans.app c)
    simp only [PrelaxFunctor.map₂_id, Category.id_comp]
    erw [F.toFunctor.map_id]
    exact Category.comp_id _
  naturality_id := by
    intro a
    rcases a with ⟨⟨⟨⟩⟩⟩
    apply Cat.Hom₂.ext
    ext c
    show 𝟙 _ ≫ F.toFunctor.map ((eps M (𝟙 point)).toNatTrans.app c) =
      𝟙 _ ≫ 𝟙 _ ≫ F.toFunctor.map ((M.mapId point).toNatTrans.app c)
    simp [eps]
  naturality_comp := by
    intro a b c f g
    rcases a with ⟨⟨⟨⟩⟩⟩
    rcases b with ⟨⟨⟨⟩⟩⟩
    rcases c with ⟨⟨⟨⟩⟩⟩
    obtain rfl : f = 𝟙 _ := hom_eq _ _
    obtain rfl : g = 𝟙 _ := hom_eq _ _
    apply Cat.Hom₂.ext
    ext x
    show 𝟙 _ ≫ F.toFunctor.map ((eps M (𝟙 point ≫ 𝟙 point)).toNatTrans.app x) =
      𝟙 _ ≫ F.toFunctor.map ((eps M (𝟙 point)).toNatTrans.app x) ≫ 𝟙 _ ≫
        F.toFunctor.map ((eps M (𝟙 point)).toNatTrans.app ((M.map (𝟙 point)).toFunctor.obj x)) ≫ 𝟙 _ ≫
          F.toFunctor.map ((M.mapComp (𝟙 point) (𝟙 point)).toNatTrans.app x)
    simp only [Category.id_comp, ← Functor.map_comp]
    congr 1
    have h1 : eps M (𝟙 point) = M.mapId point := by simp [eps]
    rw [h1, unit_mu]
    simp [eps, Cat.Hom₂.comp_app]

theorem nat_app (M : Monads.{u}) (X : Cat.{u, u}) (f : M ⟶ trivial X) {a b : TerminalTwo}
    (h : a ⟶ b) (c : M.obj point) :
    (f.naturality h).toNatTrans.app c =
      (f.app point).toFunctor.map ((eps M h).toNatTrans.app c) := by
  rcases a with ⟨⟨⟨⟩⟩⟩
  rcases b with ⟨⟨⟨⟩⟩⟩
  have h1 : (f.naturality (𝟙 point)).toNatTrans.app c =
      (f.app point).toFunctor.map ((M.mapId point).toNatTrans.app c) := by
    have := congrArg (fun t => t.toNatTrans.app c) (f.naturality_id point)
    change 𝟙 _ ≫ (f.naturality (𝟙 point)).toNatTrans.app c =
      𝟙 _ ≫ 𝟙 _ ≫ (f.app point).toFunctor.map ((M.mapId point).toNatTrans.app c) at this
    simpa using this
  have h2 := congrArg (fun t => t.toNatTrans.app c)
    (f.naturality_naturality (eqToHom (hom_eq (𝟙 point) h)))
  change (f.naturality (𝟙 point)).toNatTrans.app c ≫
      (f.app point).toFunctor.map ((M.map₂ (eqToHom (hom_eq (𝟙 point) h))).toNatTrans.app c) =
      𝟙 _ ≫ (f.naturality h).toNatTrans.app c at h2
  rw [h1, Category.id_comp] at h2
  rw [← h2]
  exact ((f.app point).toFunctor.map_comp _ _).symm

def modif (M : Monads.{u}) (X : Cat.{u, u}) (f g : M ⟶ trivial X)
    (θ : f.app point ⟶ g.app point) : f ⟶ g :=
  ⟨{ app := fun _ => θ
     naturality := by
       intro a b h
       rcases a with ⟨⟨⟨⟩⟩⟩
       rcases b with ⟨⟨⟨⟩⟩⟩
       apply Cat.Hom₂.ext
       ext c
       change θ.toNatTrans.app c ≫ (g.naturality h).toNatTrans.app c =
         (f.naturality h).toNatTrans.app c ≫ θ.toNatTrans.app ((M.map h).toFunctor.obj c)
       rw [nat_app, nat_app]
       exact (θ.toNatTrans.naturality _).symm }⟩

theorem part1 (M : Monads.{u}) (X : Cat.{u, u}) : HomIso (forgetHom M (trivial X)) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · refine ⟨fun {f g} α β hαβ => ?_⟩
    apply Lax.LaxTrans.homCategory.ext
    intro a
    rcases a with ⟨⟨⟨⟩⟩⟩
    exact hαβ
  · exact ⟨fun {f g} θ => ⟨modif M X f g θ, rfl⟩⟩
  · exact ⟨fun F => ⟨mk M X F, ⟨Iso.refl _⟩⟩⟩
  · intro f g h
    change f.app point = g.app point at h
    rcases f with ⟨app1, nat1, nn1, ni1, nc1⟩
    rcases g with ⟨app2, nat2, nn2, ni2, nc2⟩
    have happ : app1 = app2 := funext fun a => by rcases a with ⟨⟨⟨⟩⟩⟩; exact h
    subst happ
    have hn : @nat1 = @nat2 := by
      funext a b k
      apply Cat.Hom₂.ext
      ext c
      rcases a with ⟨⟨⟨⟩⟩⟩
      have e1 := nat_app M X ⟨app1, nat1, nn1, ni1, nc1⟩ k c
      have e2 := nat_app M X ⟨app1, nat2, nn2, ni2, nc2⟩ k c
      exact e1.trans e2.symm
    subst hn
    rfl
  · intro F
    exact ⟨mk M X F, rfl⟩

def S : Monad (ULift.{u} Bool) where
  obj _ := ULift.up true
  map _ := 𝟙 _
  η := { app := fun c => homOfLE (show c.down ≤ true from Bool.le_true _) }
  μ := { app := fun _ => 𝟙 _ }

theorem part2 : ¬ (∀ X : Cat.{u, u}, ∃ (M : Monads.{u}) (i : X ⟶ M.obj point),
      ∀ N : Monads.{u}, HomIso (forgetHom M N ⋙ Bicategory.precomp (N.obj point) i)) := by
  intro h
  obtain ⟨M, i, hN⟩ := h (Cat.of (ULift.{u} Bool))
  let N2 : Monads.{u} := asLax (Cat.of (ULift.{u} Bool)) S
  let k0 : Cat.of (ULift.{u} Bool) ⟶ N2.obj point :=
    Cat.Hom.ofFunctor ((Functor.const _).obj (ULift.up false))
  obtain ⟨g, hg⟩ := (hN N2).2.2 k0
  change i ≫ g.app point = k0 at hg
  let kM : M.obj point ⟶ Cat.of (ULift.{u} Bool) :=
    Cat.Hom.ofFunctor ((Functor.const _).obj (ULift.up false))
  have e : (forgetHom M (trivial (Cat.of (ULift.{u} Bool))) ⋙
      Bicategory.precomp _ i).obj (mk M (Cat.of (ULift.{u} Bool)) (g.app point)) =
      (forgetHom M (trivial (Cat.of (ULift.{u} Bool))) ⋙
      Bicategory.precomp _ i).obj (mk M (Cat.of (ULift.{u} Bool)) kM) := by
    change i ≫ g.app point = i ≫ kM
    rw [hg]
    rfl
  have e2 := (hN (trivial (Cat.of (ULift.{u} Bool)))).2.1 e
  have e3 : g.app point = kM := congrArg (fun t => t.app point) e2
  let x := i.toFunctor.obj (ULift.up false)
  have hle := ((g.naturality (𝟙 point)).toNatTrans.app x).down.down
  change (ULift.up true : ULift.{u} Bool) ≤
    (g.app point).toFunctor.obj ((M.map (𝟙 point)).toFunctor.obj x) at hle
  rw [e3] at hle
  change true ≤ false at hle
  exact absurd hle (by decide)

end OMA.P413724

theorem OMA.solution : type_of% @OMA.S_mo_413724.main :=
  ⟨fun M X => OMA.P413724.part1 M X, OMA.P413724.part2⟩

