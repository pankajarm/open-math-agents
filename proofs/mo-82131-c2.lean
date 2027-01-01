import OMAStatements.S_mo_82131_c2
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Products.Basic
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.Data.ZMod.Basic

open OMA.S_mo_82131_c2 CategoryTheory

private def loops {X G : Type} [Group G] (x : Fiber X G) : G ≃ (x ⟶ x) where
  toFun g := (𝟙 x.1, g)
  invFun f := f.2
  left_inv _ := rfl
  right_inv _ := Prod.ext (Subsingleton.elim _ _) rfl

private theorem recover {X Y G H : Type} [Nonempty X] [Group G] [Group H]
    (e : Fiber X G ≌ Fiber Y H) : Nonempty (G ≃* H) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  let u : Fiber X G := (Discrete.mk x, SingleObj.star G)
  let v := e.functor.obj u
  let a : G ≃ H := ((loops u).trans e.fullyFaithfulFunctor.homEquiv).trans (loops v).symm
  refine ⟨⟨a, ?_⟩⟩
  intro g h
  have hcomp : loops u (g * h) = loops u h ≫ loops u g :=
    Prod.ext (Subsingleton.elim _ _) rfl
  change (e.functor.map (loops u (g * h))).2 =
    (e.functor.map (loops u g)).2 * (e.functor.map (loops u h)).2
  rw [hcomp, e.functor.map_comp]
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_82131_c2.main := by
  refine ⟨fun _ _ _ _ _ _ _ => recover, ?_, ?_⟩
  · intro X _ m n
    constructor
    · rintro ⟨e⟩
      obtain ⟨a⟩ := recover e
      have he : Fintype.card (ZMod (m + 1)) = Fintype.card (ZMod (n + 1)) :=
        Fintype.card_congr a.toEquiv
      rw [ZMod.card, ZMod.card] at he
      exact Nat.succ.inj he
    · rintro rfl
      exact ⟨CategoryTheory.Equivalence.refl⟩
  · intro R _
    have hd : (model R).Δ = -11 := by
      simp only [model, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
        WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    exact ⟨hd, fun h => ⟨hd.symm ▸ h.neg⟩⟩
