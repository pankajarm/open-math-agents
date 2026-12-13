import OMAStatements.S_mo_323409
import Mathlib
-- Credit: @pankajarm
open CategoryTheory

namespace OMA.X217w8G

theorem toEnd_eq {G : Type} [Groupoid.{0} G] (x : G) (g : Aut x) :
    Aut.toEnd x g = g.hom := rfl

theorem equiv_of_conn {G : Type} [Groupoid.{0} G] (h : ∀ x y : G, Nonempty (x ⟶ y)) (x : G) :
    Nonempty (SingleObj (Aut x) ≌ G) := by
  let F : SingleObj (Aut x) ⥤ G := SingleObj.functor (Aut.toEnd x)
  have hfa : F.Faithful := ⟨fun {a b} f g hfg => by
    change Aut.toEnd x f = Aut.toEnd x g at hfg
    rw [toEnd_eq, toEnd_eq] at hfg
    exact Iso.ext hfg⟩
  have hfu : F.Full := ⟨fun {a b} φ => ⟨(Groupoid.isoEquivHom x x).symm φ, rfl⟩⟩
  have hes : F.EssSurj := ⟨fun y => ⟨SingleObj.star _,
    ⟨(Groupoid.isoEquivHom x y).symm (Classical.choice (h x y))⟩⟩⟩
  have : F.IsEquivalence := ⟨hfa, hfu, hes⟩
  exact ⟨F.asEquivalence⟩

theorem conn_of_equiv {G : Type} [Groupoid.{0} G] (H : Type) [Group H]
    (e : SingleObj H ≌ G) (x y : G) : Nonempty (x ⟶ y) := by
  refine ⟨(e.counitIso.app x).inv ≫ eqToHom ?_ ≫ (e.counitIso.app y).hom⟩
  exact congrArg e.functor.obj (Subsingleton.elim _ _)

end OMA.X217w8G

theorem OMA.solution : type_of% @OMA.S_mo_323409.main := by
  intro G _ hne
  refine ⟨⟨?_, ?_⟩, fun h x => OMA.X217w8G.equiv_of_conn h x⟩
  · rintro ⟨H, _, ⟨e⟩⟩ x y
    exact OMA.X217w8G.conn_of_equiv H e x y
  · intro h
    obtain ⟨x⟩ := hne
    exact ⟨Aut x, inferInstance, OMA.X217w8G.equiv_of_conn h x⟩
