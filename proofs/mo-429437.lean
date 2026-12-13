import OMAStatements.S_mo_429437
import Mathlib
-- Credit: @pankajarm

open CategoryTheory

namespace OMA.X204w5Idem

open OMA.S_mo_429437

theorem idem_idem : (IdemMon.idem * IdemMon.idem : IdemMon) = IdemMon.idem := rfl

theorem one_eq : (1 : IdemMon) = IdemMon.one := rfl

def mapOf {D : Type} [SmallCategory D] (X : D) (e : X ⟶ X) : IdemMon → (X ⟶ X)
  | .one => 𝟙 X
  | .idem => e

def toFun {D : Type} [SmallCategory D] (p : Σ X : D, {e : X ⟶ X // e ≫ e = e}) : Idem ⥤ D where
  obj _ := p.1
  map f := mapOf p.1 p.2.1 f
  map_id _ := rfl
  map_comp f g := by
    obtain ⟨X, e, he⟩ := p
    have key : ∀ a b : IdemMon, mapOf X e (b * a) = mapOf X e a ≫ mapOf X e b := by
      intro a b
      cases a <;> cases b <;> simp [mapOf, he]
    exact key f g

def fromFun {D : Type} [SmallCategory D] (F : Idem ⥤ D) : Σ X : D, {e : X ⟶ X // e ≫ e = e} :=
  ⟨F.obj (SingleObj.star _), F.map (show SingleObj.star IdemMon ⟶ SingleObj.star IdemMon from
    IdemMon.idem), by
      rw [← F.map_comp]
      rfl⟩

theorem map_one' {D : Type} [SmallCategory D] (F : Idem ⥤ D) :
    F.map (show SingleObj.star IdemMon ⟶ SingleObj.star IdemMon from IdemMon.one) =
      𝟙 (F.obj (SingleObj.star _)) := by
  rw [← F.map_id]
  rfl

def theEquiv (D : Type) [SmallCategory D] :
    (Idem ⥤ D) ≃ Σ X : D, {e : X ⟶ X // e ≫ e = e} where
  toFun := fromFun
  invFun := toFun
  left_inv F := by
    refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
    intro a b f
    cases a
    cases b
    have key : ∀ a : IdemMon, F.map (show SingleObj.star IdemMon ⟶ SingleObj.star IdemMon from a) =
        mapOf (F.obj (SingleObj.star _)) (F.map (show SingleObj.star IdemMon ⟶ SingleObj.star IdemMon from
          IdemMon.idem)) a := by
      intro a
      cases a
      · exact map_one' F
      · rfl
    erw [eqToHom_refl, Category.comp_id, Category.id_comp]
    exact (key f).symm
  right_inv p := by
    obtain ⟨X, e, he⟩ := p
    rfl

end OMA.X204w5Idem

theorem OMA.solution : type_of% @OMA.S_mo_429437.main :=
  fun D _ => ⟨OMA.X204w5Idem.theEquiv D⟩
