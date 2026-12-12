import OMAStatements.S_mo_403999
import Mathlib

-- Credit: @pankajarm

namespace OMA.S_mo_403999.Pf
open OMA.S_mo_403999

universe u v

theorem op_ids (C : SemiCat.{u, v}) (h : HasIdentities C) : HasIdentities C.op := by
  obtain ⟨id, hl, hr⟩ := h
  exact ⟨id, fun f => hr f, fun f => hl f⟩

theorem indHom_ext {C : SemiCat.{u, v}} {X Y : IndObj C} {f g : IndHom X Y}
    (h : f.app = g.app) : f = g := by
  cases f; cases g; subst h; rfl

theorem sHom_ext {C : SemiCat.{u, v}} {X Y : StrictIndObj C} {f g : StrictIndHom X Y}
    (h : f.app = g.app) : f = g := by
  cases f; cases g; subst h; rfl

def indId {C : SemiCat.{u, v}} (X : IndObj C) : IndHom X X where
  app i := Quot.mk _ ⟨i, X.map (X.idx.le_refl i)⟩
  compat {i₁ i₂} h := by
    dsimp only [indPrecomp]
    apply Quot.sound
    refine ⟨i₂, X.idx.le_refl i₂, h, ?_⟩
    dsimp only
    rw [X.map_comp, X.map_comp, X.map_comp]

theorem ind_ids (C : SemiCat.{u, v}) : HasIdentities (indSemiCat C) := by
  refine ⟨fun X => indId X, ?_, ?_⟩
  · intro X Y f
    cases f with
    | mk app compat =>
      show indComp (indId X) ⟨app, compat⟩ = ⟨app, compat⟩
      apply indHom_ext
      funext i
      dsimp only [indComp]
      exact compat (X.idx.le_refl i)
  · intro X Y f
    cases f with
    | mk app compat =>
      show indComp ⟨app, compat⟩ (indId Y) = ⟨app, compat⟩
      apply indHom_ext
      funext i
      dsimp only [indComp]
      induction app i using Quot.ind with
      | _ p =>
        dsimp only [indId, indPrecomp]
        apply Quot.sound
        refine ⟨p.1, Y.idx.le_refl _, Y.idx.le_refl _, ?_⟩
        dsimp only
        rw [C.assoc, Y.map_comp]

noncomputable def sNext {C : SemiCat.{u, v}} (X : StrictIndObj C) (i : X.idx.Idx) : X.idx.Idx :=
  Classical.choose (X.idx.directed i i)

theorem sNext_lt {C : SemiCat.{u, v}} (X : StrictIndObj C) (i : X.idx.Idx) :
    X.idx.lt i (sNext X i) :=
  (Classical.choose_spec (X.idx.directed i i)).1

noncomputable def sId {C : SemiCat.{u, v}} (X : StrictIndObj C) : StrictIndHom X X where
  app i := Quot.mk _ ⟨sNext X i, X.map (sNext_lt X i)⟩
  compat {i₁ i₂} h := by
    dsimp only [strictPrecomp]
    apply Quot.sound
    obtain ⟨k, hk1, hk2⟩ := X.idx.directed (sNext X i₂) (sNext X i₁)
    refine ⟨k, hk1, hk2, ?_⟩
    dsimp only
    rw [X.map_comp, X.map_comp, X.map_comp]

theorem strict_ids (C : SemiCat.{u, v}) : HasIdentities (strictIndSemiCat C) := by
  refine ⟨fun X => sId X, ?_, ?_⟩
  · intro X Y f
    cases f with
    | mk app compat =>
      show strictIndComp (sId X) ⟨app, compat⟩ = ⟨app, compat⟩
      apply sHom_ext
      funext i
      dsimp only [strictIndComp]
      exact compat (sNext_lt X i)
  · intro X Y f
    cases f with
    | mk app compat =>
      show strictIndComp ⟨app, compat⟩ (sId Y) = ⟨app, compat⟩
      apply sHom_ext
      funext i
      dsimp only [strictIndComp]
      induction app i using Quot.ind with
      | _ p =>
        dsimp only [sId, strictPrecomp]
        apply Quot.sound
        obtain ⟨k, hk1, -⟩ := Y.idx.directed (sNext Y p.1) (sNext Y p.1)
        refine ⟨k, hk1, Y.idx.lt_trans (sNext_lt Y p.1) hk1, ?_⟩
        dsimp only
        rw [C.assoc, Y.map_comp]

theorem all_ids (C : SemiCat.{u, v}) :
    HasIdentities (indSemiCat C) ∧ HasIdentities (proSemiCat C) ∧
      HasIdentities (strictIndSemiCat C) ∧ HasIdentities (strictProSemiCat C) :=
  ⟨ind_ids C, op_ids _ (ind_ids C.op), strict_ids C, op_ids _ (strict_ids C.op)⟩

end OMA.S_mo_403999.Pf

theorem OMA.solution : type_of% @OMA.S_mo_403999.main := fun C => OMA.S_mo_403999.Pf.all_ids C
