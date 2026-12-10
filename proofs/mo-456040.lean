import OMAStatements.S_mo_456040
import Mathlib

namespace W250D
open CategoryTheory Simplicial Opposite OMA.S_mo_456040

universe u

def eqv (P : Type u) [Preorder P] (n : ℕ) : ComposableArrows P n ≃ (Fin (n + 1) →o P) where
  toFun F := F.toOrderHom
  invFun f := f.toFunctor
  left_inv F := by
    apply CategoryTheory.Functor.ext (fun _ => rfl)
  right_inv f := rfl

def nerveIso (P : Type u) [Preorder P] : nerve P ≅ chains P :=
  NatIso.ofComponents (fun Δ => (eqv P Δ.unop.len).toIso) (by
    intro Δ Δ' f
    rfl)

def realMap {S T : SSet.{u}} (φ : S ⟶ T) : Realization S → Realization T :=
  Quot.lift (fun p : Pieces S => chart T p.1 (φ.app _ p.2.1) p.2.2) (by
    rintro _ _ ⟨n, m, f, c, a⟩
    simp only [chart]
    rw [NatTrans.naturality_apply]
    exact Quot.sound (Gluing.reindex n m f _ a))

lemma realMap_chart {S T : SSet.{u}} (φ : S ⟶ T) (n : ℕ) c a :
    realMap φ (chart S n c a) = chart T n (φ.app _ c) a := rfl

lemma chart_cont (S : SSet.{u}) (n : ℕ) c : Continuous (chart S n c) := by
  apply continuous_iSup_rng (i := n)
  apply continuous_iSup_rng (i := c)
  exact continuous_coinduced_rng

lemma realMap_cont {S T : SSet.{u}} (φ : S ⟶ T) : Continuous (realMap φ) := by
  apply continuous_iSup_dom.mpr
  intro n
  apply continuous_iSup_dom.mpr
  intro c
  rw [continuous_coinduced_dom]
  exact chart_cont T n (φ.app _ c)

def realHomeo {S T : SSet.{u}} (α : S ≅ T) : Realization S ≃ₜ Realization T where
  toFun := realMap α.hom
  invFun := realMap α.inv
  left_inv := by
    intro x
    induction x using Quot.ind with
    | mk p =>
      obtain ⟨n, c, a⟩ := p
      show chart S n (α.inv.app _ (α.hom.app _ c)) a = _
      rw [Iso.hom_inv_id_app_apply]
      rfl
  right_inv := by
    intro x
    induction x using Quot.ind with
    | mk p =>
      obtain ⟨n, c, a⟩ := p
      show chart T n (α.hom.app _ (α.inv.app _ c)) a = _
      rw [Iso.inv_hom_id_app_apply]
      rfl
  continuous_toFun := realMap_cont α.hom
  continuous_invFun := realMap_cont α.inv

end W250D

open CategoryTheory Simplicial Opposite in
theorem OMA.solution : type_of% @OMA.S_mo_456040.main :=
  ⟨fun P _ => ⟨⟨W250D.nerveIso P⟩, ⟨W250D.realHomeo (W250D.nerveIso P)⟩⟩,
   fun _ _ _ c => PartialOrder.mem_nerve_nonDegenerate_iff_strictMono c⟩
