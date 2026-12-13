import OMAStatements.S_mo_407382
import Mathlib
-- Credit: @pankajarm

namespace OMA.X217w1_407382

open OMA.S_mo_407382

def fwd {G : Type*} [Group G] (P : Subgroup G) (q : ExtBundle P) : (G ⧸ P) × G :=
  Quotient.liftOn q (fun a => ((a.1 : G ⧸ P), a.1 * a.2)) fun a b h => by
    rcases h with ⟨p, h1, h2⟩
    simp only [Prod.mk.injEq]
    constructor
    · rw [h1, QuotientGroup.eq]
      simp
    · rw [h1, h2]
      group

def bwd {G : Type*} [Group G] (P : Subgroup G) (x : (G ⧸ P) × G) : ExtBundle P :=
  Quotient.liftOn' x.1 (fun g => mkExt P (g, g⁻¹ * x.2)) fun a b h => by
    rw [QuotientGroup.leftRel_apply] at h
    refine Quotient.sound ⟨⟨a⁻¹ * b, h⟩, ?_, ?_⟩
    · simp
    · simp [mul_assoc]

def equiv {G : Type*} [Group G] (P : Subgroup G) : ExtBundle P ≃ (G ⧸ P) × G where
  toFun := fwd P
  invFun := bwd P
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h a =>
      show bwd P (fwd P (mkExt P a)) = mkExt P a
      simp only [fwd, bwd, mkExt, Quotient.liftOn_mk]
      show mkExt P (a.1, a.1⁻¹ * (a.1 * a.2)) = mkExt P a
      simp
  right_inv x := by
    obtain ⟨q, y⟩ := x
    induction q using QuotientGroup.induction_on with
    | H g =>
      show fwd P (mkExt P (g, g⁻¹ * y)) = _
      simp [fwd, mkExt]

end OMA.X217w1_407382

theorem OMA.solution : type_of% @OMA.S_mo_407382.main := by
  intro G _ P
  refine ⟨OMA.X217w1_407382.equiv P, fun g h => rfl, fun q k => ?_⟩
  induction q using Quotient.inductionOn with
  | h a =>
    show OMA.X217w1_407382.fwd P (OMA.S_mo_407382.mkExt P (a.1, a.2 * k)) = _
    simp [OMA.X217w1_407382.equiv, OMA.X217w1_407382.fwd, OMA.S_mo_407382.mkExt, mul_assoc]
