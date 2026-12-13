import OMAStatements.S_mo_506997
import Mathlib
-- Credit: @pankajarm

namespace OMA.X212A

def sdpEquiv {N G : Type} [Group N] [Group G] (φ : G →* MulAut N) :
    SemidirectProduct N G φ ≃ N × G where
  toFun x := (x.left, x.right)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma card_sdp {N G : Type} [Group N] [Group G] (φ : G →* MulAut N) :
    Nat.card (SemidirectProduct N G φ) = Nat.card N * Nat.card G := by
  rw [Nat.card_congr (sdpEquiv φ), Nat.card_prod]

lemma card_A5 : Nat.card (alternatingGroup (Fin 5)) = 60 := by
  rw [Nat.card_eq_fintype_card, card_alternatingGroup, Fintype.card_fin]
  rfl

lemma card_Z2 : Nat.card (Multiplicative (ZMod 2)) = 2 := by
  rw [Nat.card_eq_fintype_card]
  rfl

theorem disproof' : ¬ (type_of% @OMA.S_mo_506997.main) := by
  rintro ⟨φ₁, φ₂, h⟩
  rw [card_sdp, card_sdp, card_A5, card_Z2] at h
  norm_num at h

end OMA.X212A

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_506997.main) := OMA.X212A.disproof'
