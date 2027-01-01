import OMAStatements.S_mo_206425_c2
import Mathlib

namespace MO206425Aux

open OMA.S_mo_206425_c2

variable {n : ℕ}

def rotE : Cell n ≃ Cell n := Equiv.prodCongr Fin.revPerm Fin.revPerm

lemma rotE_apply (c : Cell n) : rotE c = rot c := rfl

lemma rot_rot (c : Cell n) : rot (rot c) = c := by
  simp [rot]

lemma rot_lt {c d : Cell n} (h : c < d) : rot d < rot c := by
  rw [Prod.lt_iff] at h ⊢
  simp only [rot]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨Fin.rev_lt_rev.mpr h1, Fin.rev_le_rev.mpr h2⟩
  · exact Or.inr ⟨Fin.rev_le_rev.mpr h1, Fin.rev_lt_rev.mpr h2⟩

/-- Rotate and complement. -/
def rc (T : SYT n) : SYT n :=
  ⟨rotE.trans (T.1.trans Fin.revPerm), fun c d h => by
    simp only [Equiv.trans_apply, Fin.revPerm_apply, rotE_apply]
    exact Fin.rev_lt_rev.mpr (T.2 (rot_lt h))⟩

lemma rc_apply (T : SYT n) (c : Cell n) : (rc T).1 c = (T.1 (rot c)).rev := rfl

lemma rc_rc (T : SYT n) : rc (rc T) = T := by
  apply Subtype.ext; apply Equiv.ext; intro c
  rw [rc_apply, rc_apply, rot_rot, Fin.rev_rev]

/-- Transpose. -/
def tr (T : SYT n) : SYT n :=
  ⟨(Equiv.prodComm _ _).trans T.1, fun c d h => by
    simp only [Equiv.trans_apply, Equiv.prodComm_apply]
    exact T.2 (Prod.swap_lt_swap.mpr h)⟩

lemma tr_apply (T : SYT n) (c : Cell n) : (tr T).1 c = T.1 c.swap := rfl

lemma tr_tr (T : SYT n) : tr (tr T) = T := by
  apply Subtype.ext; apply Equiv.ext; intro c
  rw [tr_apply, tr_apply, Prod.swap_swap]

end MO206425Aux

open OMA.S_mo_206425_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_206425_c2.main := by
  intro n a b x y
  constructor
  · apply Nat.card_congr
    refine Equiv.subtypeEquiv
      ⟨MO206425Aux.rc, MO206425Aux.rc, MO206425Aux.rc_rc, MO206425Aux.rc_rc⟩ ?_
    intro T
    change _ ↔ (MO206425Aux.rc T).1 (rot a) = x.rev ∧ (MO206425Aux.rc T).1 (rot b) = y.rev
    rw [MO206425Aux.rc_apply, MO206425Aux.rc_apply, MO206425Aux.rot_rot, MO206425Aux.rot_rot,
      Fin.rev_inj, Fin.rev_inj]
  · apply Nat.card_congr
    refine Equiv.subtypeEquiv
      ⟨MO206425Aux.tr, MO206425Aux.tr, MO206425Aux.tr_tr, MO206425Aux.tr_tr⟩ ?_
    intro T
    change _ ↔ (MO206425Aux.tr T).1 a.swap = x ∧ (MO206425Aux.tr T).1 b.swap = y
    rw [MO206425Aux.tr_apply, MO206425Aux.tr_apply, Prod.swap_swap, Prod.swap_swap]
