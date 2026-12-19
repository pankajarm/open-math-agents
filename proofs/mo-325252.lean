import OMAStatements.S_mo_325252
import Mathlib
-- Credit: @pankajarm

noncomputable def OMA.mo325252_act (g : Multiplicative (ZMod 2)) : ℤ × ℤ →+ ℤ × ℤ :=
  if g = 1 then AddMonoidHom.id _ else (AddEquiv.prodComm : ℤ × ℤ ≃+ ℤ × ℤ).toAddMonoidHom

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_325252.main) := by
  intro h
  obtain ⟨P, hP1, hP2⟩ := h (Multiplicative (ZMod 2)) (ℤ × ℤ) OMA.mo325252_act
    (by intro a; simp [OMA.mo325252_act])
    (by
      intro g k a
      have hg : ∀ g : Multiplicative (ZMod 2), g = 1 ∨ g = Multiplicative.ofAdd 1 := by
        intro g
        induction g using Multiplicative.rec with
        | ofAdd x =>
          fin_cases x
          · left; rfl
          · right; rfl
      have e1 : (Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd 1 = 1 := by decide
      have e2 : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
      rcases hg g with rfl | rfl <;> rcases hg k with rfl | rfl <;>
        simp [OMA.mo325252_act, e1, e2])
  have hs : ∀ a : ℤ × ℤ, P a.swap = P a := by
    intro a
    have := hP1 (Multiplicative.ofAdd 1) a
    simpa [OMA.mo325252_act, show (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 by decide] using this
  have h11 : P (1, 1) = (1, 1) := by
    apply hP2
    intro g
    unfold OMA.mo325252_act
    split_ifs <;> simp
  have hsplit : ((1 : ℤ), (1 : ℤ)) = (1, 0) + (0, 1) := by simp
  rw [hsplit, map_add, show ((0 : ℤ), (1 : ℤ)) = ((1 : ℤ), (0 : ℤ)).swap from rfl, hs] at h11
  have := congrArg Prod.fst h11
  simp at this
  omega
