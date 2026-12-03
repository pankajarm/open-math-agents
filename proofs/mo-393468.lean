import OMAStatements.S_mo_393468
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_393468.main := by
  intro K _ _ d A Q p hpQ hp0
  refine le_trans ?_ (MvPolynomial.schwartz_zippel_sup_sum hp0 A)
  gcongr 1
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro x hx
  rw [Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, hx.2 p hpQ⟩
