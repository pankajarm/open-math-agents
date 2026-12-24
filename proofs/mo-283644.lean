import OMAStatements.S_mo_283644
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_283644.main := by
  intro K μ L hmono hcard hcov
  have h1 : OMA.S_mo_283644.CoversAll L (Order.succ (max (Cardinal.mk K) μ)).ord := by
    intro X
    obtain ⟨a, hX, ha⟩ := hcov X
    have : a < (Order.succ (max (Cardinal.mk K) μ)).ord :=
      Cardinal.lt_ord.2 (Order.lt_succ_iff.2 ha)
    exact hmono this.le hX
  have huniv : ∀ a, OMA.S_mo_283644.CoversAll L a → Cardinal.mk (L a) = 2 ^ Cardinal.mk K := by
    intro a ha
    have : L a = Set.univ := Set.eq_univ_of_forall ha
    rw [this, Cardinal.mk_univ, Cardinal.mk_set]
  have h2 : ∀ a, OMA.S_mo_283644.CoversAll L a → (Order.succ (Cardinal.mk K)).ord ≤ a := by
    intro a ha
    by_contra h
    have h' : a.card ≤ Cardinal.mk K :=
      Order.lt_succ_iff.1 (Cardinal.lt_ord.1 (lt_of_not_ge h))
    have := hcard a
    rw [huniv a ha, max_eq_left h'] at this
    exact absurd this (not_le.2 (Cardinal.cantor _))
  refine ⟨h1, h2, fun hμ => ?_⟩
  rw [max_eq_left hμ] at h1
  refine ⟨⟨h1, h2⟩, le_antisymm ?_ (Order.succ_le_of_lt (Cardinal.cantor _))⟩
  have := hcard (Order.succ (Cardinal.mk K)).ord
  rw [huniv _ h1, Cardinal.card_ord, max_eq_right (Order.le_succ _)] at this
  exact this
