import OMAStatements.S_mo_234713
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_234713.main := by
  intro K _ p
  refine ⟨Polynomial.card_roots' p, fun s hs hp => ?_⟩
  classical
  calc s.card ≤ p.roots.toFinset.card := by
        apply Finset.card_le_card
        intro x hx
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
        exact hs x hx
    _ ≤ Multiset.card p.roots := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := Polynomial.card_roots' p
