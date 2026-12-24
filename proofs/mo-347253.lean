import OMAStatements.S_mo_347253
import Mathlib

open OMA.S_mo_347253 in
theorem OMA.solution : type_of% @OMA.S_mo_347253.main := by
  intro T O C R _ _ _ π S _ edge d hp path inc
  have good (x : T) : ∀ r : R, cell S (π x) r ∈ d.range := by
    obtain ⟨y, hy, p⟩ := path x
    induction p using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro r
      have h : cell S (π y) r = 0 := by
        funext j
        simp [cell, show j.val ≠ π y from fun e => hy (e ▸ j.property)]
      rw [h]
      exact zero_mem _
    | @head a b e p ih =>
      intro r
      by_cases ha : π a ∈ S
      · by_cases he : π a = π b
        · rw [he]
          exact ih r
        obtain ⟨c,s,hc⟩ := inc a b e he ha r
        have h := sub_mem (show d c ∈ d.range from ⟨c,rfl⟩) (ih s)
        rw [hc, add_sub_cancel_right] at h
        exact h
      · have h : cell S (π a) r = 0 := by
          funext j
          simp [cell, show j.val ≠ π a from fun e => ha (e ▸ j.property)]
        rw [h]
        exact zero_mem _
  intro f
  have h : (∑ i : S, cell S i.val (f i)) ∈ d.range := by
    apply sum_mem
    intro i _
    obtain ⟨x,hx⟩ := hp i.val
    rw [← hx]
    exact good x _
  have eq : (∑ i : S, cell S i.val (f i)) = f := by
    funext j
    simp [Finset.sum_apply, cell, Subtype.val_inj, eq_comm]
  rw [eq] at h
  exact h
