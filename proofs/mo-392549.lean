import OMAStatements.S_mo_392549
import Mathlib

open AlgebraicGeometry CategoryTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_392549.main) := by
  intro h
  obtain ⟨f, -⟩ := h ∅ (Scheme.emptyTo _) inferInstance inferInstance inferInstance
    inferInstance (fun K _ _ _ _ _ => by
      rw [dense_iff_closure_eq]; exact Subsingleton.elim _ _)
  have x : Spec (.of ℚ) := IsLocalRing.closedPoint ℚ
  exact (IsEmpty.false (f x)).elim
