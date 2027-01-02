import OMAStatements.S_mo_331421_c2
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open OMA.S_mo_331421_c2

theorem OMA.solution : type_of% @OMA.S_mo_331421_c2.main := by
  intro A _ g
  let forget : Labels A (g+1) → Labels A g := fun x j => x j.succ
  have left : Function.LeftInverse forget extend := by
    intro x
    funext j
    exact Fin.cons_succ _ _ _
  have label (x : Labels A (g+1)) :
      x ∈ Set.range (extend : Labels A g → Labels A (g+1)) ↔ x 0 = (0,0) := by
    constructor
    · rintro ⟨y, rfl⟩
      exact Fin.cons_zero _ _
    · intro h
      refine ⟨forget x, ?_⟩
      unfold extend
      rw [← h]
      exact Fin.cons_self_tail x
  have image (z : HZero A (g+1)) :
      z ∈ Set.range (stabilize A g) ↔ ∀ x, x 0 ≠ (0,0) → z x = 0 := by
    change z ∈ Set.range (Finsupp.mapDomain extend) ↔ _
    rw [Finsupp.mem_range_mapDomain_iff _ left.injective]
    simp only [label]
  refine ⟨?_, ?_, image, ?_⟩
  · intro x
    apply Finset.sum_eq_zero
    intro j _
    rw [add_comm, add_sub_cancel_right, sub_self]
  · refine ⟨Finsupp.lmapDomain ℤ ℤ forget, fun z => ?_⟩
    change Finsupp.mapDomain forget (Finsupp.mapDomain extend z) = z
    rw [← Finsupp.mapDomain_comp, show forget ∘ extend = id from funext left]
    exact Finsupp.mapDomain_id
  constructor
  · intro h
    have trivialLabel (a : A) : a = 0 := by
      let x : Labels A (g+1) := fun _ => (a,0)
      have hmem := (image (Finsupp.single x 1)).mp (h _)
      by_contra ha
      have hz := hmem x (fun hx => ha (congrArg Prod.fst hx))
      rw [Finsupp.single_eq_same] at hz
      exact one_ne_zero hz
    exact ⟨fun a b => (trivialLabel a).trans (trivialLabel b).symm⟩
  · intro h z
    exact (image z).mpr fun x hx => (hx (Subsingleton.elim _ _)).elim
