import OMAStatements.S_mo_219360
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_219360.main := by
  intro R S _ _ _ _
  have key : ∀ r : R, r ∈ (OMA.S_mo_219360.conductor R S).comap (algebraMap R S) ↔
      r ∈ Module.annihilator R (S ⧸ LinearMap.range (Algebra.linearMap R S)) := by
    intro r
    rw [Ideal.mem_comap, Module.mem_annihilator]
    constructor
    · intro h m
      induction m using Submodule.Quotient.induction_on with
      | H t =>
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Algebra.smul_def]
        exact h t
    · intro h t
      have := h (Submodule.Quotient.mk t)
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Algebra.smul_def] at this
      exact this
  have hJ : (OMA.S_mo_219360.conductor R S).comap (algebraMap R S) =
      Module.annihilator R (S ⧸ LinearMap.range (Algebra.linearMap R S)) := Ideal.ext key
  refine ⟨?_, hJ, ?_⟩
  · intro D
    constructor
    · intro h x hx
      have := h hx 1
      simpa using this
    · intro h x hx t
      exact h _ (D.mul_mem_right t hx)
  · rw [hJ, Module.support_eq_zeroLocus]
