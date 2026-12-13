import OMAStatements.S_mo_429107
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_429107.main := by
  intro G B _ _ _ n
  let D : Subgroup G :=
    { carrier := {σ | ∀ b : B, σ • b ∈ n ↔ b ∈ n}
      mul_mem' := by
        intro a c ha hc b
        simp only [Set.mem_setOf_eq] at *
        rw [mul_smul, ha, hc]
      one_mem' := by
        intro b
        simp
      inv_mem' := by
        intro a ha b
        simp only [Set.mem_setOf_eq] at *
        rw [← ha (a⁻¹ • b), smul_inv_smul] }
  let S : Subring B :=
    { carrier := {b | ∀ σ ∈ D, σ • b = b}
      mul_mem' := by
        intro x y hx hy σ hσ
        rw [smul_mul', hx σ hσ, hy σ hσ]
      one_mem' := by
        intro σ _
        exact smul_one σ
      add_mem' := by
        intro x y hx hy σ hσ
        rw [smul_add, hx σ hσ, hy σ hσ]
      zero_mem' := by
        intro σ _
        exact smul_zero σ
      neg_mem' := by
        intro x hx σ hσ
        rw [smul_neg, hx σ hσ] }
  exact ⟨D, S, fun σ => Iff.rfl, fun b => Iff.rfl⟩
