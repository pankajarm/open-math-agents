import OMAStatements.S_mo_265361
import Mathlib

open Set in
theorem OMA.solution : type_of% @OMA.S_mo_265361.main := by
  intro A _ _ _ eval z hR
  set S := (Submodule.span ℂ (range (eval ∘ z))).topologicalClosure with hSdef
  have hSc : IsClosed (S : Set (StrongDual ℂ A)) := Submodule.isClosed_topologicalClosure _
  have hsub : ∀ n, eval (z n) ∈ S := fun n =>
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩)
  ext φ
  constructor
  · intro hφ a ha
    let T : Submodule ℂ (StrongDual ℂ A) :=
      { carrier := {ψ | ψ a = 0}
        add_mem' := by intro x y hx hy; simp_all
        zero_mem' := by simp
        smul_mem' := by intro c x hx; simp_all }
    have hT : IsClosed (T : Set (StrongDual ℂ A)) :=
      isClosed_eq (continuous_eval_const a) continuous_const
    have h1 : Submodule.span ℂ (range (eval ∘ z)) ≤ T := by
      rw [Submodule.span_le]
      rintro _ ⟨n, rfl⟩
      exact ha n
    exact Submodule.topologicalClosure_minimal _ h1 hT hφ
  · intro hφ
    by_contra hn
    have : IsClosed (S : Set (StrongDual ℂ A)) := hSc
    let _inst : NormedAddCommGroup (StrongDual ℂ A ⧸ S) := inferInstance
    have hq : S.mkQ φ ≠ 0 := by
      rw [Ne, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact hn
    obtain ⟨g, -, hg⟩ := exists_dual_vector ℂ (S.mkQ φ) (by rwa [Ne, norm_eq_zero])
    obtain ⟨a, ha⟩ := hR (g.comp S.mkQL)
    have key : ∀ ψ : StrongDual ℂ A, ψ a = g (S.mkQ ψ) := by
      intro ψ
      have := congrArg (fun F => F ψ) ha
      simpa using this
    have h0 : ∀ n, eval (z n) a = 0 := by
      intro n
      rw [key, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).mpr (hsub n), map_zero]
    have := hφ a h0
    rw [key, hg] at this
    exact hq (norm_eq_zero.mp (Complex.ofReal_eq_zero.mp this))

