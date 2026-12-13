import OMAStatements.S_mo_364843
import Mathlib.RingTheory.TotallySplit
import Mathlib.FieldTheory.PrimitiveElement

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_364843.main := by
  intro F K L _ _ _ _ _ _ _ _
  have : Algebra.FormallyEtale F K := Algebra.FormallyEtale.of_isSeparable F K
  obtain ⟨n, ⟨e⟩⟩ := Algebra.IsFiniteSplit.nonempty_algEquiv_fun L (L ⊗[F] K)
  have hn : n = Fintype.card (K →ₐ[F] L) := by
    rw [AlgHom.card]
    have h1 := e.toLinearEquiv.finrank_eq
    rw [Module.finrank_fin_fun, Module.finrank_baseChange] at h1
    exact h1.symm
  exact ⟨e.trans (AlgEquiv.piCongrLeft' L (fun _ => L) (Fintype.equivFinOfCardEq hn.symm).symm)⟩
