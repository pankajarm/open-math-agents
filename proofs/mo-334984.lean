import OMAStatements.S_mo_334984
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_334984.main := by
  intro F _ _ E _ A _ _ _ κ n hn hfin f g
  constructor
  · have hc : (f : E.FunctionField) - (g : E.FunctionField) = ((f - g : A) : E.FunctionField) := rfl
    rw [hc, ← ValuationSubring.valuation_lt_one_iff, ← sub_eq_zero, ← map_sub,
      IsLocalRing.residue_eq_zero_iff]
  · have : FiniteDimensional F κ := Module.finite_of_finrank_pos (by omega)
    have : Algebra.IsAlgebraic F κ := inferInstance
    let σ0 : κ →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
    constructor
    · intro h σ; rw [h]
    · intro h
      exact σ0.toRingHom.injective (h σ0)
