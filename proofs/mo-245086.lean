import OMAStatements.S_mo_245086
import Mathlib

open scoped nonZeroDivisors in
theorem OMA.solution : type_of% @OMA.S_mo_245086.main := by
  intro A K L _ _ _ _ _ _ _ _ _ _ _ _
  have hTL : Module.IsTorsionFree A L := Module.IsTorsionFree.trans_faithfulSMul A K L
  have hTC : Module.IsTorsionFree A (integralClosure A L) := IsIntegralClosure.isTorsionFree A L
  have hFree : Module.Free A (integralClosure A L) := inferInstance
  have hLoc : IsLocalization (Algebra.algebraMapSubmonoid (integralClosure A L) A⁰) L :=
    IsIntegralClosure.isLocalization A K L (integralClosure A L)
  let b := Module.Basis.localizationLocalization K A⁰ L (Module.Free.chooseBasis A (integralClosure A L))
  have hr : Module.finrank A (integralClosure A L) = Module.finrank K L := by
    rw [Module.finrank_eq_card_chooseBasisIndex, Module.finrank_eq_card_basis b]
  exact ⟨(Module.finBasisOfFinrankEq A (integralClosure A L) hr)⟩
