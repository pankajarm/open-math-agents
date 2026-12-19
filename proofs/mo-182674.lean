import OMAStatements.S_mo_182674
import Mathlib

-- Credit: @pankajarm

namespace OMA.S_mo_182674.Pf

theorem cyc (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 257) :
    IsCyclotomicExtension {257} ℚ (IntermediateField.adjoin ℚ {ζ}) := by
  change IsCyclotomicExtension {257} ℚ (IntermediateField.adjoin ℚ {ζ}).toSubalgebra
  have hi : IsIntegral ℚ ζ := (hζ.isIntegral (by norm_num)).tower_top
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hi.isAlgebraic]
  exact hζ.adjoin_isCyclotomicExtension ℚ

instance fact257 : Fact (Nat.Prime 257) := ⟨by norm_num⟩

theorem full : type_of% @OMA.S_mo_182674.main := by
  intro ζ hζ
  have := cyc ζ hζ
  let e := IsCyclotomicExtension.autEquivPow (IntermediateField.adjoin ℚ {ζ})
    (Polynomial.cyclotomic.irreducible_rat (n := 257) (by norm_num))
  constructor
  · exact isCyclic_of_surjective e.symm.toMonoidHom e.symm.surjective
  · rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, ZMod.card_units]

end OMA.S_mo_182674.Pf

theorem OMA.solution : type_of% @OMA.S_mo_182674.main := OMA.S_mo_182674.Pf.full
