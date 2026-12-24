import OMAStatements.S_mo_354801

namespace OMA.S_mo_354801.Sol4

instance fact5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩

theorem two_ne : (2 : ZMod 5) ≠ 0 := by decide

theorem two_sq : (2 : ZMod 5) ^ 2 ≠ 1 := by decide

end OMA.S_mo_354801.Sol4

open OMA.S_mo_354801.Sol4 in
theorem OMA.solution : type_of% @OMA.S_mo_354801.main := by
  have h1 : ∀ (F : Type) [Field F], (∃ a : F, a ≠ 0 ∧ a ^ 2 ≠ 1) →
      commutator (Matrix.SpecialLinearGroup (Fin 2) F) = ⊤ :=
    fun F _ ⟨a, ha, hasq⟩ => Matrix.SL2.commutator_eq_top ha hasq
  refine ⟨h1, h1 (ZMod 5) ⟨2, two_ne, two_sq⟩, ?_⟩
  refine ⟨⟨Matrix.SpecialLinearGroup.transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (1 : ZMod 5), 1, ?_⟩⟩
  intro h
  have := congrArg (fun A : Matrix.SpecialLinearGroup (Fin 2) (ZMod 5) => (A : Matrix (Fin 2) (Fin 2) (ZMod 5)) 0 1) h
  simp [Matrix.SpecialLinearGroup.transvection, Matrix.transvection] at this
