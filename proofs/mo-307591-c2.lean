import OMAStatements.S_mo_307591_c2
import Mathlib

namespace T1P307591

open Polynomial

lemma rank_unique (k : Type) [Field k] (n m : ℕ)
    (e : (Fin n → k[X]) ≃ₗ[k[X]] (Fin m → k[X])) : n = m := by
  have h := e.finrank_eq
  simpa using h

lemma exists_free (k : Type) [Field k] (M : Type) [AddCommGroup M] [Module k[X] M]
    [Module.Finite k[X] M] [Module.Projective k[X] M] :
    Nonempty (M ≃ₗ[k[X]] (Fin (Module.finrank k[X] M) → k[X])) := by
  have : Module.Flat k[X] M := inferInstance
  have : Module.IsTorsionFree k[X] M := inferInstance
  have : Module.Free k[X] M := inferInstance
  exact ⟨Module.finBasis k[X] M |>.equivFun⟩

end T1P307591

theorem OMA.solution : type_of% @OMA.S_mo_307591_c2.main := by
  intro k _ M _ _ _ _
  refine ⟨Module.finrank (Polynomial k) M, T1P307591.exists_free k M, ?_⟩
  rintro m ⟨e⟩
  obtain ⟨f⟩ := T1P307591.exists_free k M
  exact T1P307591.rank_unique k m _ (e.symm.trans f)
