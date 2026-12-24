import OMAStatements.S_mo_360738
import Mathlib

open OMA.S_mo_360738 in
theorem OMA.solution : type_of% @OMA.S_mo_360738.main := by
  refine ⟨fun x a i => match a with
    | none => (i.2 == x i.1)
    | some p => decide (i ∈ p.1), ?_, ?_, ?_⟩
  · refine continuous_pi fun a => continuous_pi fun i => ?_
    cases a with
    | none =>
      exact (continuous_of_discreteTopology (f := fun b : Bool => i.2 == b)).comp (continuous_apply i.1)
    | some p => exact continuous_const
  · intro x pos neg h
    refine ⟨fun n => some (pos, n), fun a b hab => by simpa using hab, fun n => ⟨?_, ?_⟩⟩
    · intro i hi
      simpa using hi
    · intro i hi
      simpa using Finset.disjoint_right.mp h hi
  · intro x y
    constructor
    · rintro ⟨e, he⟩
      have h0 : e none = none := by
        cases h : e none with
        | none => rfl
        | some p =>
          exfalso
          have hsub : ∀ k : ℕ, k ∈ p.1.image Prod.fst := by
            intro k
            have := he none (k, x k)
            rw [h] at this
            simp at this
            exact Finset.mem_image.mpr ⟨_, this, rfl⟩
          exact Infinite.exists_notMem_finset (p.1.image Prod.fst) |>.elim fun k hk => hk (hsub k)
      funext k
      have := he none (k, x k)
      rw [h0] at this
      simpa using this
    · rintro rfl
      exact ⟨Equiv.refl _, fun _ _ => rfl⟩
