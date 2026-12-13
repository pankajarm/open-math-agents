import OMAStatements.S_mo_515423
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_515423.main := by
  intro X _ _ _
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq X
  let Φ : C(X, ℂ) →⋆ₐ[ℂ] (ℕ → ℂ) :=
    { toFun := fun f n => f (u n)
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl
      map_star' := fun _ => rfl }
  refine ⟨Φ, fun f g h => ?_⟩
  have h' : ∀ n, f (u n) = g (u n) := fun n => congrFun h n
  exact ContinuousMap.ext fun x =>
    congrFun (hu.equalizer f.continuous g.continuous (funext h')) x
