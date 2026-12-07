import OMAStatements.S_mo_250209
import Mathlib

open scoped TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_250209.main := by
  intro R B S _ _ _ _ _ _ _ _ b t
  intro bS
  have : Module.Free S (S ⊗[R] B) := Module.free_of_flat_of_isLocalRing
  rw [LinearMap.eval_charpoly, ← LinearMap.isUnit_iff_isUnit_det]
  have e : (algebraMap S (Module.End S (S ⊗[R] B)) t - Algebra.lmul S (S ⊗[R] B) bS)
      = Algebra.lmul S (S ⊗[R] B) (algebraMap S (S ⊗[R] B) t - bS) := by
    rw [map_sub, AlgHom.commutes]
  rw [e]
  constructor
  · intro h
    obtain ⟨u, hu⟩ := h
    refine IsUnit.of_mul_eq_one (((u⁻¹ : (Module.End S (S ⊗[R] B))ˣ) : Module.End S (S ⊗[R] B)) 1) ?_
    have h1 := congrArg (fun g : Module.End S (S ⊗[R] B) => g 1) u.mul_inv
    simp only [hu, Module.End.mul_apply, Module.End.one_apply] at h1
    simpa [sub_mul] using h1
  · intro h
    exact h.map _
