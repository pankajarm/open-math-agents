import OMAStatements.S_mo_44152_c2
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Field.Basic

open OMA.S_mo_44152_c2

private theorem formula {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    (ℓ : Kˣ → K) (N : M →ₗ[K] M) (a b : Kˣ) (v : M) :
    move ℓ N a b v = v + ℓ (b/a) • N v := by
  simp [move]

theorem OMA.solution : type_of% @OMA.S_mo_44152_c2.main := by
  intro K M _ _ _ ℓ N logmul sq
  have z : ℓ 1 = 0 := by
    apply add_left_cancel (a := ℓ 1)
    rw [← logmul, mul_one, add_zero]
  have successive (a b c : Kˣ) (v : M) :
      move ℓ N a b (move ℓ N b c v) = move ℓ N a c v := by
    have h : ℓ (c/a) = ℓ (c/b) + ℓ (b/a) := by
      rw [← logmul, div_mul_div_cancel]
    rw [formula, formula, formula, map_add, map_smul, sq, smul_zero,
      add_zero, h, add_smul, add_assoc]
  refine ⟨successive, ?_, ?_, ?_⟩
  · intro a b v
    rw [successive, formula, div_self', z, zero_smul, add_zero]
  · intro W _ _ P F intertwine a b v
    rw [formula, formula, map_add, map_smul, intertwine]
  · intro e f he a b
    subst e
    rw [formula, formula, sq, smul_zero, add_zero]
    exact ⟨rfl, rfl⟩
