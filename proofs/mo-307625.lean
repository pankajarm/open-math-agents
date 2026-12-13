import OMAStatements.S_mo_307625
import Mathlib
-- Credit: @pankajarm

open scoped TensorProduct

namespace OMA.X307625

theorem part1 {K3 E : Type*} (i : K3 → K3) (j : E → E)
    (hi : ∀ b, i (i b) = b) (hf : ∀ b, i b ≠ b) (hj : ∀ e, j (j e) = e) :
    let τ : K3 × E → K3 × E := fun p => (i p.1, j p.2)
    (∀ p, τ (τ p) = p) ∧ (∀ p, τ p ≠ p) := by
  intro τ
  refine ⟨fun p => ?_, fun p h => ?_⟩
  · simp only [τ, hi, hj]
  · exact hf p.1 (congrArg Prod.fst h)

section
variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  [Module.Finite ℂ M] [Module.Finite ℂ N]

theorem kd_id (f : M ⊗[ℂ] N →ₗ[ℂ] M ⊗[ℂ] N) (hf : ∀ v, f v = v) :
    Module.finrank ℂ (LinearMap.ker (f - LinearMap.id)) = Module.finrank ℂ M * Module.finrank ℂ N := by
  have : LinearMap.ker (f - LinearMap.id) = ⊤ := by
    ext v; simp [hf]
  rw [this, finrank_top, Module.finrank_tensorProduct]

theorem kd_neg (f : M ⊗[ℂ] N →ₗ[ℂ] M ⊗[ℂ] N) (hf : ∀ v, f v = -v) :
    Module.finrank ℂ (LinearMap.ker (f - LinearMap.id)) = 0 := by
  have : LinearMap.ker (f - LinearMap.id) = ⊥ := by
    ext v
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, hf, LinearMap.id_apply, Submodule.mem_bot]
    constructor
    · intro h
      have h2 : (2 : ℂ) • v = 0 := by
        rw [two_smul, ← neg_eq_zero, neg_add, ← sub_eq_add_neg]; exact h
      exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
    · intro h; simp [h]
  rw [this, finrank_bot]

theorem kd_zero (f : M ⊗[ℂ] N →ₗ[ℂ] M ⊗[ℂ] N) (h0 : Module.finrank ℂ M = 0 ∨ Module.finrank ℂ N = 0) :
    Module.finrank ℂ (LinearMap.ker (f - LinearMap.id)) = 0 := by
  have h := Submodule.finrank_le (LinearMap.ker (f - LinearMap.id))
  rw [Module.finrank_tensorProduct] at h
  rcases h0 with h0 | h0 <;> rw [h0] at h <;> simpa using h

theorem map_id_id (v : M ⊗[ℂ] N) : TensorProduct.map LinearMap.id LinearMap.id v = v := by
  simp

theorem map_neg_id (v : M ⊗[ℂ] N) : TensorProduct.map (-LinearMap.id) LinearMap.id v = -v := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [TensorProduct.neg_tmul]
  | add x y hx hy => rw [map_add, hx, hy, neg_add]

theorem map_id_neg (v : M ⊗[ℂ] N) : TensorProduct.map LinearMap.id (-LinearMap.id) v = -v := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [TensorProduct.tmul_neg]
  | add x y hx hy => rw [map_add, hx, hy, neg_add]

theorem map_neg_neg (v : M ⊗[ℂ] N) : TensorProduct.map (-LinearMap.id) (-LinearMap.id) v = v := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [TensorProduct.tmul_neg, TensorProduct.neg_tmul]
  | add x y hx hy => rw [map_add, hx, hy]

end

theorem solve : type_of% @OMA.S_mo_307625.main := by
  refine ⟨fun K3 E i j hi hf hj => part1 i j hi hf hj, ?_⟩
  intro H_B _ _ _ H_E _ _ _ hB0 hB1 hB2 hE0 hE1 ι_B ι_E hιB0 hιB2 hιE0 hιE1 invDim
  refine ⟨?_, ?_, ?_, ?_⟩
  · show Module.finrank ℂ (LinearMap.ker (TensorProduct.map (ι_B 0) (ι_E 0) - LinearMap.id)) = 1
    rw [hιB0, hιE0, kd_id _ map_id_id, hB0, hE0]
  · show Module.finrank ℂ (LinearMap.ker (TensorProduct.map (ι_B 1) (ι_E 0) - LinearMap.id)) +
      Module.finrank ℂ (LinearMap.ker (TensorProduct.map (ι_B 0) (ι_E 1) - LinearMap.id)) = 0
    rw [kd_zero _ (Or.inl hB1), hιB0, hιE1, kd_neg _ map_id_neg]
  · show Module.finrank ℂ (LinearMap.ker (TensorProduct.map (ι_B 2) (ι_E 0) - LinearMap.id)) +
      Module.finrank ℂ (LinearMap.ker (TensorProduct.map (ι_B 1) (ι_E 1) - LinearMap.id)) = 0
    rw [kd_zero _ (Or.inl hB1), hιB2, hιE0, kd_neg _ map_neg_id]
  · show Module.finrank ℂ (LinearMap.ker (TensorProduct.map (ι_B 2) (ι_E 1) - LinearMap.id)) = 1
    rw [hιB2, hιE1, kd_id _ map_neg_neg, hB2, hE1]

end OMA.X307625

theorem OMA.solution : type_of% @OMA.S_mo_307625.main := OMA.X307625.solve
