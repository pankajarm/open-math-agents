import OMAStatements.S_mo_149880
import Mathlib
-- Credit: @pankajarm
open TensorProduct

namespace OMA.X213w7_149880

theorem rank_tensor_eq (M : Type) [AddCommGroup M] :
    Module.rank ℚ (TensorProduct ℤ ℚ M) = Module.rank ℤ M :=
  (TensorProduct.isBaseChange ℤ M ℚ).rank_eq

theorem solution' : ∀ (Z V : Type) [AddCommGroup Z] [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
      (c : Z →+ V) (K_num : AddSubgroup Z),
      c.ker ≤ K_num →
      Module.Finite ℚ (TensorProduct ℤ ℚ (Z ⧸ K_num)) ∧
      Module.finrank ℚ (TensorProduct ℤ ℚ (Z ⧸ K_num)) ≤ Module.finrank ℚ V := by
  intro Z V _ _ _ _ c K hK
  -- injective map Z ⧸ ker c → V
  let f : (Z ⧸ c.ker) →ₗ[ℤ] V := (QuotientAddGroup.kerLift c).toIntLinearMap
  have hf : Function.Injective f := QuotientAddGroup.kerLift_injective c
  -- surjective map Z ⧸ ker c → Z ⧸ K
  let q : (Z ⧸ c.ker) →ₗ[ℤ] (Z ⧸ K) := (QuotientAddGroup.map c.ker K (AddMonoidHom.id Z) hK).toIntLinearMap
  have hq : Function.Surjective q := by
    intro y
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact ⟨(z : Z ⧸ c.ker), rfl⟩
  have h1 : Module.rank ℤ (Z ⧸ K) ≤ Module.rank ℤ (Z ⧸ c.ker) :=
    LinearMap.rank_le_of_surjective q hq
  have h2 : Module.rank ℤ (Z ⧸ c.ker) ≤ Module.rank ℤ V :=
    LinearMap.rank_le_of_injective f hf
  have h3 : Module.rank ℚ V = Module.rank ℤ V := IsFractionRing.rank_right_eq ℤ ℚ V
  have hle : Module.rank ℚ (TensorProduct ℤ ℚ (Z ⧸ K)) ≤ Module.rank ℚ V := by
    rw [rank_tensor_eq, h3]; exact h1.trans h2
  have hV : Module.rank ℚ V < Cardinal.aleph0 := Module.rank_lt_aleph0 ℚ V
  have hT : Module.rank ℚ (TensorProduct ℤ ℚ (Z ⧸ K)) < Cardinal.aleph0 := hle.trans_lt hV
  have hfin : Module.Finite ℚ (TensorProduct ℤ ℚ (Z ⧸ K)) := Module.rank_lt_aleph0_iff.1 hT
  refine ⟨hfin, ?_⟩
  exact Module.finrank_le_finrank_of_rank_le_rank (by simpa using hle) hV

end OMA.X213w7_149880

theorem OMA.solution : type_of% @OMA.S_mo_149880.main := OMA.X213w7_149880.solution'
