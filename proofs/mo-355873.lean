import OMAStatements.S_mo_355873
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_355873.main := by
  intro K L _ _ _ _ B i
  have hb : B.basis.coord i (B.basis i) = 1 := by
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
  have : FiniteDimensional K L := B.finite
  set S : Set L := ((B.basis.coord i).ker : Set L) with hSdef
  have hcont : Continuous (B.basis.coord i) := LinearMap.continuous_of_finiteDimensional _
  have hSc : IsClosed S := by
    have : S = (B.basis.coord i) ⁻¹' {0} := by ext; simp [hSdef]
    rw [this]; exact isClosed_singleton.preimage hcont
  have hS0 : (0 : L) ∈ S := by simp [hSdef]
  have hnot : B.basis i ∉ S := by
    rw [hSdef, SetLike.mem_coe, LinearMap.mem_ker, hb]; exact one_ne_zero
  have hd : 0 < Metric.infDist (B.basis i) S :=
    (hSc.notMem_iff_infDist_pos ⟨0, hS0⟩).1 hnot
  refine ⟨hd, fun a => ?_⟩
  set x : L := ∑ j, a j • B.gen ^ (j : ℕ) with hx
  have hx' : x = ∑ j, a j • B.basis j := by simp [hx, PowerBasis.coe_basis]
  have hcx : B.basis.coord i x = a i := by
    rw [hx', Module.Basis.coord_apply, Module.Basis.repr_sum_self]
  by_cases hai : a i = 0
  · rw [hai, norm_zero]; positivity
  · have hy : B.basis i - (a i)⁻¹ • x ∈ S := by
      rw [hSdef, SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, hcx, hb,
        smul_eq_mul, inv_mul_cancel₀ hai, sub_self]
    have h1 := Metric.infDist_le_dist_of_mem (x := B.basis i) hy
    rw [dist_eq_norm, sub_sub_cancel, norm_smul, norm_inv] at h1
    have hpos : 0 < ‖a i‖ := norm_pos_iff.2 hai
    rw [inv_mul_eq_div, le_div_iff₀ hd]
    rw [le_inv_mul_iff₀ hpos] at h1
    linarith [mul_comm (‖a i‖) (Metric.infDist (B.basis i) S)]
