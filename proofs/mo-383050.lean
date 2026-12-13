import OMAStatements.S_mo_383050
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_383050

theorem blockPerm_toMatrix' {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    LinearMap.toMatrix' (blockPerm σ) =
      Equiv.Perm.permMatrix ℝ (Equiv.prodCongrLeft (fun _ : Fin 2 => σ⁻¹) : Equiv.Perm (Fin k × Fin 2)) := by
  ext ⟨a, b⟩ ⟨c, e⟩
  rw [LinearMap.toMatrix'_apply]
  unfold Equiv.Perm.permMatrix
  rw [PEquiv.toMatrix_apply]
  simp only [blockPerm, LinearMap.coe_mk, AddHom.coe_mk, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq, Equiv.prodCongrLeft_apply]
  rw [Pi.single_apply]

theorem blockPerm_det {k : ℕ} (σ : Equiv.Perm (Fin k)) : LinearMap.det (blockPerm σ) = 1 := by
  rw [← LinearMap.det_toMatrix', blockPerm_toMatrix', Matrix.det_permutation,
    Equiv.Perm.sign_prodCongrLeft]
  simp

end OMA.S_mo_383050

open OMA.S_mo_383050 in
theorem OMA.solution : type_of% @OMA.S_mo_383050.main := by
  intro k
  refine ⟨?_, ?_, blockPerm_det⟩
  · ext v p; simp [blockPerm]
  · intro σ τ; ext v p; simp [blockPerm, mul_inv_rev]
