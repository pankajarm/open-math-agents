import OMAStatements.S_mo_469838

namespace OMA.P_mo_469838

open OMA.S_mo_469838

private def orientMat (p : Fin 4 → Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => p i.succ j - p 0 j

private def orientDet (p : Fin 4 → Fin 3 → ℝ) : ℝ :=
  (orientMat p).det

private lemma continuous_orientDet : Continuous orientDet := by
  unfold orientDet orientMat
  refine Continuous.matrix_det ?_
  refine continuous_pi fun i => continuous_pi fun j => ?_
  exact ((continuous_apply j).comp (continuous_apply i.succ)).sub
    ((continuous_apply j).comp (continuous_apply 0))

private lemma orientDet_ne_zero {p : Fin 4 → Fin 3 → ℝ} (hp : AffineIndependent ℝ p) :
    orientDet p ≠ 0 := by
  have hli : LinearIndependent ℝ (orientMat p).row := by
    have h1 := (affineIndependent_iff_linearIndependent_vsub ℝ p (0 : Fin 4)).mp hp
    have hcomp : (orientMat p).row =
        (fun j : {x : Fin 4 // x ≠ 0} => p j.1 -ᵥ p 0) ∘
          fun i : Fin 3 => ⟨i.succ, Fin.succ_ne_zero i⟩ := by
      ext i j; rfl
    rw [hcomp]
    exact h1.comp _ (fun a b hab => Fin.succ_injective _ (congrArg Subtype.val hab))
  intro hdet
  change (orientMat p).det = 0 at hdet
  have hnot : ¬ LinearIndependent ℝ (orientMat p).row := by
    rw [Matrix.linearIndependent_rows_iff_isUnit, Matrix.isUnit_iff_isUnit_det, hdet]
    exact not_isUnit_zero
  exact hnot hli

private def tetraPos : Fin 4 → Fin 3 → ℝ
  | 0 => ![0, 0, 0]
  | 1 => ![1, 0, 0]
  | 2 => ![0, 1, 0]
  | 3 => ![0, 0, 1]

private def tetraNeg : Fin 4 → Fin 3 → ℝ
  | 0 => ![0, 0, 0]
  | 1 => ![-1, 0, 0]
  | 2 => ![0, 1, 0]
  | 3 => ![0, 0, 1]

private lemma orientDet_tetraPos : orientDet tetraPos = 1 := by
  unfold orientDet orientMat
  rw [Matrix.det_fin_three]
  have h0 : Fin.succ (0 : Fin 3) = (1 : Fin 4) := by decide
  have h1 : Fin.succ (1 : Fin 3) = (2 : Fin 4) := by decide
  have h2 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := by decide
  simp [h0, h1, h2, tetraPos]

private lemma orientDet_tetraNeg : orientDet tetraNeg = -1 := by
  unfold orientDet orientMat
  rw [Matrix.det_fin_three]
  have h0 : Fin.succ (0 : Fin 3) = (1 : Fin 4) := by decide
  have h1 : Fin.succ (1 : Fin 3) = (2 : Fin 4) := by decide
  have h2 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := by decide
  simp [h0, h1, h2, tetraNeg]

private lemma affineIndependent_of_det_ne_zero {p : Fin 4 → Fin 3 → ℝ}
    (hdet : orientDet p ≠ 0) : AffineIndependent ℝ p := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ p (0 : Fin 4)]
  have hli : LinearIndependent ℝ (orientMat p).row := by
    rw [Matrix.linearIndependent_rows_iff_isUnit, Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr hdet
  let e : {x : Fin 4 // x ≠ 0} ≃ Fin 3 :=
    { toFun := fun x => x.1.pred x.2
      invFun := fun i => ⟨i.succ, Fin.succ_ne_zero i⟩
      left_inv := fun ⟨x, hx⟩ => Subtype.ext (Fin.succ_pred x hx)
      right_inv := fun i => Fin.pred_succ i }
  have hcomp : (fun j : {x : Fin 4 // x ≠ 0} => p j.1 -ᵥ p 0) =
      (orientMat p).row ∘ e := by
    ext ⟨x, hx⟩ j
    change p x j - p 0 j = p (x.pred hx).succ j - p 0 j
    rw [Fin.succ_pred]
  rw [hcomp]
  exact hli.comp e e.injective

end OMA.P_mo_469838

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_469838.main) := by
  intro hconn
  have hpos_mem : OMA.P_mo_469838.tetraPos ∈ OMA.S_mo_469838.tetrahedronRealizations :=
    OMA.P_mo_469838.affineIndependent_of_det_ne_zero (by rw [OMA.P_mo_469838.orientDet_tetraPos]; norm_num)
  have hneg_mem : OMA.P_mo_469838.tetraNeg ∈ OMA.S_mo_469838.tetrahedronRealizations :=
    OMA.P_mo_469838.affineIndependent_of_det_ne_zero (by rw [OMA.P_mo_469838.orientDet_tetraNeg]; norm_num)
  have himg : IsPreconnected (OMA.P_mo_469838.orientDet '' OMA.S_mo_469838.tetrahedronRealizations) :=
    hconn.isPreconnected.image _ OMA.P_mo_469838.continuous_orientDet.continuousOn
  have hmem_neg : (-1 : ℝ) ∈ OMA.P_mo_469838.orientDet '' OMA.S_mo_469838.tetrahedronRealizations :=
    ⟨OMA.P_mo_469838.tetraNeg, hneg_mem, OMA.P_mo_469838.orientDet_tetraNeg⟩
  have hmem_pos : (1 : ℝ) ∈ OMA.P_mo_469838.orientDet '' OMA.S_mo_469838.tetrahedronRealizations :=
    ⟨OMA.P_mo_469838.tetraPos, hpos_mem, OMA.P_mo_469838.orientDet_tetraPos⟩
  have h0_mem : (0 : ℝ) ∈ OMA.P_mo_469838.orientDet '' OMA.S_mo_469838.tetrahedronRealizations :=
    himg.Icc_subset hmem_neg hmem_pos ⟨by norm_num, by norm_num⟩
  rcases h0_mem with ⟨p, hp, hdet0⟩
  exact OMA.P_mo_469838.orientDet_ne_zero hp hdet0
