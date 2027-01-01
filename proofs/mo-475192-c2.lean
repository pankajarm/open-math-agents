import OMAStatements.S_mo_475192_c2
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.RowCol
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open OMA.S_mo_475192_c2 Matrix MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_475192_c2.main := by
  classical
  intro K _ _ n B hB
  constructor
  · rintro ⟨m,P,hm,hp,weight⟩ x hx
    by_contra hn
    obtain ⟨i,hxi⟩ := Function.ne_iff.mp hn
    change x i ≠ 0 at hxi
    let v : Fin n → K := Pi.single i (x i)⁻¹
    let g : Mat n K := 1 + replicateCol Unit x * replicateRow Unit v
    have hd : g.det = 2 := by
      unfold g
      rw [det_one_add_replicateCol_mul_replicateRow]
      simp [v,hxi,one_add_one_eq_two]
    have hg : B * g = B := by
      unfold g
      rw [Matrix.mul_add,Matrix.mul_one,← Matrix.mul_assoc, ← replicateCol_mulVec,hx]
      simp
    have ht := congrArg Matrix.transpose hg
    rw [transpose_mul,hB] at ht
    have e := weight B g 1 hB (by rw [hd]; norm_num) one_ne_zero
    rw [ht,hg,one_smul,hd,one_pow,mul_one] at e
    have ep : ((2 : K)^2)^m = 1 := mul_right_cancel₀ hp (e.symm.trans (one_mul _).symm)
    have epnat : ((2:ℕ)^2)^m = 1 := by exact_mod_cast ep
    exact (ne_of_gt (one_lt_pow₀ (show 1 < (2:ℕ)^2 by decide) hm.ne')) epnat
  · intro hr
    let M : Mat n (MvPolynomial (Fin n × Fin n) K) := Matrix.of fun i j => X (i,j)
    have test (A : Mat n K) : value M.det A = A.det := by
      unfold value
      rw [AlgHom.map_det]
      congr 1
      ext i j
      simp [M]
    refine ⟨1,M.det,by decide,?_,?_⟩
    · rw [test]
      intro hd
      obtain ⟨v,hv,h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
      exact hv (hr _ h)
    · intro D g c _ _ _
      rw [test,test,det_smul,Fintype.card_fin,det_mul,det_mul,det_transpose]
      ring
