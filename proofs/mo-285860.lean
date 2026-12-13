import OMAStatements.S_mo_285860
import Mathlib

namespace W21mo285860

open OMA.S_mo_285860

variable {n : ℕ} {k : Type} [Field k]

lemma gl_eq : glSplitCasimir n k = swapOp2 n k := by
  funext T p
  simp [glSplitCasimir, tensorAct, matUnit, swapOp2, ite_and, Finset.sum_ite_eq,
    Finset.sum_ite_eq']

lemma sl_eq : slSplitCasimir n k = op2Sub (swapOp2 n k) (op2Smul ((n : k)⁻¹) (idOp2 n k)) := by
  simp only [slSplitCasimir, gl_eq]

lemma yangR_eq (u : k) : yangR n k u = op2Add (idOp2 n k) (op2Smul u⁻¹ (swapOp2 n k)) := by
  funext T p
  simp only [yangR, sl_eq, op2Add, op2Sub, op2Smul, idOp2]
  ring

lemma yangRPoly_eq (u : k) : yangRPoly n k u = op2Add (op2Smul u (idOp2 n k)) (swapOp2 n k) := by
  funext T p
  simp only [yangRPoly, sl_eq, op2Add, op2Sub, op2Smul, idOp2]
  ring

lemma diag_apply (X : Mat n k) (T : Fin n × Fin n → k) (p : Fin n × Fin n) :
    diagAct X T p = (∑ a, X p.1 a * T (a, p.2)) + ∑ b, X p.2 b * T (p.1, b) := by
  simp [diagAct, op2Add, tensorAct, matId, Finset.sum_ite_eq, Finset.sum_ite_eq']

end W21mo285860

open OMA.S_mo_285860 W21mo285860 in
theorem OMA.solution : type_of% @OMA.S_mo_285860.main := by
  refine ⟨fun n k _ => ?_, fun k _ h2 => ?_⟩
  · refine ⟨gl_eq, sl_eq, ?_, ?_, ?_, fun u => ⟨yangR_eq u, yangRPoly_eq u⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro hn i j
      simp [slQuadCasimir, matMul, matUnit, matId, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']
      split_ifs with hij
      · field_simp
      · simp
    · intro X T p
      simp only [op2Comm, sl_eq, op2Sub, op2Smul, swapOp2, idOp2, diag_apply]
      simp only [mul_sub, Finset.sum_sub_distrib, mul_left_comm _ ((n:k)⁻¹), ← Finset.mul_sum]
      ring
    · intro u X T p
      simp only [op2Comm, yangR_eq, op2Add, op2Smul, swapOp2, idOp2, diag_apply]
      simp only [mul_add, Finset.sum_add_distrib, mul_left_comm _ u⁻¹, ← Finset.mul_sum]
      ring
    · intro u v T p
      simp only [yangRPoly_eq, embed12, embed13, embed23, op2Add, op2Smul, idOp2, swapOp2]
      ring
    · intro u v hu hv huv T p
      simp only [yangR_eq, embed12, embed13, embed23, op2Add, op2Smul, idOp2, swapOp2]
      have huv' : u - v ≠ 0 := sub_ne_zero.2 huv
      field_simp
      ring
    · intro u T p
      simp only [yangR_eq, op2Add, op2Smul, idOp2, swapOp2, inv_neg, Prod.mk.eta]
      ring
    · intro T p
      simp only [op3Comm, op3Add, sl_eq, embed12, embed13, embed23, op2Sub, op2Smul, idOp2,
        swapOp2]
      constructor <;> ring
    · intro u v hu hv huv T p
      simp only [op3Comm, classicalR, sl_eq, embed12, embed13, embed23, op2Sub, op2Smul, idOp2,
        swapOp2]
      have huv' : u - v ≠ 0 := sub_ne_zero.2 huv
      field_simp
      ring
  · refine ⟨?_, ?_⟩
    · funext T p
      obtain ⟨i, j⟩ := p
      fin_cases i <;> fin_cases j <;>
        simp [sl2ChevalleySplitCasimir, sl_eq, op2Add, op2Sub, op2Smul, idOp2, swapOp2, tensorAct,
          sl2E, sl2F, sl2H, matUnit, Fin.sum_univ_two] <;> field_simp <;> ring
    · intro i j
      fin_cases i <;> fin_cases j <;>
        simp [sl2ChevalleyQuadCasimir, matMul, sl2E, sl2F, sl2H, matUnit, matId,
          Fin.sum_univ_two] <;> field_simp <;> ring
