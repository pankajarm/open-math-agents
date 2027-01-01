import OMAStatements.S_mo_179583_c2
import Mathlib.Tactic.Ring
open Matrix OMA.S_mo_179583_c2

private lemma forward {n : ℕ} (A B : Mat n) (z : ℂ) :
    det (1 - z • shift A B) = det (1 - z^2 • (B * A)) := by
  have idB : (1 : Mat n).fromBlocks (0 : Mat n) (0 : Mat n) (1 : Mat n) = 1 :=
    fromBlocks_one
  rw [shift, ← idB, sub_eq_add_neg, fromBlocks_smul, fromBlocks_neg, fromBlocks_add]
  simp only [smul_zero, neg_zero, add_zero, zero_add, det_fromBlocks_one₁₁, neg_mul_neg,
    smul_mul_assoc, mul_smul_comm, smul_smul, sq]

theorem OMA.solution : type_of% @OMA.S_mo_179583_c2.main := by
  intro ι _ n A B t hA hB
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  let P := shift (A i) (B i)
  have hu : Pᴴ * P = 1 := by
    simp [P, shift, fromBlocks_conjTranspose, fromBlocks_multiply, hA, hB, fromBlocks_one]
  have fac : (1 - t i)^2 • 1 + t i • lap (A i) (B i) =
      (1 - t i • Pᴴ) * (1 - t i • P) := by
    change (1 - t i)^2 • 1 + t i • ((1 - P)ᴴ * (1 - P)) = _
    simp only [conjTranspose_sub, conjTranspose_one, sub_mul, mul_sub, one_mul, mul_one,
      smul_mul_assoc, mul_smul_comm, hu]
    ext a b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [fac, det_mul, mul_comm, forward]
  have adj : Pᴴ = shift (B i)ᴴ (A i)ᴴ := by simp [P,shift,fromBlocks_conjTranspose]
  rw [adj, forward, conjTranspose_mul]
