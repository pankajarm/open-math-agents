import OMAStatements.S_mo_127743
import Mathlib

-- Credit: @pankajarm
theorem OMA.solution : type_of% @OMA.S_mo_127743.main := by
  intro U A B C M N
  refine ⟨?_, ?_, ?_⟩
  · intro z _ i j
    simpa using hasDerivAt_const z ((1 : OMA.S_mo_127743.Mat) i j)
  · intro hM hN z hz i j
    have hd : HasDerivAt (fun t => ∑ k, N t i k * M t k j)
        (∑ k, ((C z * N z - N z * B z) i k * M z k j +
          N z i k * (B z * M z - M z * A z) k j)) z :=
      HasDerivAt.fun_sum (fun k _ => (hN z hz i k).mul (hM z hz k j))
    have e : C z * (N z * M z) - N z * M z * A z =
        (C z * N z - N z * B z) * M z + N z * (B z * M z - M z * A z) := by noncomm_ring
    have hf : (fun t => (N t * M t) i j) = fun t => ∑ k, N t i k * M t k j := by
      funext t; simp [Matrix.mul_apply]
    rw [hf]
    convert hd using 1
    rw [e]
    simp [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib]
  · intro hM y hy z hz i
    have hd : HasDerivAt (fun t => ∑ j, M t i j * y t j)
        (∑ j, ((B z * M z - M z * A z) i j * y z j + M z i j * (A z).mulVec (y z) j)) z :=
      HasDerivAt.fun_sum (fun j _ => (hM z hz i j).mul (hy z hz j))
    have e : (B z).mulVec ((M z).mulVec (y z)) =
        ((B z * M z - M z * A z)).mulVec (y z) + (M z).mulVec ((A z).mulVec (y z)) := by
      rw [Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      abel
    have := congrFun e i
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct] at this hd ⊢
    rw [this, ← Finset.sum_add_distrib]
    exact hd
