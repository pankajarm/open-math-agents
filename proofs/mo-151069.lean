import OMAStatements.S_mo_151069
import Mathlib
-- Credit: @pankajarm

namespace OMA.X217w1_151069

theorem diagSq (m : ℕ) (hm : 0 < m) :
    Matrix.diagonal (fun i : Fin m => if i = ⟨0, hm⟩ then (-1 : ℝ) else 1) *
      Matrix.diagonal (fun i : Fin m => if i = ⟨0, hm⟩ then (-1 : ℝ) else 1) = 1 := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  split_ifs <;> norm_num

theorem diagDet (m : ℕ) (hm : 0 < m) :
    Matrix.det (Matrix.diagonal (fun i : Fin m => if i = ⟨0, hm⟩ then (-1 : ℝ) else 1)) = -1 := by
  rw [Matrix.det_diagonal, Finset.prod_ite_eq']
  simp

end OMA.X217w1_151069

theorem OMA.solution : type_of% @OMA.S_mo_151069.main := by
  intro G _ _ _ m hm s _ _ hs h1
  have hc : ∀ g : G, s g = 1 := fun g => by
    rw [← h1]
    exact PreconnectedSpace.constant inferInstance hs
  let A : Matrix.GeneralLinearGroup (Fin m) ℝ :=
    ⟨_, _, OMA.X217w1_151069.diagSq m hm, OMA.X217w1_151069.diagSq m hm⟩
  have hA : Matrix.det (A : Matrix (Fin m) (Fin m) ℝ) = -1 := OMA.X217w1_151069.diagDet m hm
  refine ⟨hc, ⟨A, hA⟩, ?_⟩
  rintro ⟨ι, hι⟩
  have := hι A (by rw [hA]; norm_num)
  rw [hc] at this
  exact absurd this (by decide)
