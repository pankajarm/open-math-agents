import OMAStatements.S_mo_215586_c2
import Mathlib

namespace MO215586

open Matrix OMA.S_mo_215586_c2
open scoped ComplexOrder

lemma mono_asc {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) :
    Monotone (ascEigenvalues hA) := by
  intro i j hij
  exact hA.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hij)

lemma det_eq_prod_asc {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) :
    A.det = ∏ j, ((ascEigenvalues hA j : ℝ) : ℂ) := by
  rw [hA.det_eq_prod_eigenvalues]
  unfold IsHermitian.eigenvalues ascEigenvalues
  set f : Fin (Fintype.card (Fin n)) → ℂ := fun i => ((hA.eigenvalues₀ i : ℝ) : ℂ)
  calc ∏ i, f ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm i) = ∏ i, f i :=
        Equiv.prod_comp _ f
    _ = ∏ j, f (Fin.revPerm j) := (Equiv.prod_comp _ f).symm
    _ = _ := by simp [f]

end MO215586

open MO215586 Matrix in
open scoped ComplexOrder in
theorem OMA.solution : type_of% @OMA.S_mo_215586_c2.main := by
  intro n A B hA hB
  refine ⟨mono_asc _, mono_asc _, ?_⟩
  have hdetA : A.det ≠ 0 := hA.det_pos.ne'
  rw [det_mul, det_nonsing_inv, Ring.inverse_eq_inv', det_eq_prod_asc hA.isHermitian,
    det_eq_prod_asc hB.isHermitian]
  push_cast
  rw [Finset.prod_div_distrib, div_eq_inv_mul]
