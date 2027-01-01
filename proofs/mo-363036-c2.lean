import OMAStatements.S_mo_363036_c2
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open OMA.S_mo_363036_c2

theorem OMA.solution : type_of% @OMA.S_mo_363036_c2.main := by
  rintro X d F mix nn sep nets ⟨x, smallest⟩ convex brouwer
  refine ⟨x, (sep x (F x) ?_).symm⟩
  apply le_antisymm _ (nn _ _)
  apply le_of_not_gt
  intro hx
  let r := d x (F x) / 2
  have hr : 0 < r := half_pos hx
  obtain ⟨n, v, cover⟩ := nets r hr
  obtain ⟨w, hw⟩ := brouwer n v r hr cover
  let z := mix n v w
  let a := fun i => max (r - d (v i) (F z)) 0
  change ∀ i, w i = a i / (∑ j, a j) at hw
  have apos (i) : 0 ≤ a i := le_max_right _ _
  obtain ⟨j, hj⟩ := cover (F z)
  have tot : 0 < ∑ i, a i := by
    apply Finset.sum_pos' (fun i _ => apos i)
    exact ⟨j, Finset.mem_univ _, (sub_pos.mpr hj).trans_le (le_max_left _ _)⟩
  have wp (i) : 0 ≤ w i := by
    rw [hw]
    exact div_nonneg (apos i) tot.le
  have ws : (∑ i, w i) = 1 := by
    simp_rw [hw]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, mul_inv_cancel₀ tot.ne']
  have close (i) : w i * d (v i) (F z) ≤ w i * r := by
    by_cases hi : d (v i) (F z) ≤ r
    · exact mul_le_mul_of_nonneg_left hi (wp i)
    · have ha : a i = 0 := max_eq_right (sub_nonpos.mpr (le_of_not_ge hi))
      rw [hw, ha, zero_div, zero_mul, zero_mul]
  have bound : d x (F x) ≤ r := calc
    _ ≤ d z (F z) := smallest z
    _ ≤ ∑ i, w i * d (v i) (F z) := convex n v w wp ws _
    _ ≤ ∑ i, w i * r := Finset.sum_le_sum (fun i _ => close i)
    _ = r := by rw [← Finset.sum_mul, ws, one_mul]
  exact bound.not_gt (half_lt_self hx)
