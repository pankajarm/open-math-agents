import OMAStatements.S_mo_477949
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_477949.main := by
  intro g B p hB x w e
  unfold OMA.S_mo_477949.cost
  have hB' : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  have h1 : ∀ s : Fin g, (∑ _i : Fin B, ∑ j : Fin p,
      w j * ((∑ k : Fin B, x (e (s, k)) j) / B)) =
      ∑ k : Fin B, ∑ j : Fin p, w j * x (e (s, k)) j := by
    intro s
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_comm (s := Finset.univ (α := Fin B))]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum]
    field_simp
  simp_rw [h1]
  rw [← Fintype.sum_prod_type' (fun s k => ∑ j : Fin p, w j * x (e (s, k)) j)]
  exact Equiv.sum_comp e (fun i => ∑ j : Fin p, w j * x i j)
