import OMAStatements.S_mo_193710
import Mathlib

namespace OMA.P193710

open OMA.S_mo_193710

theorem perS (m n : ℕ) (lower upper : Fin n → Fin (m + 1))
    (hlu : ∀ i, lower i ≤ upper i) (s : Finset (Fin n)) :
    fullRookCount (m := m) s (fun i r => (lower i).val ≤ r.val ∧ r.val < (upper i).val) =
      ∑ t ∈ (Finset.univ : Finset s).powerset, (-1 : ℤ) ^ t.card *
          fullRookCount (m := m) s fun i r =>
            r.val < (if i ∈ t then lower i else upper i).val := by
  classical
  unfold fullRookCount
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  set A : s → ℤ := fun i => if (r i).val < (upper i).val then 1 else 0 with hA
  set B : s → ℤ := fun i => if (r i).val < (lower i).val then 1 else 0 with hB
  have h1 : (if ∀ i : s, (lower i).val ≤ (r i).val ∧ (r i).val < (upper i).val then (1 : ℤ)
      else 0) = ∏ i, (-B i + A i) := by
    have : ∀ i : s, -B i + A i =
        if (lower i).val ≤ (r i).val ∧ (r i).val < (upper i).val then (1 : ℤ) else 0 := by
      intro i
      have := hlu i
      rw [Fin.le_def] at this
      simp only [hA, hB]
      split_ifs <;> omega
    rw [Finset.prod_congr rfl (fun i _ => this i), Fintype.prod_boole]
  refine Eq.trans (b := ∏ i, (-B i + A i)) (by convert h1) ?_
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [Finset.prod_neg, mul_assoc]
  congr 1
  have h2 : (if ∀ i : s, (r i).val < (if i ∈ t then lower i else upper i).val then (1 : ℤ)
      else 0) = ∏ i, t.piecewise B A i := by
    rw [← Fintype.prod_boole]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    by_cases hi : i ∈ t
    · simp [hi, hB, Finset.piecewise]
    · simp [hi, hA, Finset.piecewise]
  rw [Finset.prod_piecewise, Finset.univ_inter] at h2
  convert h2.symm

end OMA.P193710

theorem OMA.solution : type_of% @OMA.S_mo_193710.main := by
  intro m n k lower upper hlu
  exact Finset.sum_congr rfl (fun s _ => OMA.P193710.perS m n lower upper hlu s)

