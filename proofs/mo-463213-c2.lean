import OMAStatements.S_mo_463213_c2
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

theorem OMA.solution : type_of% @OMA.S_mo_463213_c2.main := by
  intro T r d S _ emb k
  have point (t : ℤ) (ht : t ∈ T) : 2^(r t+d t) ≤ Fintype.card (S t) := by
    obtain ⟨f⟩ := emb t ht
    simpa using Fintype.card_le_of_injective f f.injective
  have exp (n : ℕ) : n+1 ≤ 2^n := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => rw [pow_succ]; omega
  have tangent (n : ℕ) : 2^k * (n+1) ≤ 2^n + 2^k*k := by
    by_cases h : n < k
    · exact (Nat.mul_le_mul_left (2^k) h).trans (Nat.le_add_left _ _)
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
    rw [pow_add, show k+a+1 = (a+1)+k by omega, mul_add]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (exp a)) _
  have total := Finset.sum_le_sum (s := T) (fun t ht =>
    (tangent (r t+d t)).trans (Nat.add_le_add_right (point t ht) (2^k*k)))
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul, Nat.cast_id, mul_left_comm T.card (2^k) k] at total
  refine ⟨total, ?_⟩
  intro bound
  have hpos : 0 < (2:ℕ)^k := Nat.pow_pos (by decide)
  constructor
  · have h := total.trans (Nat.add_le_add_right bound _)
    rw [mul_comm T.card (2^k), ← mul_add] at h
    have := Nat.le_of_mul_le_mul_left h hpos
    omega
  · intro j
    let U := T.filter (fun t => k+j ≤ r t)
    have tail : U.card * 2^(k+j) ≤ ∑ t ∈ T, Fintype.card (S t) := by
      calc
        _ = ∑ _t ∈ U, 2^(k+j) := by simp
        _ ≤ ∑ t ∈ U, Fintype.card (S t) := by
          apply Finset.sum_le_sum
          intro t ht
          obtain ⟨hT,hj⟩ := Finset.mem_filter.mp ht
          exact (Nat.pow_le_pow_right (by decide : 0 < 2)
            (show k+j ≤ r t+d t by omega)).trans (point t hT)
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => Nat.zero_le _)
    have h := tail.trans bound
    rw [pow_add, mul_comm (2^k), ← mul_assoc] at h
    exact Nat.le_of_mul_le_mul_right h hpos
