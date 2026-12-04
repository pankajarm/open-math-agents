import OMAStatements.S_mo_401582
import Mathlib

namespace OMA.W258Y

theorem moments_zero (c : ℝ →₀ ℝ) (N : ℕ) (hN : c.support.card ≤ N)
    (hm : ∀ j < N, ∑ r ∈ c.support, c r * r ^ j = 0) : c = 0 := by
  classical
  by_contra hne
  obtain ⟨s, hs⟩ : c.support.Nonempty := Finsupp.support_nonempty_iff.mpr hne
  let P : Polynomial ℝ := ∏ t ∈ c.support.erase s, (Polynomial.X - Polynomial.C t)
  have hdeg : P.natDegree < N := by
    have h1 : P.natDegree ≤ ∑ t ∈ c.support.erase s, (Polynomial.X - Polynomial.C t).natDegree :=
      Polynomial.natDegree_prod_le _ _
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one] at h1
    have h2 := Finset.card_erase_of_mem hs
    have h3 : 0 < c.support.card := Finset.card_pos.mpr ⟨s, hs⟩
    omega
  have hsum : ∑ r ∈ c.support, c r * P.eval r = 0 := by
    simp_rw [Polynomial.eval_eq_sum_range' hdeg, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun i hi => ?_)
    have := hm i (Finset.mem_range.mp hi)
    calc ∑ r ∈ c.support, c r * (P.coeff i * r ^ i)
        = P.coeff i * ∑ r ∈ c.support, c r * r ^ i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun r _ => ?_); ring
      _ = 0 := by rw [this, mul_zero]
  have hsingle : ∑ r ∈ c.support, c r * P.eval r = c s * P.eval s := by
    refine Finset.sum_eq_single s (fun t ht hts => ?_) (fun h => absurd hs h)
    have : P.eval t = 0 := by
      simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hts, ht⟩) (sub_self t)
    rw [this, mul_zero]
  have hPs : P.eval s ≠ 0 := by
    simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    rw [Finset.prod_ne_zero_iff]
    intro t ht
    exact sub_ne_zero.mpr (Finset.ne_of_mem_erase ht).symm
  have hcs : c s ≠ 0 := Finsupp.mem_support_iff.mp hs
  rw [hsingle] at hsum
  exact mul_ne_zero hcs hPs hsum

theorem moment_sub (a b : ℝ →₀ ℝ) (j : ℕ) :
    OMA.S_mo_401582.moment (a - b) j =
      OMA.S_mo_401582.moment a j - OMA.S_mo_401582.moment b j := by
  unfold OMA.S_mo_401582.moment
  rw [Finsupp.sum_sub_index]
  intro r w1 w2
  ring

theorem qv_eq (a : ℝ →₀ ℝ) (h : ℝ) (k : ℕ) :
    OMA.S_mo_401582.quadraticValue a h k =
      (OMA.S_mo_401582.moment a (2 * k) - OMA.S_mo_401582.moment a (2 * k + 1)) / h := by
  unfold OMA.S_mo_401582.quadraticValue OMA.S_mo_401582.moment Finsupp.sum
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  ring

end OMA.W258Y

open OMA.W258Y in
theorem OMA.solution : type_of% @OMA.S_mo_401582.main := by
  intro h d a b hh ha hb hm
  classical
  have hzero : a - b = 0 := by
    apply moments_zero (a - b) (2 * d)
    · have h1 := Finset.card_le_card (Finsupp.support_sub (f := a) (g := b))
      have h2 := Finset.card_union_le a.support b.support
      omega
    · intro j hj
      have hmj : OMA.S_mo_401582.moment (a - b) j = 0 := by
        rw [moment_sub, sub_eq_zero]
        obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' j
        · subst hk
          exact (hm k (by omega)).1
        · subst hk
          have hq := (hm k (by omega)).2
          rw [qv_eq, qv_eq, (hm k (by omega)).1] at hq
          have := (div_left_inj' hh).mp hq
          linarith
      exact hmj
  exact sub_eq_zero.mp hzero
