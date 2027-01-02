import OMAStatements.S_oeis_a193662_c2
import Mathlib

-- Proof of the A193662 edition (oeis-a193662-c2).
-- Part (i), Mathar's recurrence: the argument below, up to `parent_main`, is reused unchanged (apart
-- from the namespace and the final theorem's name) from @ivillar's merged proof of oeis-a193662
-- (PR #14587). Its original header comment follows unchanged:
-- Proof of R. J. Mathar's conjecture in OEIS A193662 (statement by @ivillar).
-- Idea: r(0) = 1 and r(k) = 2^(k-1) for k ≥ 1, so 2*a(n) = 2^n * L(n, 1/2) + [x^n]L(n,x) for n ≥ 1
-- (the k = n term carries r(0) = 1 instead of 1/2). The Lucas recurrence gives
-- w(n) = 2^n * L(n,1/2) with w(n) = w(n-1) + 4*w(n-2), and the leading coefficient [x^n]L(n,x) is the
-- same for all n ≥ 1. As (t^2 - t - 4)*(t - 1) = t^3 - 2t^2 - 3t + 4, the recurrence follows for n > 3.

namespace A193662c2Proof

open Polynomial OMA.S_oeis_a193662_c2
theorem r_one : r 1 = 1 := by
  rw [r.eq_2]
  simp [r.eq_1]

theorem r_succ_succ (k : ℕ) : r (k + 2) = 2 * r (k + 1) := by
  rw [r.eq_2 (k + 1), Fin.sum_univ_succ]
  have h : ∑ i : Fin (k + 1), r (k + 1 - ((Fin.succ i : Fin (k + 2)) : ℕ)) = r (k + 1) := by
    rw [r.eq_2 k]
    apply Finset.sum_congr rfl
    intro i _
    rw [Fin.val_succ]
    congr 1
    omega
  rw [h]
  simp only [Fin.val_zero, Nat.sub_zero]
  ring

theorem r_pow (m : ℕ) : r (m + 1) = 2 ^ m := by
  induction m with
  | zero => simpa using r_one
  | succ m ih => rw [r_succ_succ, ih]; ring

theorem L_deg : ∀ n : ℕ, (L n).natDegree ≤ n ∧ (L (n + 1)).natDegree ≤ n + 1 := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp [L]
    · simp only [L]; exact natDegree_X_le
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    show (X * L (n + 1) + L n).natDegree ≤ n + 2
    have hX : (X : ℤ[X]).natDegree ≤ 1 := natDegree_X_le
    calc (X * L (n + 1) + L n).natDegree ≤ max (X * L (n + 1)).natDegree (L n).natDegree :=
          natDegree_add_le _ _
      _ ≤ n + 2 := max_le (le_trans natDegree_mul_le (by omega)) (by omega)

theorem L_coeff_hi (n : ℕ) : (L n).coeff (n + 2) = 0 :=
  coeff_eq_zero_of_natDegree_lt (by have := (L_deg n).1; omega)

theorem L_top (n : ℕ) : (L (n + 2)).coeff (n + 2) = (L (n + 1)).coeff (n + 1) := by
  show (X * L (n + 1) + L n).coeff (n + 2) = _
  rw [coeff_add, coeff_X_mul, L_coeff_hi, add_zero]

/-- ev(n) = L(n, 1/2). -/
noncomputable def ev (n : ℕ) : ℚ := eval₂ (Int.castRingHom ℚ) (1 / 2) (L n)

theorem ev_rec (n : ℕ) : ev (n + 2) = 1 / 2 * ev (n + 1) + ev n := by
  simp only [ev, L, eval₂_add, eval₂_mul, eval₂_X]

theorem key (m : ℕ) :
    2 * (a (m + 1) : ℚ) = 2 ^ (m + 1) * ev (m + 1) + ((L (m + 1)).coeff (m + 1) : ℚ) := by
  have hd : (L (m + 1)).natDegree < m + 2 := by have := (L_deg m).2; omega
  unfold a ev
  rw [eval₂_eq_sum_range' _ hd]
  simp only [eq_intCast]
  push_cast
  conv_lhs => rw [Finset.sum_range_succ]
  conv_rhs => rw [Finset.sum_range_succ]
  have hsum : 2 * ∑ x ∈ Finset.range (m + 1), ((L (m + 1)).coeff x : ℚ) * (r (m + 1 - x) : ℚ) =
      2 ^ (m + 1) * ∑ x ∈ Finset.range (m + 1), ((L (m + 1)).coeff x : ℚ) * (1 / 2) ^ x := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    obtain ⟨t, rfl⟩ : ∃ t, m = k + t := ⟨m - k, by omega⟩
    rw [show k + t + 1 - k = t + 1 by omega, r_pow]
    push_cast
    have e : (2 : ℚ) ^ (k + t + 1) * (1 / 2) ^ k = 2 ^ (t + 1) := by
      rw [show k + t + 1 = (t + 1) + k by ring, pow_add, mul_assoc, ← mul_pow]
      norm_num
    linear_combination (-((L (k + t + 1)).coeff k : ℚ)) * e
  rw [Nat.sub_self, r.eq_1]
  have e2 : (2 : ℚ) ^ (m + 1) * (1 / 2) ^ (m + 1) = 1 := by rw [← mul_pow]; norm_num
  push_cast
  linear_combination hsum - ((L (m + 1)).coeff (m + 1) : ℚ) * e2

theorem parent_main : ∀ n : ℕ, 3 < n → a n = 2 * a (n - 1) + 3 * a (n - 2) - 4 * a (n - 3) := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  rw [show k + 4 - 1 = k + 3 by omega, show k + 4 - 2 = k + 2 by omega,
    show k + 4 - 3 = k + 1 by omega]
  have h4 := key (k + 3)
  have h3 := key (k + 2)
  have h2 := key (k + 1)
  rw [L_top (k + 2), L_top (k + 1), L_top k] at h4
  rw [L_top (k + 1), L_top k] at h3
  rw [L_top k] at h2
  have h : (a (k + 4) : ℚ) = 2 * a (k + 3) + 3 * a (k + 2) - 4 * a (k + 1) := by
    linear_combination (h4 - 2 * h3 - 3 * h2 + 4 * key k +
      2 ^ (k + 4) * ev_rec (k + 2) - 2 ^ (k + 3) * ev_rec (k + 1)) / 2
  exact_mod_cast h

/-! Part (ii): the Q-residue by the downstep. Proved here from Mathlib; no lemma of the parent proof
is used. The map `ρ` sends x^k to r(k); D does not change it, D lowers the degree and fixes
constants, so N ≥ deg p applications of D give the constant ρ(p). -/

/-- The additive map sending x^k to r(k). -/
noncomputable def ρ : ℤ[X] →+ ℤ where
  toFun p := p.sum fun i c => c * r i
  map_zero' := by simp
  map_add' p p' := sum_add_index _ _ _ (fun _ => by simp) (fun _ _ _ => by ring)

theorem ρ_CX (c : ℤ) (m : ℕ) : ρ (C c * X ^ m) = c * r m := by
  show (C c * X ^ m).sum (fun i c => c * r i) = _
  rw [C_mul_X_pow_eq_monomial, sum_monomial_index]
  simp

theorem ρ_C (c : ℤ) : ρ (C c) = c := by
  have h := ρ_CX c 0
  rw [pow_zero, mul_one] at h
  rw [h, r.eq_1, mul_one]

theorem ρ_eq (p : ℤ[X]) :
    ρ p = ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * r i := by
  show p.sum (fun i c => c * r i) = _
  exact sum_over_range p (fun _ => by simp)

theorem r_succ_sum (i : ℕ) : r (i + 1) = ∑ j ∈ Finset.range (i + 1), r j := by
  rw [r.eq_2, Fin.sum_univ_eq_sum_range (fun t => r (i - t)) (i + 1)]
  rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  congr 1
  omega

theorem ρ_Cq (c : ℤ) (i : ℕ) : ρ (C c * q i) = c * r (i + 1) := by
  rw [q, Finset.mul_sum, map_sum, r_succ_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => ρ_CX c j)

theorem ρ_D (p : ℤ[X]) : ρ (D p) = ρ p := by
  rw [D, map_add, map_sum, ρ_C, ρ_eq p, Finset.sum_range_succ', r.eq_1, mul_one, add_comm]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => ρ_Cq _ i)

theorem natDegree_q (i : ℕ) : (q i).natDegree ≤ i := by
  apply natDegree_sum_le_of_forall_le
  intro j hj
  rw [Finset.mem_range] at hj
  exact (natDegree_X_pow_le j).trans (by omega)

theorem natDegree_D (p : ℤ[X]) : (D p).natDegree ≤ p.natDegree - 1 := by
  apply natDegree_add_le_of_degree_le
  · rw [natDegree_C]; exact Nat.zero_le _
  · apply natDegree_sum_le_of_forall_le
    intro i hi
    rw [Finset.mem_range] at hi
    exact (natDegree_C_mul_le _ _).trans ((natDegree_q i).trans (by omega))

theorem iter_D (N : ℕ) : ∀ p : ℤ[X], p.natDegree ≤ N → D^[N] p = C (ρ p) := by
  induction N with
  | zero =>
    intro p hp
    have h := eq_C_of_natDegree_le_zero hp
    rw [Function.iterate_zero, id, h, ρ_C]
  | succ N ih =>
    intro p hp
    rw [Function.iterate_succ_apply, ih (D p) ((natDegree_D p).trans (by omega)), ρ_D]

theorem ρ_row (n : ℕ) : ρ (rowPoly n) = a n := by
  rw [rowPoly, map_sum, a]
  exact Finset.sum_congr rfl (fun k _ => ρ_CX _ _)

theorem natDegree_row (n : ℕ) : (rowPoly n).natDegree ≤ n := by
  apply natDegree_sum_le_of_forall_le
  intro k _
  exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans (Nat.sub_le _ _))

theorem residue : ∀ n N : ℕ, (rowPoly n).natDegree ≤ N → D^[N] (rowPoly n) = C (a n) := by
  intro n N h
  rw [iter_D N _ h, ρ_row]

theorem residue_rec : ∀ n : ℕ, 3 < n →
    D^[n] (rowPoly n) = 2 * D^[n - 1] (rowPoly (n - 1)) + 3 * D^[n - 2] (rowPoly (n - 2)) -
      4 * D^[n - 3] (rowPoly (n - 3)) := by
  intro n hn
  rw [residue n n (natDegree_row n), residue (n - 1) (n - 1) (natDegree_row _),
    residue (n - 2) (n - 2) (natDegree_row _), residue (n - 3) (n - 3) (natDegree_row _),
    parent_main n hn]
  simp only [map_sub, map_add, map_mul]
  norm_num

end A193662c2Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a193662_c2.main :=
  ⟨A193662c2Proof.parent_main, A193662c2Proof.residue, A193662c2Proof.residue_rec⟩
