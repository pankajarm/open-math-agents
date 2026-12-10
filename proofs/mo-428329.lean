import OMAStatements.S_mo_428329
import Mathlib

namespace OMA.P289

open Polynomial

noncomputable def F : ℂ[X] :=
  X ^ 10 + C 10 * X ^ 9 + C 90 * X ^ 8 + C 720 * X ^ 7 + C 5040 * X ^ 6 + C 30240 * X ^ 5 +
    C 151200 * X ^ 4 + C 604800 * X ^ 3 + C 1814400 * X ^ 2 + C 3628800 * X + C 3628800

lemma F_natDegree : F.natDegree = 10 := by
  unfold F; compute_degree!

lemma F_sub : F - derivative F = X ^ 10 := by
  unfold F
  simp only [derivative_add, derivative_X_pow, derivative_C_mul_X_pow, derivative_C,
    derivative_C_mul_X]
  norm_num

lemma F_coeff (k : ℕ) (hk : k ≤ 10) : F.coeff k ≠ 0 := by
  unfold F
  interval_cases k <;> simp [coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]

lemma F_consec (k : ℕ) (hk : k ≤ 9) (x : ℂ) (h1 : (derivative^[k] F).eval x = 0)
    (h2 : (derivative^[k + 1] F).eval x = 0) : False := by
  have hd : derivative^[k] F - derivative^[k + 1] F = derivative^[k] (X ^ 10 : ℂ[X]) := by
    rw [← F_sub, iterate_derivative_sub, Function.iterate_succ_apply]
  have he := congrArg (eval x) hd
  rw [eval_sub, h1, h2, sub_zero, iterate_derivative_X_pow_eq_smul, eval_smul, eval_pow,
    eval_X] at he
  have hx : x = 0 := by
    have hne : ((Nat.descFactorial 10 k : ℂ)) ≠ 0 := by
      exact_mod_cast (Nat.descFactorial_pos.2 (by omega)).ne'
    rw [smul_eq_mul] at he
    have := (mul_eq_zero.1 he.symm).resolve_left hne
    exact pow_eq_zero_iff (by omega) |>.1 this
  subst hx
  rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add, nsmul_eq_mul] at h1
  rcases mul_eq_zero.1 h1 with h | h
  · exact (Nat.descFactorial_pos.2 le_rfl).ne' (by exact_mod_cast h)
  · exact F_coeff k (by omega) h

lemma iter_comp (g : ℂ[X]) (a b : ℂ) (k : ℕ) :
    derivative^[k] (g.comp (C a * X + C b)) =
      C (a ^ k) * (derivative^[k] g).comp (C a * X + C b) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', derivative_mul,
      derivative_C, zero_mul, zero_add, derivative_comp]
    simp only [derivative_add, derivative_C_mul_X, derivative_C, add_zero, pow_succ, C_mul]
    ring

lemma four_le (S : Finset ℕ) (i1 i2 i3 i4 : ℕ) (h12 : i1 < i2) (h23 : i2 < i3) (h34 : i3 < i4)
    (h1 : i1 ∈ S) (h2 : i2 ∈ S) (h3 : i3 ∈ S) (h4 : i4 ∈ S) : 4 ≤ S.card := by
  have hsub : ({i1, i2, i3, i4} : Finset ℕ) ⊆ S := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have hc : ({i1, i2, i3, i4} : Finset ℕ).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_pair (by omega)]
  exact hc ▸ Finset.card_le_card hsub

end OMA.P289

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_428329.main := by
  intro H
  obtain ⟨g, y, hmon, hdeg, hcard, heq⟩ := H OMA.P289.F OMA.P289.F_natDegree
  have hint : IsIntegral ℂ[X] y := by
    refine ⟨g.map (algebraMap ℂ ℂ[X]) - Polynomial.C OMA.P289.F, ?_, ?_⟩
    · apply (hmon.map _).sub_of_left
      rw [degree_map, degree_eq_natDegree (Polynomial.Monic.ne_zero hmon), hdeg]
      exact lt_of_le_of_lt (degree_C_le) (by norm_num)
    · rw [← aeval_def, map_sub, aeval_C, aeval_map_algebraMap, heq, sub_self]
  obtain ⟨p, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (K := RatFunc ℂ)).1 hint
  rw [aeval_algebraMap_apply] at heq
  have hcomp : g.comp p = OMA.P289.F := by
    rw [comp_eq_aeval]
    exact IsFractionRing.injective ℂ[X] (RatFunc ℂ) heq
  have hpdeg : p.natDegree = 1 := by
    have := congrArg natDegree hcomp
    rw [natDegree_comp, hdeg, OMA.P289.F_natDegree] at this
    omega
  set a := p.coeff 1
  set b := p.coeff 0
  have hp : p = C a * X + C b := eq_X_add_C_of_natDegree_le_one hpdeg.le
  have ha : a ≠ 0 := by
    intro h0
    rw [hp, h0, map_zero, zero_mul, zero_add, natDegree_C] at hpdeg
    exact zero_ne_one hpdeg
  set x0 := -b / a
  have hpx : eval x0 (C a * X + C b) = 0 := by
    simp only [eval_add, eval_mul, eval_C, eval_X, x0]
    field_simp
    ring
  have key : ∀ k, g.coeff k = 0 → (derivative^[k] OMA.P289.F).eval x0 = 0 := by
    intro k hk
    rw [← hcomp, hp, OMA.P289.iter_comp, eval_mul, eval_comp, hpx, ← coeff_zero_eq_eval_zero,
      coeff_iterate_derivative, zero_add, hk, smul_zero, mul_zero]
  have pick : ∀ k, k ≤ 8 → ∃ i, k ≤ i ∧ i ≤ k + 1 ∧ g.coeff i ≠ 0 := by
    intro k hk
    by_contra hne
    push Not at hne
    exact OMA.P289.F_consec k (by omega) x0 (key k (hne k le_rfl (by omega)))
      (key (k + 1) (hne (k + 1) (by omega) le_rfl))
  obtain ⟨i1, a1, b1, c1⟩ := pick 1 (by norm_num)
  obtain ⟨i2, a2, b2, c2⟩ := pick 3 (by norm_num)
  obtain ⟨i3, a3, b3, c3⟩ := pick 5 (by norm_num)
  obtain ⟨i4, a4, b4, c4⟩ := pick 7 (by norm_num)
  have := OMA.P289.four_le ((Finset.Icc 1 9).filter (fun k => g.coeff k ≠ 0)) i1 i2 i3 i4 (by omega) (by omega) (by omega)
    (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, c1⟩)
    (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, c2⟩)
    (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, c3⟩)
    (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, c4⟩)
  omega
