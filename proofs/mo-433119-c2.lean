import OMAStatements.S_mo_433119_c2
import Mathlib

namespace W4P433119

open ArithmeticFunction

lemma val_cases {N : ℕ} (χ : DirichletCharacter ℤ N) (a : ZMod N) :
    χ a = 0 ∨ χ a = 1 ∨ χ a = -1 := by
  by_cases ha : IsUnit a
  · rcases Int.isUnit_iff.mp (ha.map χ) with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · exact Or.inl (MulChar.map_nonunit χ ha)

lemma geom_neg_one (k : ℕ) : ∑ i ∈ Finset.range k, (-1 : ℤ) ^ i = if Even k then 0 else 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases hk : Even k
    · have : ¬ Even (k + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hk
      rw [if_pos hk, if_neg this, hk.neg_one_pow]; ring
    · have : Even (k + 1) := by rw [Nat.even_add_one]; exact hk
      rw [if_neg hk, if_pos this, (Nat.not_even_iff_odd.mp hk).neg_one_pow]; ring

lemma geom_bounds (c : ℤ) (hc : c = 0 ∨ c = 1 ∨ c = -1) (k : ℕ) :
    0 ≤ ∑ i ∈ Finset.range (k + 1), c ^ i ∧ (Even k → 1 ≤ ∑ i ∈ Finset.range (k + 1), c ^ i) := by
  rcases hc with rfl | rfl | rfl
  · rw [Finset.sum_range_succ']
    simp
  · exact ⟨by simp; positivity, fun _ => by simp⟩
  · rw [geom_neg_one]
    by_cases hk : Even k
    · have : ¬ Even (k + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hk
      simp [this, hk]
    · have : Even (k + 1) := by rw [Nat.even_add_one]; exact hk
      simp [this, hk]

/-- The divisor sum `∑_{d ∣ n} χ d` as a multiplicative arithmetic function. -/
noncomputable def F {N : ℕ} (χ : DirichletCharacter ℤ N) : ArithmeticFunction ℤ :=
  ((zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) * toArithmeticFunction (fun n : ℕ => χ n)

lemma F_apply {N : ℕ} (χ : DirichletCharacter ℤ N) (n : ℕ) :
    F χ n = ∑ d ∈ n.divisors, χ d := by
  rw [F, coe_zeta_mul_apply]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [← DirichletCharacter.apply_eq_toArithmeticFunction_apply χ (Nat.ne_of_gt (Nat.pos_of_mem_divisors hd))]

lemma F_mult {N : ℕ} (χ : DirichletCharacter ℤ N) : (F χ).IsMultiplicative :=
  isMultiplicative_zeta.natCast.mul (DirichletCharacter.isMultiplicative_toArithmeticFunction χ)

lemma F_prime_pow {N : ℕ} (χ : DirichletCharacter ℤ N) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    F χ (p ^ k) = ∑ i ∈ Finset.range (k + 1), (χ p) ^ i := by
  rw [F_apply, Nat.divisors_prime_pow hp, Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

end W4P433119

theorem OMA.solution : type_of% @OMA.S_mo_433119_c2.main := by
  intro N χ n hn
  have hfac := ArithmeticFunction.IsMultiplicative.multiplicative_factorization _ (W4P433119.F_mult χ) hn.ne'
  rw [W4P433119.F_apply] at hfac
  rw [hfac]
  have hpp : ∀ p ∈ n.primeFactors, ∀ k,
      0 ≤ W4P433119.F χ (p ^ k) ∧ (Even k → 1 ≤ W4P433119.F χ (p ^ k)) := by
    intro p hp k
    rw [W4P433119.F_prime_pow χ (Nat.prime_of_mem_primeFactors hp)]
    exact W4P433119.geom_bounds _ (W4P433119.val_cases χ _) k
  refine ⟨?_, ?_⟩
  · rw [Finsupp.prod, Nat.support_factorization]
    exact Finset.prod_nonneg fun p hp => (hpp p hp _).1
  · rintro ⟨r, rfl⟩
    rw [Finsupp.prod, Nat.support_factorization]
    refine Finset.prod_induction _ (fun x : ℤ => 1 ≤ x)
      (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl fun p hp => ?_
    refine (hpp p hp _).2 ?_
    have hr : r ≠ 0 := by rintro rfl; simp at hn
    rw [Nat.factorization_mul hr hr, Finsupp.add_apply]
    exact ⟨_, rfl⟩
