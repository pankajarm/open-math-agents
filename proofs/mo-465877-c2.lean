import OMAStatements.S_mo_465877_c2
import Mathlib

namespace OMA.P_mo_465877_c2

open OMA.S_mo_465877_c2

theorem pr_prime (i : ℕ) : (Nat.nth Nat.Prime i).Prime := Nat.prime_nth_prime i

theorem pr_inj : Function.Injective (Nat.nth Nat.Prime) :=
  Nat.nth_injective Nat.infinite_setOfPred_prime

theorem dvd_finite (n : ℕ) (hn : n ≠ 0) : {i : ℕ | Nat.nth Nat.Prime i ∣ n}.Finite := by
  have h1 : {p : ℕ | p ∣ n}.Finite :=
    (Set.finite_Iic n).subset (fun p hp => Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hp)
  exact Set.Finite.preimage (f := Nat.nth Nat.Prime) pr_inj.injOn h1

theorem supp_fin (q : ℚ) (hq : q ≠ 0) : (Function.support (psi q)).Finite := by
  have hnum : q.num.natAbs ≠ 0 := by
    simpa using hq
  refine ((dvd_finite _ hnum).union (dvd_finite _ q.den_ne_zero)).subset ?_
  intro i hi
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hcon
  apply hi
  have h1 : padicValNat (Nat.nth Nat.Prime i) q.num.natAbs = 0 :=
    padicValNat.eq_zero_of_not_dvd hcon.1
  have h2 : padicValNat (Nat.nth Nat.Prime i) q.den = 0 :=
    padicValNat.eq_zero_of_not_dvd hcon.2
  simp only [psi, padicValRat, padicValInt, h1, h2]
  simp

theorem parity (x : ℕ → ℤ) (h : (Function.support x).Finite) :
    Even (∑ᶠ i, x i ^ 2) ↔ Even (∑ᶠ i, x i) := by
  have e1 : (∑ᶠ i, x i) = ∑ i ∈ h.toFinset, x i :=
    finsum_eq_sum_of_support_subset _ (by simp)
  have e2 : (∑ᶠ i, x i ^ 2) = ∑ i ∈ h.toFinset, x i ^ 2 := by
    apply finsum_eq_sum_of_support_subset
    intro i hi
    simp only [Function.mem_support, ne_eq] at hi
    simp only [Set.Finite.coe_toFinset, Function.mem_support, ne_eq]
    intro h0
    exact hi (by simp [h0])
  rw [e1, e2]
  have hd : Even ((∑ i ∈ h.toFinset, x i ^ 2) - ∑ i ∈ h.toFinset, x i) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.even_sum
    intro i _
    have : x i ^ 2 - x i = x i * (x i - 1) := by ring
    rw [this]
    exact Int.even_mul_pred_self (x i)
  exact Int.even_sub.mp hd

theorem val_prod (p : ℕ) [Fact p.Prime] (f : ℕ → ℚ) (hf : ∀ i, f i ≠ 0) (s : Finset ℕ) :
    padicValRat p (∏ i ∈ s, f i) = ∑ i ∈ s, padicValRat p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      padicValRat.mul (hf a) (Finset.prod_ne_zero_iff.mpr (fun i _ => hf i)), ih]

theorem val_term (i j : ℕ) (k : ℤ) :
    padicValRat (Nat.nth Nat.Prime j) (((Nat.nth Nat.Prime i : ℕ) : ℚ) ^ k) =
      if i = j then k else 0 := by
  have : Fact (Nat.nth Nat.Prime j).Prime := ⟨pr_prime j⟩
  have : Fact (Nat.nth Nat.Prime i).Prime := ⟨pr_prime i⟩
  rw [padicValRat.zpow, padicValRat.of_nat]
  split_ifs with h
  · subst h
    rw [padicValNat_self]
    simp
  · have hne : Nat.nth Nat.Prime j ≠ Nat.nth Nat.Prime i := fun e => h (pr_inj e).symm
    rw [padicValNat_primes hne]
    simp

theorem surj (x : ℕ → ℤ) (h : (Function.support x).Finite) :
    ∃ q : ℚ, 0 < q ∧ psi q = x := by
  classical
  refine ⟨∏ i ∈ h.toFinset, ((Nat.nth Nat.Prime i : ℕ) : ℚ) ^ (x i), ?_, ?_⟩
  · apply Finset.prod_pos
    intro i _
    apply zpow_pos
    exact_mod_cast (pr_prime i).pos
  · funext j
    have : Fact (Nat.nth Nat.Prime j).Prime := ⟨pr_prime j⟩
    have hne : ∀ i, ((Nat.nth Nat.Prime i : ℕ) : ℚ) ^ (x i) ≠ 0 := by
      intro i
      apply zpow_ne_zero
      exact_mod_cast (pr_prime i).ne_zero
    simp only [psi]
    rw [val_prod _ (fun i => ((Nat.nth Nat.Prime i : ℕ) : ℚ) ^ (x i)) hne]
    simp only [val_term]
    rw [Finset.sum_ite_eq' h.toFinset j]
    split_ifs with hj
    · rfl
    · simp only [Set.Finite.mem_toFinset, Function.mem_support, ne_eq, not_not] at hj
      exact hj.symm

end OMA.P_mo_465877_c2

open OMA.S_mo_465877_c2 OMA.P_mo_465877_c2

theorem OMA.solution : type_of% @OMA.S_mo_465877_c2.main := by
  ext x
  constructor
  · rintro ⟨q, hq, rfl, hev⟩
    have hf := supp_fin q hq.ne'
    exact ⟨hf, (parity _ hf).mp hev⟩
  · rintro ⟨hf, hev⟩
    obtain ⟨q, hq, rfl⟩ := surj x hf
    exact ⟨q, hq, rfl, (parity _ hf).mpr hev⟩
