import OMAStatements.S_mo_390464
import Mathlib

open ArithmeticFunction in
theorem OMA.S390.cdef (n : ℕ) : (n : ℤ) * (ArithmeticFunction.sigma 0 n : ℤ) - (ArithmeticFunction.sigma 1 n : ℤ) =
    ∑ d ∈ n.divisors, ((n : ℤ) - d) := by
  rw [sigma_zero_apply, sigma_one_apply, Finset.sum_sub_distrib]
  simp [Finset.sum_const]
  ring

open ArithmeticFunction in
theorem OMA.S390.c_prime (p : ℕ) (hp : p.Prime) :
    (p : ℤ) * (ArithmeticFunction.sigma 0 p : ℤ) - (ArithmeticFunction.sigma 1 p : ℤ) = (p : ℤ) - 1 := by
  rw [OMA.S390.cdef, hp.divisors, Finset.sum_pair (Ne.symm hp.ne_one)]
  push_cast; ring

open ArithmeticFunction in
theorem OMA.S390.sig0_prime (p : ℕ) (hp : p.Prime) : (ArithmeticFunction.sigma 0 p : ℤ) = 2 := by
  rw [sigma_zero_apply, hp.divisors, Finset.card_pair (Ne.symm hp.ne_one)]; rfl

open ArithmeticFunction in
theorem OMA.S390.c_even (k : ℕ) (hk : 2 ≤ k) :
    3 * (k : ℤ) - 1 ≤ ((2 * k : ℕ) : ℤ) * (ArithmeticFunction.sigma 0 (2 * k) : ℤ) - (ArithmeticFunction.sigma 1 (2 * k) : ℤ) := by
  rw [OMA.S390.cdef]
  have h1k : (1 : ℕ) ≠ k := by omega
  have hsub : ({1, k} : Finset ℕ) ⊆ (2 * k).divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rw [Nat.mem_divisors]
    rcases hd with rfl | rfl
    · exact ⟨one_dvd _, by omega⟩
    · exact ⟨Dvd.intro_left 2 rfl, by omega⟩
  have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun d : ℕ => (((2 * k : ℕ) : ℤ) - d)) hsub
    (by
      intro d hd _
      have := Nat.divisor_le hd
      simp only [sub_nonneg]; exact_mod_cast this)
  rw [Finset.sum_pair h1k] at this
  push_cast at this ⊢
  linarith

open ArithmeticFunction in
theorem OMA.S390.step (ε : ℕ → ℤ) (N : ℕ) :
    OMA.S_mo_390464.signedSum ε (N + 1) = OMA.S_mo_390464.signedSum ε N +
      (∑ j ∈ Finset.range N, ε (j + 1) * (ArithmeticFunction.sigma 0 (j + 1) : ℤ)) +
      ε (N + 1) * (((N + 1 : ℕ) : ℤ) * (ArithmeticFunction.sigma 0 (N + 1) : ℤ) - (ArithmeticFunction.sigma 1 (N + 1) : ℤ)) := by
  unfold OMA.S_mo_390464.signedSum
  rw [Finset.sum_range_succ, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  push_cast; ring

open ArithmeticFunction in
theorem OMA.solution : type_of% @OMA.S_mo_390464.main := by
  refine ⟨fun N => (N : ℝ) / 16 - 1, ?_, ?_, 8, ?_⟩
  · intro a b h
    have : (a : ℝ) < b := by exact_mod_cast h
    linarith
  · rw [Filter.tendsto_atTop_atTop]
    intro y
    refine ⟨⌈16 * (y + 1)⌉₊, fun a ha => ?_⟩
    have h1 : (⌈16 * (y + 1)⌉₊ : ℝ) ≤ a := by exact_mod_cast ha
    have h2 := Nat.le_ceil (16 * (y + 1))
    linarith
  · intro N hN ε hε
    obtain ⟨p, hp, hmp, hpm⟩ := Nat.exists_prime_lt_and_le_two_mul (N / 2 - 1) (by omega)
    have hp2 : p ≠ 2 := by omega
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
    -- p = 2k+1, p - 1 = 2k =: q, p + 1 = 2(k+1)
    by_contra hcon
    push Not at hcon
    set M : ℝ := (N : ℝ) / 16 - 1 with hM
    have hS : ∀ n, 1 ≤ n → n ≤ N → |(OMA.S_mo_390464.signedSum ε n : ℝ)| < M := by
      intro n h1 h2
      have := hcon n (Finset.mem_Icc.2 ⟨h1, h2⟩)
      exact_mod_cast this
    set q := 2 * k with hq
    have hA := hS q (by omega) (by omega)
    have hB := hS (q + 1) (by omega) (by omega)
    have hC := hS (q + 1 + 1) (by omega) (by omega)
    have e1 := OMA.S390.step ε q
    have e2 := OMA.S390.step ε (q + 1)
    rw [Finset.sum_range_succ] at e2
    have hpq : q + 1 = p := by omega
    rw [hpq] at e1 e2
    rw [OMA.S390.c_prime p hp] at e1
    rw [OMA.S390.sig0_prime p hp] at e2
    have hc := OMA.S390.c_even (k + 1) (by omega)
    have hpk : p + 1 = 2 * (k + 1) := by omega
    rw [hpk] at e2
    rw [← hpq] at e1 e2
    have hq2 : q + 1 + 1 = 2 * (k + 1) := by omega
    rw [hq2] at hC
    set T := ∑ j ∈ Finset.range q, ε (j + 1) * (ArithmeticFunction.sigma 0 (j + 1) : ℤ)
    set c := ((2 * (k + 1) : ℕ) : ℤ) * (ArithmeticFunction.sigma 0 (2 * (k + 1)) : ℤ) - (ArithmeticFunction.sigma 1 (2 * (k + 1)) : ℤ)
    have hNk : (N : ℝ) + 1 ≤ 4 * ((k : ℝ) + 1) := by
      have : N / 2 - 1 < 2 * k + 1 := by omega
      have : N ≤ 4 * k + 3 := by omega
      have : (N : ℝ) ≤ 4 * k + 3 := by exact_mod_cast this
      linarith
    have ep : ε (q + 1) = 1 ∨ ε (q + 1) = -1 := hε _ (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    have ep2 : ε (2 * (k + 1)) = 1 ∨ ε (2 * (k + 1)) = -1 :=
      hε _ (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    have e1r : (OMA.S_mo_390464.signedSum ε (q + 1) : ℝ) =
        OMA.S_mo_390464.signedSum ε q + T + ε (q + 1) * (q : ℝ) := by
      rw [e1]; push_cast; ring
    have e2r : (OMA.S_mo_390464.signedSum ε (2 * (k + 1)) : ℝ) =
        OMA.S_mo_390464.signedSum ε (q + 1) + (T + ε (q + 1) * 2) + ε (2 * (k + 1)) * c := by
      rw [e2]; push_cast; ring
    have hcr : 3 * ((k : ℝ) + 1) - 1 ≤ c := by
      have : 3 * (((k + 1 : ℕ) : ℤ)) - 1 ≤ c := hc
      have : ((3 * (((k + 1 : ℕ) : ℤ)) - 1 : ℤ) : ℝ) ≤ (c : ℝ) := by exact_mod_cast this
      push_cast at this; linarith
    have hpr : (q : ℝ) = 2 * k := by rw [hq]; push_cast; ring
    rw [abs_lt] at hA hB hC
    rcases ep with h | h <;> rcases ep2 with h' | h' <;> rw [h] at e1r e2r <;>
      rw [h'] at e2r <;> push_cast at e1r e2r <;> nlinarith
