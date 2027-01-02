import OMAStatements.S_mo_355091_c2
import Mathlib

open scoped Classical

namespace W5M355091

open Finset Real

theorem tele (n : ℕ) (hn : 1 ≤ n) :
    ∑ m ∈ Icc 2 n, Real.log m / ((m : ℝ) * ((m : ℝ) - 1)) ≤ 2 - (2 + Real.log n) / n := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hpos : (0 : ℝ) < n := by linarith
    have hlog : Real.log ((n : ℝ) + 1) - Real.log n ≤ 1 / n := by
      rw [← Real.log_div (by positivity) hpos.ne']
      have := Real.log_le_sub_one_of_pos (show (0:ℝ) < ((n:ℝ) + 1) / n by positivity)
      have h2 : ((n:ℝ) + 1) / n - 1 = 1 / n := by field_simp; ring
      linarith
    have key : ((n : ℝ) + 1) * (Real.log ((n : ℝ) + 1) - Real.log n) ≤ 2 := by
      have h3 : ((n : ℝ) + 1) * (1 / n) ≤ 2 := by
        rw [mul_one_div, div_le_iff₀ hpos]; linarith
      have h4 : 0 ≤ (n : ℝ) + 1 := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hlog h4]
    push_cast
    have e1 : ((n : ℝ) + 1) * ((n : ℝ) + 1 - 1) = ((n : ℝ) + 1) * n := by ring
    rw [e1]
    have hdiff : (2 - (2 + Real.log ((n : ℝ) + 1)) / ((n : ℝ) + 1)) -
        ((2 - (2 + Real.log n) / n) + Real.log ((n : ℝ) + 1) / (((n : ℝ) + 1) * n)) =
        (2 - ((n : ℝ) + 1) * (Real.log ((n : ℝ) + 1) - Real.log n)) / (((n : ℝ) + 1) * n) := by
      field_simp
      ring
    have : 0 ≤ (2 - ((n : ℝ) + 1) * (Real.log ((n : ℝ) + 1) - Real.log n)) / (((n : ℝ) + 1) * n) :=
      div_nonneg (by linarith) (by positivity)
    linarith

theorem log_fact_eq (n : ℕ) :
    Real.log (n.factorial : ℕ) =
      ∑ p ∈ Nat.primesBelow (n + 1), ((n.factorial).factorization p : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    rw [Nat.support_factorization] at hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    rw [hpp.dvd_factorial] at hd
    rw [Nat.mem_primesBelow]
    exact ⟨by omega, hpp⟩
  · intro p _
    simp


theorem upper (n : ℕ) (hn : 1 ≤ n) :
    ∑ p ∈ Nat.primesBelow (n + 1), Real.log p / p ≤ Real.log n + Real.log 4 := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hterm : ∀ p ∈ Nat.primesBelow (n + 1),
      (n : ℝ) * (Real.log p / p) ≤
        ((n.factorial).factorization p : ℝ) * Real.log p + Real.log p := by
    intro p hp
    rw [Nat.mem_primesBelow] at hp
    have hpp := hp.2
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hlp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    have h1 : n / p ≤ (n.factorial).factorization p := by
      rw [Nat.factorization_factorial hpp (Nat.lt_add_one (Nat.log p n))]
      have hmem : 1 ∈ Ico 1 (Nat.log p n + 1) := by
        rw [Finset.mem_Ico]
        refine ⟨le_rfl, ?_⟩
        have : 1 ≤ Nat.log p n := Nat.le_log_of_pow_le hpp.one_lt (by simpa using (show p ≤ n by omega))
        omega
      have := Finset.single_le_sum (f := fun i => n / p ^ i) (fun _ _ => Nat.zero_le _) hmem
      simpa using this
    have h2 : (n : ℝ) / p ≤ ((n / p : ℕ) : ℝ) + 1 := by
      rw [div_le_iff₀ hp0]
      have : n < (n / p + 1) * p := by
        have := Nat.lt_div_mul_add (a := n) hpp.pos
        linarith
      exact_mod_cast this.le
    have h3 : ((n / p : ℕ) : ℝ) ≤ ((n.factorial).factorization p : ℝ) := by exact_mod_cast h1
    calc (n : ℝ) * (Real.log p / p) = Real.log p * ((n : ℝ) / p) := by ring
      _ ≤ Real.log p * (((n.factorial).factorization p : ℝ) + 1) := by
          apply mul_le_mul_of_nonneg_left _ hlp; linarith
      _ = _ := by ring
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← log_fact_eq] at hsum
  have htheta : ∑ p ∈ Nat.primesBelow (n + 1), Real.log p ≤ Real.log 4 * n := by
    have := Chebyshev.theta_le_log4_mul_x (x := (n : ℝ)) (by positivity)
    rw [Chebyshev.theta_eq_sum_primesLE_log] at this
    exact this
  have hfact : Real.log (n.factorial : ℕ) ≤ n * Real.log n := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by exact_mod_cast Nat.factorial_pos n)
    exact_mod_cast Nat.factorial_le_pow n
  have : (n : ℝ) * ∑ p ∈ Nat.primesBelow (n + 1), Real.log p / p ≤
      (n : ℝ) * (Real.log n + Real.log 4) := by nlinarith
  exact le_of_mul_le_mul_left this hnr

theorem lower (n : ℕ) (hn : 1 ≤ n) :
    Real.log n - 3 ≤ ∑ p ∈ Nat.primesBelow (n + 1), Real.log p / p := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hterm : ∀ p ∈ Nat.primesBelow (n + 1),
      ((n.factorial).factorization p : ℝ) * Real.log p ≤
        (n : ℝ) * (Real.log p / p + Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) := by
    intro p hp
    rw [Nat.mem_primesBelow] at hp
    have hpp := hp.2
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
    have hlp : 0 ≤ Real.log p := Real.log_nonneg hp1.le
    have h1 := Nat.factorization_factorial_le_div_pred hpp n
    have h2 : (((n / (p - 1) : ℕ)) : ℝ) ≤ (n : ℝ) / ((p : ℝ) - 1) := by
      have := Nat.cast_div_le (α := ℝ) (m := n) (n := p - 1)
      have hc : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
        rw [Nat.cast_sub hpp.one_lt.le]; simp
      rw [hc] at this
      exact this
    have h3 : ((n.factorial).factorization p : ℝ) ≤ (n : ℝ) / ((p : ℝ) - 1) :=
      le_trans (by exact_mod_cast h1) h2
    have heq : Real.log p / p + Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) =
        Real.log p / ((p : ℝ) - 1) := by
      have : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp
      ring
    rw [heq]
    calc ((n.factorial).factorization p : ℝ) * Real.log p ≤ (n : ℝ) / ((p : ℝ) - 1) * Real.log p :=
          mul_le_mul_of_nonneg_right h3 hlp
      _ = _ := by ring
  have hsum := Finset.sum_le_sum hterm
  rw [← log_fact_eq, ← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  have hst := Stirling.le_log_factorial_stirling (n := n) (by omega)
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hpi : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by nlinarith [Real.pi_gt_three])
  have hR : ∑ p ∈ Nat.primesBelow (n + 1), Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 2 := by
    have hsub : Nat.primesBelow (n + 1) ⊆ Icc 2 n := by
      intro p hp
      rw [Nat.mem_primesBelow] at hp
      rw [Finset.mem_Icc]
      exact ⟨hp.2.two_le, by omega⟩
    have hnn : ∀ m ∈ Icc 2 n, m ∉ Nat.primesBelow (n + 1) →
        0 ≤ Real.log m / ((m : ℝ) * ((m : ℝ) - 1)) := by
      intro m hm _
      rw [Finset.mem_Icc] at hm
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm.1
      apply div_nonneg (Real.log_nonneg (by linarith))
      nlinarith
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub hnn
    have h2 := tele n hn
    have h3 : 0 ≤ (2 + Real.log n) / n := by positivity
    linarith
  have hfl : (n : ℝ) * Real.log n - n ≤ Real.log (n.factorial : ℕ) := by
    have : (n : ℝ) * Real.log n - n + Real.log n / 2 + Real.log (2 * Real.pi) / 2 ≤
        Real.log (n.factorial : ℕ) := by simpa using hst
    linarith
  have : (n : ℝ) * (Real.log n - 3) ≤ (n : ℝ) * ∑ p ∈ Nat.primesBelow (n + 1), Real.log p / p := by
    nlinarith
  exact le_of_mul_le_mul_left this hnr


noncomputable def phi (p : ℕ) : Ideal (NumberField.RingOfIntegers ℚ) :=
  Ideal.map Rat.ringOfIntegersEquiv.symm (Ideal.span {(p : ℤ)})

theorem absNorm_phi (p : ℕ) : Ideal.absNorm (phi p) = p := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have e1 := Ideal.quotientEquiv (Ideal.span {(p : ℤ)}) (phi p) Rat.ringOfIntegersEquiv.symm rfl
  rw [← Nat.card_congr e1.toEquiv, Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv,
    Nat.card_zmod]

theorem phi_prime (p : ℕ) (hp : p.Prime) : (phi p).IsPrime := by
  have h0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime h0).mpr (Nat.prime_iff_prime_int.mp hp)
  unfold phi
  exact Ideal.map_isPrime_of_equiv _

theorem exists_phi (P : Ideal (NumberField.RingOfIntegers ℚ)) (hP : P.IsPrime) (hb : P ≠ ⊥) :
    ∃ p : ℕ, p.Prime ∧ P = phi p := by
  set e := Rat.ringOfIntegersEquiv
  set J : Ideal ℤ := Ideal.map e P with hJ
  have hJp : J.IsPrime := Ideal.map_isPrime_of_equiv _
  have hJb : J ≠ ⊥ := by
    intro h
    apply hb
    rw [hJ] at h
    exact (Ideal.map_eq_bot_iff_of_injective e.injective).mp h
  obtain ⟨a, ha⟩ := (Submodule.IsPrincipal.principal J)
  have ha' : J = Ideal.span {(a.natAbs : ℤ)} := by rw [Int.span_natAbs]; exact ha
  have ha0 : (a.natAbs : ℤ) ≠ 0 := by
    intro h0
    apply hJb
    rw [ha', h0]
    simp
  have hpr : Prime (a.natAbs : ℤ) := by
    rw [ha'] at hJp
    exact (Ideal.span_singleton_prime ha0).mp hJp
  refine ⟨a.natAbs, Nat.prime_iff_prime_int.mpr hpr, ?_⟩
  unfold phi
  rw [← ha']
  rw [hJ]
  exact (Ideal.map_of_equiv e).symm


theorem finsum_eq (x : ℝ) (hx : 0 ≤ x) :
    (∑ᶠ P : Ideal (NumberField.RingOfIntegers ℚ),
      if P.IsPrime ∧ P ≠ ⊥ ∧ (Ideal.absNorm P : ℝ) ≤ x
      then Real.log (Ideal.absNorm P : ℝ) / (Ideal.absNorm P : ℝ) else 0) =
    ∑ p ∈ Nat.primesBelow (⌊x⌋₊ + 1), Real.log p / p := by
  have hsupp : (Function.support fun P : Ideal (NumberField.RingOfIntegers ℚ) =>
      if P.IsPrime ∧ P ≠ ⊥ ∧ (Ideal.absNorm P : ℝ) ≤ x
      then Real.log (Ideal.absNorm P : ℝ) / (Ideal.absNorm P : ℝ) else 0) ⊆
      ((Nat.primesBelow (⌊x⌋₊ + 1)).image phi : Set _) := by
    intro P hP
    rw [Function.mem_support] at hP
    by_cases hc : P.IsPrime ∧ P ≠ ⊥ ∧ (Ideal.absNorm P : ℝ) ≤ x
    · obtain ⟨p, hp, rfl⟩ := exists_phi P hc.1 hc.2.1
      have h3 := hc.2.2
      rw [absNorm_phi] at h3
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
      refine ⟨p, ?_, rfl⟩
      rw [Nat.mem_primesBelow]
      refine ⟨?_, hp⟩
      have := Nat.le_floor h3
      omega
    · exact absurd (if_neg hc) hP
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro p hp
    rw [Nat.mem_primesBelow] at hp
    have hpx : (p : ℝ) ≤ x := by
      have h1 : p ≤ ⌊x⌋₊ := by omega
      exact le_trans (by exact_mod_cast h1) (Nat.floor_le hx)
    have hc : (phi p).IsPrime ∧ phi p ≠ ⊥ ∧ (Ideal.absNorm (phi p) : ℝ) ≤ x := by
      refine ⟨phi_prime p hp.2, ?_, by rw [absNorm_phi]; exact hpx⟩
      intro h
      have := absNorm_phi p
      rw [h, Ideal.absNorm_bot] at this
      exact hp.2.ne_zero this.symm
    rw [if_pos hc, absNorm_phi]
  · intro p _ q _ h
    have := congrArg Ideal.absNorm h
    simpa [absNorm_phi] using this

theorem main_aux : ∀ x : ℝ, 1 ≤ x →
    |(∑ᶠ P : Ideal (NumberField.RingOfIntegers ℚ),
      if P.IsPrime ∧ P ≠ ⊥ ∧ (Ideal.absNorm P : ℝ) ≤ x
      then Real.log (Ideal.absNorm P : ℝ) / (Ideal.absNorm P : ℝ) else 0) - Real.log x| ≤ 4 := by
  intro x hx
  rw [finsum_eq x (by linarith)]
  set n := ⌊x⌋₊ with hn
  have hn1 : 1 ≤ n := by rw [hn]; exact Nat.le_floor (by simpa using hx)
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hnx : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxn : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have hup := upper n hn1
  have hlo := lower n hn1
  have hl1 : Real.log n ≤ Real.log x := Real.log_le_log (by linarith) hnx
  have hl2 : Real.log x ≤ Real.log 2 + Real.log n := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    apply Real.log_le_log (by linarith)
    linarith
  have h4 : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num); linarith
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  rw [abs_le]
  constructor <;> linarith

end W5M355091

theorem OMA.solution : type_of% @OMA.S_mo_355091_c2.main := W5M355091.main_aux
