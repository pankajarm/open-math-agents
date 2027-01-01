import OMAStatements.S_arxiv_2111_14689_c2
import Mathlib

open Polynomial Complex OMA.S_arxiv_2111_14689_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_14689_c2.main := by
  intro m l hm hl
  have hprim : ∀ n : ℕ, 0 < n → IsPrimitiveRoot (zeta n) n := fun n hn =>
    Complex.isPrimitiveRoot_exp n hn.ne'
  have hpow : zeta (m * l) ^ l = zeta m := by
    unfold zeta
    rw [← Complex.exp_nat_mul]
    congr 1
    have : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    have : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
    push_cast
    field_simp
  have hωpow : ∀ i : ℕ, zeta l ^ i = zeta (m * l) ^ (m * i) := by
    intro i
    rw [pow_mul]
    congr 1
    unfold zeta
    rw [← Complex.exp_nat_mul]
    congr 1
    have : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    have : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
    push_cast
    field_simp
  refine ⟨?_, ?_⟩
  · have h := X_pow_sub_C_eq_prod (hprim l hl) hl hpow
    have := congrArg (Polynomial.eval 1) h
    simp only [eval_sub, eval_pow, eval_X, one_pow, eval_C, eval_prod] at this
    rw [this]
    refine Finset.prod_congr rfl fun i _ => by ring
  · intro hcop
    -- choose i with l ∣ 1 + m * i
    have : NeZero l := ⟨hl.ne'⟩
    have hu : IsUnit (m : ZMod l) := (ZMod.isUnit_iff_coprime m l).mpr hcop
    obtain ⟨i0, hi0⟩ : ∃ i : ℕ, i < l ∧ ((1 + m * i : ℕ) : ZMod l) = 0 := by
      refine ⟨(-(hu.unit⁻¹ : (ZMod l)ˣ) : ZMod l).val, ZMod.val_lt _, ?_⟩
      push_cast
      rw [ZMod.natCast_zmod_val]
      have : (m : ZMod l) * ((hu.unit⁻¹ : (ZMod l)ˣ) : ZMod l) = 1 := by
        exact hu.mul_val_inv
      linear_combination -this
    obtain ⟨hi0l, hdiv⟩ := hi0
    rw [ZMod.natCast_eq_zero_iff] at hdiv
    obtain ⟨k, hk⟩ := hdiv
    refine ⟨i0, hi0l, ?_, ?_⟩
    · have hx : zeta (m * l) * zeta l ^ i0 = zeta m ^ k := by
        rw [hωpow, ← pow_succ', ← hpow, ← pow_mul]
        congr 1
        rw [← hk]; ring
      rw [hx]
      apply (hprim m hm).pow_of_coprime
      have : Nat.Coprime (l * k) m := by
        rw [← hk]
        simp [Nat.coprime_comm]
      exact Nat.Coprime.coprime_mul_left this
    · rw [mul_pow, hpow, ← pow_mul, mul_comm i0 l, pow_mul, (hprim l hl).pow_eq_one, one_pow, mul_one]
