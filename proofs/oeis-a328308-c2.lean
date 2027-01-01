import OMAStatements.S_oeis_a328308_c2
import Mathlib

namespace ArithDerivPP

open OMA.S_oeis_a328308_c2 Finset

lemma D_one : D 1 = 0 := by simp [D]

lemma D_prime {p : ℕ} (hp : p.Prime) : D p = 1 := by
  simp [D, hp.primeFactors, hp.factorization_self, Nat.div_self hp.pos]

lemma pp_dvd_term {p e : ℕ} (hp : p.Prime) (he : p ≤ e) : p ^ p ∣ e * p ^ (e - 1) := by
  rcases Nat.eq_or_lt_of_le he with rfl | hlt
  · rw [← pow_succ', Nat.sub_add_cancel hp.one_lt.le]
  · exact Dvd.dvd.mul_left (pow_dvd_pow p (by omega)) e

lemma key {p n : ℕ} (hp : p.Prime) (hn : 0 < n) (h : p ^ p ∣ n) : p ^ p ∣ D n ∧ 0 < D n := by
  have hpn : p ∣ n := (dvd_pow_self p hp.ne_zero).trans h
  have hpf : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.ne'⟩
  have he : p ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hn.ne').mp h
  have hterm : p ^ p ∣ n.factorization p * (n / p) := by
    have h1 : p ^ (n.factorization p - 1) ∣ n / p := by
      apply Nat.dvd_div_of_mul_dvd
      rw [← pow_succ', Nat.sub_add_cancel (by have := hp.one_lt; omega)]
      exact Nat.ordProj_dvd n p
    exact (pp_dvd_term hp he).trans (Nat.mul_dvd_mul_left _ h1)
  refine ⟨Finset.dvd_sum fun q hq => ?_, ?_⟩
  · by_cases hqp : q = p
    · subst hqp; exact hterm
    · have hq' := Nat.prime_of_mem_primeFactors hq
      have hqn := Nat.dvd_of_mem_primeFactors hq
      have hcop : Nat.Coprime (p ^ p) q :=
        Nat.Coprime.pow_left _ ((Nat.coprime_primes hp hq').mpr (Ne.symm hqp))
      have : p ^ p ∣ q * (n / q) := by rw [Nat.mul_div_cancel' hqn]; exact h
      exact Dvd.dvd.mul_left (hcop.dvd_of_dvd_mul_left this) _
  · have hpos : 0 < n.factorization p * (n / p) :=
      Nat.mul_pos (by have := hp.two_le; omega) (Nat.div_pos (Nat.le_of_dvd hn hpn) hp.pos)
    exact lt_of_lt_of_le hpos (Finset.single_le_sum (f := fun q => n.factorization q * (n / q))
      (fun _ _ => Nat.zero_le _) hpf)

lemma iter {p n : ℕ} (hp : p.Prime) (hn : 0 < n) (h : p ^ p ∣ n) :
    ∀ k, p ^ p ∣ D^[k] n ∧ 0 < D^[k] n := by
  intro k
  induction k with
  | zero => exact ⟨h, hn⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact key hp ih.2 ih.1

end ArithDerivPP

theorem OMA.solution : type_of% @OMA.S_oeis_a328308_c2.main := by
  refine ⟨fun p hp => ?_, fun p m hp hm => ?_⟩
  · rw [OMA.S_oeis_a328308_c2.a, if_pos]
    refine ⟨2, ?_⟩
    simp [ArithDerivPP.D_prime hp, ArithDerivPP.D_one]
  · rw [OMA.S_oeis_a328308_c2.a, if_neg]
    rintro ⟨k, hk⟩
    have := (ArithDerivPP.iter hp (Nat.mul_pos (pow_pos hp.pos p) hm) (dvd_mul_right _ m) k).2
    omega
