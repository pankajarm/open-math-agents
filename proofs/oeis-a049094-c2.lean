import OMAStatements.S_oeis_a049094_c2
import Mathlib

/-!
Proof of oeis-a049094-c2. Part (i) is the refutation on upstream main (proofs/oeis-a049094.lean),
credited on the site to @oh-meh, copied below with its own comment; its final theorem is restated
here as `OrdowskiC2.jovovic_false` with the negated formula written out, since the edition's `main`
is a conjunction. Part (ii) is proved below and shares nothing with that one-line copy: it runs
through the order d of 2 modulo p, the factor p^2 of 2^(d*p) - 1, and the order of 2 modulo p^2.
-/

namespace OrdowskiC2

/-!
The statement is false at the instance below, which is the original proof's counterexample; the kernel evaluates it.
This shortens the earlier proof, whose first version came in #20991.
-/

/-- Jovovic's conjecture, the former edition's statement, is false. -/
theorem jovovic_false :
    ¬ ∀ n : ℕ, 1 ≤ n → (Squarefree (2 ^ n - 1) ↔ Nat.Coprime n (2 ^ n - 1)) :=
  fun h => absurd (h 364) (by decide +kernel)

private lemma one_le_two_pow (n : ℕ) : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by norm_num)

/-- Divisibility of `2 ^ n - 1` read in `ZMod m`. -/
private lemma dvd_iff_pow_eq {m : ℕ} (n : ℕ) : m ∣ 2 ^ n - 1 ↔ (2 : ZMod m) ^ n = 1 := by
  rw [← Nat.modEq_iff_dvd' (one_le_two_pow n), Nat.ModEq, ← ZMod.natCast_eq_natCast_iff']
  push_cast
  exact eq_comm

/-- If `d ∣ n` then `2 ^ d - 1` divides `2 ^ n - 1`. -/
private lemma pow_sub_one_dvd {d n : ℕ} (h : d ∣ n) : 2 ^ d - 1 ∣ 2 ^ n - 1 := by
  have := Nat.sub_dvd_pow_sub_pow (2 ^ d) 1 (n / d)
  rwa [one_pow, ← pow_mul, Nat.mul_div_cancel' h] at this

/-- From `p ∣ 2 ^ d - 1` one gets `p ^ 2 ∣ 2 ^ (d * p) - 1`. -/
private lemma sq_dvd_pow_mul {p d : ℕ} (hd : p ∣ 2 ^ d - 1) : p ^ 2 ∣ 2 ^ (d * p) - 1 := by
  have hz : (p : ℤ) ∣ (2 : ℤ) ^ d - 1 := by
    have h := Int.natCast_dvd_natCast.mpr hd
    rwa [Nat.cast_sub (one_le_two_pow d), Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] at h
  have h2 := dvd_sub_pow_of_dvd_sub (R := ℤ) (p := p) (a := (2 : ℤ) ^ d) (b := 1)
    (by simpa using hz) 1
  rw [pow_one, one_pow, ← pow_mul] at h2
  norm_num at h2
  have key : ((p ^ 2 : ℕ) : ℤ) ∣ ((2 ^ (d * p) - 1 : ℕ) : ℤ) := by
    rw [Nat.cast_sub (one_le_two_pow (d * p))]
    push_cast
    exact h2
  exact_mod_cast key

/-- The order of 2 modulo an odd prime divides `p - 1` and is positive. -/
private lemma ord_lt {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) :
    orderOf (2 : ZMod p) ∣ p - 1 ∧ 0 < orderOf (2 : ZMod p) := by
  have : Fact p.Prime := Fact.mk hp
  have h2 : (2 : ZMod p) ≠ 0 := by
    have : ((2 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun h => hodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
    simpa using this
  have hdvd : orderOf (2 : ZMod p) ∣ p - 1 :=
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h2)
  refine ⟨hdvd, Nat.pos_of_ne_zero fun h => ?_⟩
  rw [h] at hdvd
  have h0 : p - 1 = 0 := Nat.eq_zero_of_zero_dvd hdvd
  have := hp.two_le
  omega

/-- `2 ^ n - 1` is odd for `n >= 1`, so a prime dividing it is odd. -/
private lemma ne_two {p n : ℕ} (hn : 1 ≤ n) (hpm : p ∣ 2 ^ n - 1) : p ≠ 2 := by
  rintro rfl
  have h2 : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have h := Nat.le_of_dvd (by omega) hpm
  have hpar : (2 : ℕ) ∣ 2 ^ n := dvd_pow_self 2 (by omega)
  omega

/-- A prime dividing both `n` and `2 ^ n - 1` has its square dividing `2 ^ n - 1`. -/
private lemma sq_dvd_of_common {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) (hpn : p ∣ n)
    (hpm : p ∣ 2 ^ n - 1) : p ^ 2 ∣ 2 ^ n - 1 := by
  obtain ⟨hdvd, hpos⟩ := ord_lt hp (ne_two hn hpm)
  set d := orderOf (2 : ZMod p) with hdef
  have hdn : d ∣ n := orderOf_dvd_of_pow_eq_one ((dvd_iff_pow_eq n).mp hpm)
  have hpd : p ∣ 2 ^ d - 1 := (dvd_iff_pow_eq d).mpr (pow_orderOf_eq_one _)
  have hlt : d < p := by
    have h1 := Nat.le_of_dvd (by have := hp.two_le; omega) hdvd
    have := hp.two_le
    omega
  have hcop : Nat.Coprime d p := Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr
    (fun h => by have := Nat.le_of_dvd hpos h; omega))
  have hmul : d * p ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hdn hpn
  exact dvd_trans (sq_dvd_pow_mul hpd) (pow_sub_one_dvd hmul)

/-- (ii) Ordowski's conditional form of Jovovic's conjecture. -/
theorem wieferich_equiv (n : ℕ) (hn : 1 ≤ n)
    (hw : ∀ q : ℕ, q.Prime → q ^ 2 ∣ 2 ^ (q - 1) - 1 → ¬ (orderOf (2 : ZMod q) ∣ n)) :
    Squarefree (2 ^ n - 1) ↔ Nat.Coprime n (2 ^ n - 1) := by
  constructor
  · intro hsf
    by_contra hnc
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hnc
    have hpn : p ∣ n := hpg.trans (Nat.gcd_dvd_left _ _)
    have hpm : p ∣ 2 ^ n - 1 := hpg.trans (Nat.gcd_dvd_right _ _)
    have hsq := sq_dvd_of_common hp hn hpn hpm
    rw [pow_two] at hsq
    exact Nat.squarefree_iff_prime_squarefree.mp hsf p hp hsq
  · intro hcop
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hsq
    rw [← pow_two] at hsq
    have hpm : p ∣ 2 ^ n - 1 := dvd_trans (dvd_pow_self p (by norm_num)) hsq
    obtain ⟨hdvd, hpos⟩ := ord_lt hp (ne_two hn hpm)
    set d := orderOf (2 : ZMod p) with hdef
    have hdn : d ∣ n := orderOf_dvd_of_pow_eq_one ((dvd_iff_pow_eq n).mp hpm)
    have hpd : p ∣ 2 ^ d - 1 := (dvd_iff_pow_eq d).mpr (pow_orderOf_eq_one _)
    set e := orderOf (2 : ZMod (p ^ 2)) with hedef
    have hen : e ∣ n := orderOf_dvd_of_pow_eq_one ((dvd_iff_pow_eq n).mp hsq)
    have hedp : e ∣ d * p := orderOf_dvd_of_pow_eq_one ((dvd_iff_pow_eq _).mp
      (sq_dvd_pow_mul hpd))
    by_cases hpe : p ∣ e
    · have hpn : p ∣ n := hpe.trans hen
      have hg : p ∣ Nat.gcd n (2 ^ n - 1) := Nat.dvd_gcd hpn hpm
      rw [Nat.Coprime] at hcop
      rw [hcop] at hg
      exact hp.one_lt.ne' (Nat.eq_one_of_dvd_one hg)
    · have hce : Nat.Coprime e p := Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr hpe)
      have hed : e ∣ d := hce.dvd_of_dvd_mul_right hedp
      have hsqd : p ^ 2 ∣ 2 ^ d - 1 := (dvd_iff_pow_eq d).mpr
        (orderOf_dvd_iff_pow_eq_one.mp hed)
      exact hw p hp (hsqd.trans (pow_sub_one_dvd hdvd)) hdn

end OrdowskiC2

theorem OMA.solution : type_of% @OMA.S_oeis_a049094_c2.main :=
  ⟨OrdowskiC2.jovovic_false, OrdowskiC2.wieferich_equiv⟩
