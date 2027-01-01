import OMAStatements.S_mo_342000_c2
import Mathlib

open Polynomial OMA.S_mo_342000_c2

namespace W4b342000

theorem norm_eq (z : GaussianInt) : z.norm = z.re ^ 2 + z.im ^ 2 := by
  rw [Zsqrtd.norm_def]; ring

theorem prime_of_norm {z : GaussianInt} {p : ℕ} (hp : p.Prime) (h : z.norm = p) : Prime z := by
  apply Irreducible.prime
  constructor
  · intro hu
    have := Zsqrtd.norm_eq_one_iff.mpr hu
    rw [h, Int.natAbs_natCast] at this
    exact hp.one_lt.ne' this
  · intro u v huv
    have e : u.norm.natAbs * v.norm.natAbs = p := by
      rw [← Int.natAbs_mul, ← Zsqrtd.norm_mul, ← huv, h, Int.natAbs_natCast]
    rcases (Nat.prime_mul_iff.mp (e ▸ hp)) with h | h
    · exact Or.inr (Zsqrtd.norm_eq_one_iff.mp h.2)
    · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp h.2)

theorem exists_dvd {z : GaussianInt} (hz : Prime z) (n : ℕ) (hn : n ≠ 0) :
    z ∣ (n : GaussianInt) → ∃ p : ℕ, p.Prime ∧ z ∣ (p : GaussianInt) := by
  induction n using Nat.recOnMul with
  | zero => exact absurd rfl hn
  | one => intro h; exact absurd (isUnit_of_dvd_one (by simpa using h)) hz.not_unit
  | prime p hp => exact fun h => ⟨p, hp, h⟩
  | mul a b iha ihb =>
    intro h
    rw [Nat.cast_mul] at h
    rcases hz.dvd_or_dvd h with h | h
    · exact iha (left_ne_zero_of_mul hn) h
    · exact ihb (right_ne_zero_of_mul hn) h

theorem norm_prime {z : GaussianInt} (hz : Prime z) (h1 : z.re ≠ 0) (h2 : z.im ≠ 0) :
    z.norm.natAbs.Prime := by
  have hN : z.norm.natAbs ≠ 0 := by
    rw [Int.natAbs_ne_zero]
    exact (GaussianInt.norm_pos.mpr hz.ne_zero).ne'
  have hd : z ∣ ((z.norm.natAbs : ℕ) : GaussianInt) := by
    refine ⟨star z, ?_⟩
    rw [← Zsqrtd.norm_eq_mul_conj, GaussianInt.natCast_natAbs_norm]
  obtain ⟨p, hp, w, hw⟩ := exists_dvd hz _ hN hd
  have e : z.norm.natAbs * w.norm.natAbs = p ^ 2 := by
    rw [← Int.natAbs_mul, ← Zsqrtd.norm_mul, ← hw, Zsqrtd.norm_natCast, sq, Int.natAbs_mul]
    simp
  obtain ⟨k, hk, hk'⟩ := (Nat.dvd_prime_pow hp).mp ⟨_, e.symm⟩
  interval_cases k
  · exact absurd (Zsqrtd.norm_eq_one_iff.mp (by simpa using hk')) hz.not_unit
  · rw [hk', pow_one]; exact hp
  · exfalso
    have w1 : w.norm.natAbs = 1 := by
      rw [hk'] at e
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) (by rw [e, mul_one])
    have w1 : w.norm = 1 := by
      have := GaussianInt.abs_natCast_norm w
      rw [w1] at this
      exact_mod_cast this.symm
    have ez : z = (p : GaussianInt) * star w := by
      rw [hw, mul_assoc, ← Zsqrtd.norm_eq_mul_conj, w1]
      simp
    have r1 : w.re ≠ 0 := by
      intro h
      apply h1
      rw [ez]
      simp [h]
    have r2 : w.im ≠ 0 := by
      intro h
      apply h2
      rw [ez]
      simp [h]
    rw [norm_eq] at w1
    have := sq_pos_of_ne_zero r1
    have := sq_pos_of_ne_zero r2
    omega

theorem big (N : ℕ) : ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ N < a ∧ Odd (a + b) ∧ (a ^ 2 + b ^ 2).Prime := by
  obtain ⟨p, hp, hlt, hm⟩ := Nat.exists_prime_gt_modEq_one (k := 4) (2 * N ^ 2) (by norm_num)
  have hm : p % 4 = 1 := hm
  haveI := Fact.mk hp
  obtain ⟨a, b, h⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  have nsq (c : ℕ) : c ^ 2 ≠ p := fun h => Irreducible.not_isSquare hp ⟨c, by rw [← h, sq]⟩
  have a0 : 0 < a := by
    rcases Nat.eq_zero_or_pos a with rfl | h'
    · exact absurd (by simpa using h) (nsq b)
    · exact h'
  have b0 : 0 < b := by
    rcases Nat.eq_zero_or_pos b with rfl | h'
    · exact absurd (by simpa using h) (nsq a)
    · exact h'
  have od : Odd (a + b) := by
    have : Odd (a ^ 2 + b ^ 2) := by rw [h, Nat.odd_iff]; omega
    rw [Nat.odd_add] at this ⊢
    simpa [Nat.odd_pow_iff, Nat.even_pow] using this
  rcases le_total a b with hab | hab
  · refine ⟨b, a, b0, a0, ?_, by rwa [add_comm], by rwa [add_comm, h]⟩
    by_contra hh
    nlinarith
  · refine ⟨a, b, a0, b0, ?_, od, by rwa [h]⟩
    by_contra hh
    nlinarith

theorem irr (a : ℕ) (ha : 0 < a) : Irreducible (X ^ 2 + C ((a : ℤ) ^ 2)) := by
  have mon : (X ^ 2 + C ((a : ℤ) ^ 2)).Monic := monic_X_pow_add_C _ two_ne_zero
  have deg : (X ^ 2 + C ((a : ℤ) ^ 2)).natDegree = 2 := natDegree_X_pow_add_C
  rw [mon.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro x hx
  have := isRoot_of_mem_roots hx
  simp only [IsRoot, eval_add, eval_pow, eval_X, eval_C] at this
  have : 0 < (a : ℤ) ^ 2 := by positivity
  nlinarith [sq_nonneg x]

end W4b342000

open W4b342000

theorem OMA.solution : type_of% @OMA.S_mo_342000_c2.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a, b, ha, hb, h, _⟩
    omega
  · intro n hn
    constructor
    · rintro ⟨a, b, ha, hb, rfl, hp⟩
      have key (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hn : Odd (a + b)) (hab : a ≤ b)
          (hp : (a ^ 2 + b ^ 2).Prime) :
          ∃ m : ℕ, Odd m ∧ m < a + b ∧ (((a + b) ^ 2 + m ^ 2) / 2).Prime := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hab
        refine ⟨m, ?_, by omega, ?_⟩
        · rw [Nat.odd_iff] at *
          omega
        · rw [show (a + (a + m)) ^ 2 + m ^ 2 = 2 * (a ^ 2 + (a + m) ^ 2) by ring,
            Nat.mul_div_cancel_left _ two_pos]
          exact hp
      rcases le_total a b with h | h
      · exact key a b ha hb hn h hp
      · rw [add_comm a b] at hn ⊢
        exact key b a hb ha hn h (by rwa [add_comm])
    · rintro ⟨m, hm, hlt, hp⟩
      obtain ⟨b, hb⟩ : ∃ b, n = m + 2 * b := ⟨(n - m) / 2, by
        rw [Nat.odd_iff] at *
        omega⟩
      subst hb
      refine ⟨m + b, b, by omega, by omega, by ring, ?_⟩
      rw [show (m + 2 * b) ^ 2 + m ^ 2 = 2 * ((m + b) ^ 2 + b ^ 2) by ring,
        Nat.mul_div_cancel_left _ two_pos] at hp
      exact hp
  · refine Set.infinite_of_not_bddAbove ?_
    rintro ⟨N, hN⟩
    obtain ⟨a, b, ha, hb, hlt, hod, hp⟩ := big N
    have : a + b ≤ N := hN ⟨hod, a, b, ha, hb, rfl, hp⟩
    omega
  · intro a ha
    constructor
    · rintro ⟨b, hb, hp⟩
      refine ⟨⟨a, b⟩, rfl, by simpa using hb.ne', prime_of_norm hp ?_⟩
      rw [norm_eq]
      push_cast
      rfl
    · rintro ⟨z, h1, h2, hz⟩
      refine ⟨z.im.natAbs, Int.natAbs_pos.mpr h2, ?_⟩
      have := norm_prime hz (by rw [h1]; exact_mod_cast ha.ne') h2
      convert this using 1
      zify
      rw [abs_of_nonneg (GaussianInt.norm_nonneg z), norm_eq, h1, sq_abs]
  · refine Set.infinite_of_not_bddAbove ?_
    rintro ⟨N, hN⟩
    obtain ⟨a, b, ha, hb, hlt, hod, hp⟩ := big N
    have : a ≤ N := hN ⟨ha, b, hb, hp⟩
    omega
  · intro B a ha
    have h := B _ (irr a ha) (by rw [natDegree_X_pow_add_C]; norm_num)
      (by rw [(monic_X_pow_add_C _ two_ne_zero).leadingCoeff]; norm_num) (by
        intro p hp
        by_contra hh
        push Not at hh
        have h0 := hh 0
        have h1 := hh 1
        simp only [eval_add, eval_pow, eval_X, eval_C] at h0 h1
        have : (p : ℤ) ∣ 1 := by
          have := dvd_sub h1 h0
          simpa using this
        exact hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) this))
    refine (h.sdiff (Set.finite_singleton 0)).mono ?_
    rintro b ⟨⟨p, hp, e⟩, hb⟩
    refine ⟨Nat.pos_of_ne_zero hb, ?_⟩
    simp only [eval_add, eval_pow, eval_X, eval_C] at e
    have : a ^ 2 + b ^ 2 = p := by
      rw [add_comm]
      exact_mod_cast e
    rwa [this]
