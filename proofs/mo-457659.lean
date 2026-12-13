import OMAStatements.S_mo_457659
import Mathlib
-- Credit: @pankajarm
open OMA.S_mo_457659

theorem x198_c_mem (p : ℕ) (hp : p.Prime) (r : ℚ) :
    r ∈ locAtPrime p hp ↔ ¬ p ∣ r.den := Iff.rfl

theorem x198_c_part1 (p : ℕ) (hp : p.Prime) :
    Function.Injective (locAtPrime p hp).subtype ∧
      ∀ r : ℚ, ∃ m : ℕ, 0 < m ∧ ∃ x : locAtPrime p hp, (x : ℚ) = (m : ℚ) * r := by
  refine ⟨Subtype.val_injective, fun r => ⟨r.den, r.den_pos, ⟨(r.num : ℚ), ?_⟩, ?_⟩⟩
  · rw [x198_c_mem, Rat.den_intCast]; exact hp.not_dvd_one
  · show (r.num : ℚ) = r.den * r
    rw [mul_comm, Rat.mul_den_eq_num]

theorem x198_c_zero_of (q : ℕ) (hq : q.Prime) (a : ℚ)
    (h : ∀ k : ℕ, ∃ b : ℚ, ¬ q ∣ b.den ∧ a = (q : ℚ) ^ k * b) : a = 0 := by
  obtain ⟨b, hb, hab⟩ := h a.num.natAbs
  set k := a.num.natAbs with hk
  have hq1 : (q : ℚ) ^ k * b * b.den = (q : ℚ) ^ k * b.num := by
    rw [mul_assoc, Rat.mul_den_eq_num]
  have heqQ : (a.num : ℚ) * b.den = ((q : ℤ) ^ k * b.num * a.den : ℤ) := by
    push_cast
    rw [← Rat.mul_den_eq_num a, hab]
    rw [← Rat.mul_den_eq_num b]; ring
  have heqZ : a.num * (b.den : ℤ) = (q : ℤ) ^ k * b.num * a.den := by exact_mod_cast heqQ
  have hN := congrArg Int.natAbs heqZ
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at hN
  have hdvd : q ^ k ∣ a.num.natAbs * b.den := ⟨b.num.natAbs * a.den, by rw [hN]; ring⟩
  have hcop : Nat.Coprime (q ^ k) b.den :=
    Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hq).mpr hb)
  have h2 : q ^ k ∣ a.num.natAbs := hcop.dvd_of_dvd_mul_right hdvd
  have hlt : a.num.natAbs < q ^ k := Nat.lt_pow_self hq.one_lt
  have h0 : a.num.natAbs = 0 := Nat.eq_zero_of_dvd_of_lt h2 hlt
  rw [Int.natAbs_eq_zero, Rat.num_eq_zero] at h0
  exact h0

theorem x198_c_hom (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (f : locAtPrime p hp →+ locAtPrime q hq) (x : locAtPrime p hp) : f x = 0 := by
  have hone : (1 : ℚ) ∈ locAtPrime p hp := by
    rw [x198_c_mem, Rat.den_one]; exact hp.not_dvd_one
  have ha : ((f ⟨1, hone⟩ : locAtPrime q hq) : ℚ) = 0 := by
    apply x198_c_zero_of q hq
    intro k
    have hu : (((q ^ k : ℕ) : ℚ)⁻¹) ∈ locAtPrime p hp := by
      rw [x198_c_mem, Rat.inv_natCast_den]
      have hqk : q ^ k ≠ 0 := pow_ne_zero _ hq.ne_zero
      rw [if_neg hqk]
      intro hd
      exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hd))
    refine ⟨(f ⟨_, hu⟩ : ℚ), (f ⟨_, hu⟩).2, ?_⟩
    have hsm : (q ^ k) • (⟨_, hu⟩ : locAtPrime p hp) = ⟨1, hone⟩ := by
      apply Subtype.ext
      rw [AddSubgroup.coe_nsmul, nsmul_eq_mul]
      show ((q ^ k : ℕ) : ℚ) * ((q ^ k : ℕ) : ℚ)⁻¹ = 1
      apply mul_inv_cancel₀
      exact_mod_cast pow_ne_zero _ hq.ne_zero
    rw [← hsm, map_nsmul, AddSubgroup.coe_nsmul, nsmul_eq_mul]
    push_cast; ring
  obtain ⟨r, hr⟩ := x
  have hrep : r.den • (⟨r, hr⟩ : locAtPrime p hp) = r.num • (⟨1, hone⟩ : locAtPrime p hp) := by
    apply Subtype.ext
    rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_zsmul, nsmul_eq_mul, zsmul_eq_mul]
    show (r.den : ℚ) * r = r.num * 1
    rw [mul_one, mul_comm, Rat.mul_den_eq_num]
  have h1 := congrArg f hrep
  rw [map_nsmul, map_zsmul] at h1
  have h2 := congrArg (fun y : locAtPrime q hq => (y : ℚ)) h1
  simp only [AddSubgroup.coe_nsmul, AddSubgroup.coe_zsmul, nsmul_eq_mul, zsmul_eq_mul,
    ha, mul_zero] at h2
  apply Subtype.ext
  have hd : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_pos.ne'
  rcases mul_eq_zero.mp h2 with h | h
  · exact absurd h hd
  · simpa using h

theorem OMA.solution : type_of% @OMA.S_mo_457659.main := by
  intro p q hp hq hpq
  exact ⟨x198_c_part1 p hp, x198_c_part1 q hq, x198_c_hom p q hp hq hpq,
    x198_c_hom q p hq hp hpq.symm⟩
