import OMAStatements.S_oeis_a105880
import Mathlib

theorem OMA.W222.a105880_aux (p : ℕ) (hp : p.Prime) :
    (orderOf (-8 : ZMod p) = p - 1 ↔ orderOf (-2 : ZMod p) = p - 1 ∧ p % 3 ≠ 1) ∧
    (orderOf (-8 : ZMod p) = p - 1 → p % 24 = 5 ∨ p % 24 = 23) := by
  have h2 := hp.two_le
  rcases Nat.lt_or_ge p 4 with hlt | hge
  · rcases hp.eq_two_or_odd with h | h
    · subst h
      have e1 : (-8 : ZMod 2) = 0 := rfl
      have e2 : (-2 : ZMod 2) = 0 := rfl
      simp [e1, e2]
    · have : p = 3 := by omega
      subst this
      have e1 : (-8 : ZMod 3) = 1 := rfl
      have e2 : (-2 : ZMod 3) = 1 := rfl
      simp [e1, e2]
  have := Fact.mk hp
  have hp2 : p ≠ 2 := by omega
  have hp3 : p ≠ 3 := by omega
  have hne : (-2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by
      have := congrArg Neg.neg h
      simpa using this
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have h8 : (-8 : ZMod p) = (-2) ^ 3 := by ring
  set k := orderOf (-2 : ZMod p) with hk
  have hkd : k ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one hne
  have hkpos : 0 < k := Nat.pos_of_dvd_of_pos hkd (by omega)
  have hkle : k ≤ p - 1 := Nat.le_of_dvd (by omega) hkd
  have ho : orderOf (-8 : ZMod p) = k / Nat.gcd k 3 := by
    rw [h8, orderOf_pow' _ (by norm_num)]
  have key : orderOf (-8 : ZMod p) = p - 1 ↔ k = p - 1 ∧ p % 3 ≠ 1 := by
    rw [ho]
    constructor
    · intro h
      have hg : Nat.gcd k 3 = 1 := by
        by_contra hg
        have hgpos : 0 < Nat.gcd k 3 := Nat.gcd_pos_of_pos_left _ hkpos
        have : k / Nat.gcd k 3 < k := Nat.div_lt_self hkpos (by omega)
        omega
      rw [hg, Nat.div_one] at h
      refine ⟨h, ?_⟩
      intro h3
      have : 3 ∣ k := by rw [h]; omega
      have := Nat.Coprime.eq_one_of_dvd (Nat.coprime_comm.mp hg) this
      omega
    · rintro ⟨h, h3⟩
      have hg : Nat.gcd k 3 = 1 := by
        rw [h]
        have : Nat.Coprime 3 (p - 1) := by
          rw [Nat.Prime.coprime_iff_not_dvd (by norm_num)]
          omega
        exact Nat.coprime_comm.mp this
      rw [hg, Nat.div_one, h]
  refine ⟨key, ?_⟩
  intro h
  have h3 := (key.mp h).2
  have hns : ¬ IsSquare (-2 : ZMod p) := by
    rintro ⟨c, hc⟩
    have hsq : (-8 : ZMod p) = (2 * c) ^ 2 := by
      have : (-8 : ZMod p) = 4 * (-2) := by ring
      rw [this, hc]; ring
    have hcne : (2 * c : ZMod p) ≠ 0 := by
      intro h0
      have : ((-2 : ZMod p)) ^ 3 = 0 := by rw [← h8, hsq, h0]; ring
      exact hne ((pow_eq_zero_iff (by norm_num)).mp this)
    have hpow : (-8 : ZMod p) ^ ((p - 1) / 2) = 1 := by
      rw [hsq, ← pow_mul]
      have : 2 * ((p - 1) / 2) = p - 1 := by
        have : p % 2 = 1 := by
          rcases hp.eq_two_or_odd with h | h <;> omega
        omega
      rw [this]
      exact ZMod.pow_card_sub_one_eq_one hcne
    have hdvd := orderOf_dvd_of_pow_eq_one hpow
    rw [h] at hdvd
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  have hmod8 : ¬ (p % 8 = 1 ∨ p % 8 = 3) := fun hh => hns ((ZMod.exists_sq_eq_neg_two_iff hp2).mpr hh)
  have hmod3 : p % 3 ≠ 0 := by
    intro h0
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h <;> omega
  clear_value k
  clear hkd hkle ho key h hns hk
  have e8 : p % 8 = (p % 24) % 8 := (Nat.mod_mod_of_dvd p (by norm_num : 8 ∣ 24)).symm
  have e3 : p % 3 = (p % 24) % 3 := (Nat.mod_mod_of_dvd p (by norm_num : 3 ∣ 24)).symm
  have e2 : p % 2 = (p % 24) % 2 := (Nat.mod_mod_of_dvd p (by norm_num : 2 ∣ 24)).symm
  have hlt : p % 24 < 24 := Nat.mod_lt _ (by norm_num)
  rw [e8] at hmod8
  rw [e3] at h3 hmod3
  rw [e2] at hodd
  generalize p % 24 = r at *
  interval_cases r <;> simp_all

theorem OMA.solution : type_of% @OMA.S_oeis_a105880.main := by
  intro p hp
  exact OMA.W222.a105880_aux p hp
