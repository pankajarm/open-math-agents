import OMAStatements.S_mo_383089

namespace OMA.S_mo_383089.Sol7

theorem p1 (q : ℕ) [Fact (Nat.Prime q)] (hq : q ≠ 2) (a : (ZMod q)ˣ) :
    (∃ r : ℕ, a ^ r = -1) ↔ Even (orderOf a) := by
  have h2 : 2 < q := lt_of_le_of_ne (Fact.out : q.Prime).two_le (Ne.symm hq)
  haveI : Fact (2 < q) := ⟨h2⟩
  have hne : (-1 : (ZMod q)ˣ) ≠ 1 := by
    intro h
    have := congrArg (fun u : (ZMod q)ˣ => (u : ZMod q)) h
    simp only [Units.val_neg, Units.val_one] at this
    exact ZMod.neg_one_ne_one this
  constructor
  · rintro ⟨r, hr⟩
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    have h2r : a ^ (2 * r) = 1 := by rw [pow_mul', hr]; simp
    have hd : orderOf a ∣ 2 * r := orderOf_dvd_of_pow_eq_one h2r
    have hcop : Nat.Coprime (orderOf a) 2 := Nat.Coprime.symm ((Nat.coprime_two_left).mpr hodd)
    have : orderOf a ∣ r := hcop.dvd_of_dvd_mul_left hd
    apply hne
    rw [← hr]
    exact orderOf_dvd_iff_pow_eq_one.mp this
  · rintro ⟨k, hk⟩
    have hpos : 0 < orderOf a := orderOf_pos a
    refine ⟨k, ?_⟩
    have hsq : (a ^ k) * (a ^ k) = 1 := by rw [← pow_add, ← hk, pow_orderOf_eq_one]
    have hne1 : a ^ k ≠ 1 := pow_ne_one_of_lt_orderOf (by omega) (by omega)
    have hz : ((a ^ k : (ZMod q)ˣ) : ZMod q) * ((a ^ k : (ZMod q)ˣ) : ZMod q) = 1 := by
      rw [← Units.val_mul, hsq, Units.val_one]
    rcases mul_self_eq_one_iff.mp hz with h | h
    · exact absurd (Units.ext (by simpa using h)) hne1
    · exact Units.ext (by simpa using h)

theorem cnt (q : ℕ) [Fact (Nat.Prime q)] (hq : q ≠ 2)
    [DecidablePred (fun a : (ZMod q)ˣ => ∃ r : ℕ, a ^ r = -1)] :
    (Finset.univ.filter (fun a : (ZMod q)ˣ => ∃ r : ℕ, a ^ r = -1)).card =
      (q - 1) - (q - 1) / 2 ^ padicValNat 2 (q - 1) := by
  classical
  have hcard : Fintype.card (ZMod q)ˣ = q - 1 := ZMod.card_units q
  have h2 : 2 < q := lt_of_le_of_ne (Fact.out : q.Prime).two_le (Ne.symm hq)
  set n := q - 1 with hn
  set v := padicValNat 2 n with hv
  set m := n / 2 ^ v with hm
  have hn0 : n ≠ 0 := by omega
  have hdv : 2 ^ v ∣ n := pow_padicValNat_dvd
  have hnm : n = 2 ^ v * m := (Nat.mul_div_cancel' hdv).symm
  have hm0 : m ≠ 0 := by rintro h; rw [h] at hnm; omega
  have hmodd : Odd m := by
    rw [← Nat.not_even_iff_odd]
    rintro ⟨t, ht⟩
    have : 2 ^ (v + 1) ∣ n := ⟨t, by rw [hnm, ht, pow_succ]; ring⟩
    exact pow_succ_padicValNat_not_dvd hn0 this
  have hmn : m ∣ n := ⟨2 ^ v, by rw [hnm, mul_comm]⟩
  -- elements with a^m = 1 counted
  have hcm : (Finset.univ.filter (fun a : (ZMod q)ˣ => a ^ m = 1)).card = m := by
    rw [← sum_card_orderOf_eq_card_pow_eq_one hm0]
    conv_rhs => rw [← Nat.sum_totient m]
    apply Finset.sum_congr rfl
    intro d hd
    have hdm : d ∣ m := Nat.dvd_of_mem_divisors hd
    exact IsCyclic.card_orderOf_eq_totient (hdm.trans (hmn.trans (by rw [hcard])))
  have hiff : ∀ a : (ZMod q)ˣ, (∃ r : ℕ, a ^ r = -1) ↔ ¬ a ^ m = 1 := by
    intro a
    rw [p1 q hq a, ← orderOf_dvd_iff_pow_eq_one]
    have hon : orderOf a ∣ n := by rw [← hcard]; exact orderOf_dvd_card
    constructor
    · intro he hd
      have := (hmodd.of_dvd_nat hd)
      exact (Nat.not_even_iff_odd.mpr this) he
    · intro hnd
      by_contra hodd
      rw [Nat.not_even_iff_odd] at hodd
      apply hnd
      have hcop : Nat.Coprime (orderOf a) (2 ^ v) :=
        Nat.Coprime.pow_right _ (Nat.Coprime.symm ((Nat.coprime_two_left).mpr hodd))
      exact hcop.dvd_of_dvd_mul_left (hnm ▸ hon)
  have hfilt : (Finset.univ.filter (fun a : (ZMod q)ˣ => ∃ r : ℕ, a ^ r = -1)) =
      Finset.univ \ (Finset.univ.filter (fun a : (ZMod q)ˣ => a ^ m = 1)) := by
    ext a; simp [hiff a]
  rw [hfilt, Finset.card_sdiff_of_subset (Finset.subset_univ _), hcm, Finset.card_univ, hcard]

theorem p3 (q : ℕ) [Fact (Nat.Prime q)] (hq : q ≠ 2)
    [DecidablePred (fun a : (ZMod q)ˣ => ∃ r : ℕ, a ^ r = -1)] :
    ((Finset.univ.filter (fun a : (ZMod q)ˣ => ∃ r : ℕ, a ^ r = -1)).card : ℚ) / (q - 1 : ℚ) =
      1 - (2 : ℚ)⁻¹ ^ padicValNat 2 (q - 1) := by
  rw [cnt q hq]
  have h2 : 2 < q := lt_of_le_of_ne (Fact.out : q.Prime).two_le (Ne.symm hq)
  have hq1 : ((q : ℚ) - 1) = ((q - 1 : ℕ) : ℚ) := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [hq1]
  set n := q - 1 with hn
  set v := padicValNat 2 n with hv
  set m := n / 2 ^ v with hm
  have hn0 : n ≠ 0 := by omega
  have hdv : 2 ^ v ∣ n := pow_padicValNat_dvd
  have hnm : n = 2 ^ v * m := (Nat.mul_div_cancel' hdv).symm
  have hm0 : m ≠ 0 := by rintro h; rw [h] at hnm; omega
  have hmle : m ≤ n := Nat.div_le_self _ _
  rw [Nat.cast_sub hmle]
  have hnq : (n : ℚ) = 2 ^ v * m := by rw [hnm]; push_cast; ring
  have hmq : (m : ℚ) ≠ 0 := by exact_mod_cast hm0
  rw [hnq, inv_pow]
  field_simp

theorem p4 (ε : ℚ) (hε : 0 < ε) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ (q : ℕ) [Fact (Nat.Prime q)], q ≠ 2 → 2 ^ m ∣ (q - 1) →
      ∀ [DecidablePred (fun a : (ZMod q)ˣ => ∃ r : ℕ, a ^ r = -1)],
        1 - ε < ((Finset.univ.filter (fun a : (ZMod q)ˣ => ∃ r : ℕ, a ^ r = -1)).card : ℚ) /
          (q - 1 : ℚ) := by
  obtain ⟨n0, hn0⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2⁻¹ : ℚ) < 1)
  refine ⟨max n0 1, le_max_right _ _, ?_⟩
  intro q _ hq hdvd _
  rw [p3 q hq]
  have h2 : 2 < q := lt_of_le_of_ne (Fact.out : q.Prime).two_le (Ne.symm hq)
  have hle : max n0 1 ≤ padicValNat 2 (q - 1) := (padicValNat_dvd_iff_le (by omega)).mp hdvd
  have : (2⁻¹ : ℚ) ^ padicValNat 2 (q - 1) ≤ (2⁻¹ : ℚ) ^ n0 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) ((le_max_left _ _).trans hle)
  linarith

end OMA.S_mo_383089.Sol7

theorem OMA.solution : type_of% @OMA.S_mo_383089.main := by
  classical
  refine ⟨fun q _ hq a => OMA.S_mo_383089.Sol7.p1 q hq a,
    fun q _ hq => OMA.S_mo_383089.Sol7.cnt q hq,
    fun q _ hq => OMA.S_mo_383089.Sol7.p3 q hq, fun ε hε => ?_⟩
  obtain ⟨m, hm, h⟩ := OMA.S_mo_383089.Sol7.p4 ε hε
  exact ⟨m, hm, fun q _ hq hd => h q hq hd⟩
