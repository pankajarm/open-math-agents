import OMAStatements.S_mo_468409
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open OMA.S_mo_468409

private lemma sum_Ico_id (n : ℕ) (hn : 1 ≤ n) :
    2 * (∑ b ∈ Finset.Ico 1 n, (b : ℤ)) = (n : ℤ) * ((n : ℤ) - 1) := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      rw [Nat.Ico_succ_right_eq_insert_Ico (by omega), Finset.sum_insert (by simp)]
      have h1 := ih (by omega)
      push_cast at h1 ⊢
      linarith

private lemma sum_Ico_sq (n : ℕ) (hn : 1 ≤ n) :
    6 * (∑ b ∈ Finset.Ico 1 n, (b : ℤ) ^ 2) = (n : ℤ) * ((n : ℤ) - 1) * (2 * (n : ℤ) - 1) := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      rw [Nat.Ico_succ_right_eq_insert_Ico (by omega), Finset.sum_insert (by simp)]
      have h1 := ih (by omega)
      push_cast at h1 ⊢
      linarith

private lemma my_mul_sum {α : Type*} (s : Finset α) (f : α → ℤ) (a : ℤ) :
    a * ∑ x ∈ s, f x = ∑ x ∈ s, a * f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => simp [Finset.sum_insert hx, mul_add, ih]

private lemma dedekind_expand (p q : ℕ) (hp : 1 ≤ p) :
    3 * dedekindSumScaled q p =
      (p : ℤ) * ((p : ℤ) - 1) * ((q : ℤ) * (p : ℤ) - 2 * (q : ℤ)) +
      6 * (p : ℤ) ^ 2 * (∑ x ∈ Finset.Ico 1 p, ((x * q / p : ℕ) : ℤ)) -
      12 * (p : ℤ) * (∑ x ∈ Finset.Ico 1 p, (x : ℤ) * ((x * q / p : ℕ) : ℤ)) := by
  have hsum_p1 := sum_Ico_id p hp
  have hsum_p2 := sum_Ico_sq p hp
  have hexpand : dedekindSumScaled q p =
      4 * (q : ℤ) * (∑ b ∈ Finset.Ico 1 p, (b : ℤ) ^ 2) -
      4 * (p : ℤ) * (∑ x ∈ Finset.Ico 1 p, (x : ℤ) * ((x * q / p : ℕ) : ℤ)) -
      2 * (p : ℤ) * (q : ℤ) * (∑ b ∈ Finset.Ico 1 p, (b : ℤ)) +
      2 * (p : ℤ) ^ 2 * (∑ x ∈ Finset.Ico 1 p, ((x * q / p : ℕ) : ℤ)) -
      2 * (p : ℤ) * (∑ b ∈ Finset.Ico 1 p, (b : ℤ)) +
      (p : ℤ) ^ 2 * ((p : ℤ) - 1) := by
    unfold dedekindSumScaled
    have hterm : ∀ b ∈ Finset.Ico 1 p,
        (2 * (b : ℤ) - (p : ℤ)) * (2 * ((b * q % p : ℕ) : ℤ) - (p : ℤ)) =
        (4 * (q : ℤ)) * (b : ℤ) ^ 2 - (4 * (p : ℤ)) * ((b : ℤ) * ((b * q / p : ℕ) : ℤ)) -
        (2 * (p : ℤ) * (q : ℤ)) * (b : ℤ) + (2 * (p : ℤ) ^ 2) * ((b * q / p : ℕ) : ℤ) -
        (2 * (p : ℤ)) * (b : ℤ) + (p : ℤ) ^ 2 := by
      intro b _
      have h0 : (p : ℤ) * ((b * q / p : ℕ) : ℤ) + ((b * q % p : ℕ) : ℤ) = (b : ℤ) * (q : ℤ) := by
        exact_mod_cast Nat.div_add_mod (b * q) p
      have hdiv : ((b * q % p : ℕ) : ℤ) = (b : ℤ) * (q : ℤ) - (p : ℤ) * ((b * q / p : ℕ) : ℤ) := by
        linarith
      rw [hdiv]; ring
    rw [Finset.sum_congr rfl hterm]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico,
      nsmul_eq_mul, ← my_mul_sum]
    have hcard : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
    rw [hcard]; ring
  calc 3 * dedekindSumScaled q p
      = 2 * (q : ℤ) * (6 * ∑ b ∈ Finset.Ico 1 p, (b : ℤ) ^ 2) -
        3 * (p : ℤ) * (q : ℤ) * (2 * ∑ b ∈ Finset.Ico 1 p, (b : ℤ)) -
        3 * (p : ℤ) * (2 * ∑ b ∈ Finset.Ico 1 p, (b : ℤ)) +
        6 * (p : ℤ) ^ 2 * (∑ x ∈ Finset.Ico 1 p, ((x * q / p : ℕ) : ℤ)) -
        12 * (p : ℤ) * (∑ x ∈ Finset.Ico 1 p, (x : ℤ) * ((x * q / p : ℕ) : ℤ)) +
        3 * (p : ℤ) ^ 2 * ((p : ℤ) - 1) := by rw [hexpand]; ring
    _ = 2 * (q : ℤ) * ((p : ℤ) * ((p : ℤ) - 1) * (2 * (p : ℤ) - 1)) -
        3 * (p : ℤ) * (q : ℤ) * ((p : ℤ) * ((p : ℤ) - 1)) -
        3 * (p : ℤ) * ((p : ℤ) * ((p : ℤ) - 1)) +
        6 * (p : ℤ) ^ 2 * (∑ x ∈ Finset.Ico 1 p, ((x * q / p : ℕ) : ℤ)) -
        12 * (p : ℤ) * (∑ x ∈ Finset.Ico 1 p, (x : ℤ) * ((x * q / p : ℕ) : ℤ)) +
        3 * (p : ℤ) ^ 2 * ((p : ℤ) - 1) := by rw [hsum_p2, hsum_p1]
    _ = (p : ℤ) * ((p : ℤ) - 1) * ((q : ℤ) * (p : ℤ) - 2 * (q : ℤ)) +
        6 * (p : ℤ) ^ 2 * (∑ x ∈ Finset.Ico 1 p, ((x * q / p : ℕ) : ℤ)) -
        12 * (p : ℤ) * (∑ x ∈ Finset.Ico 1 p, (x : ℤ) * ((x * q / p : ℕ) : ℤ)) := by ring

set_option maxHeartbeats 800000 in
private lemma dedekind_reciprocity (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (hcop : Nat.Coprime q p) :
    3 * (q : ℤ) ^ 2 * dedekindSumScaled q p + 3 * (p : ℤ) ^ 2 * dedekindSumScaled p q =
      (p : ℤ) * (q : ℤ) * ((p : ℤ) ^ 2 + (q : ℤ) ^ 2 + 1 - 3 * (p : ℤ) * (q : ℤ)) := by
  let S1 : ℤ := ∑ x ∈ Finset.Ico 1 p, ((x * q / p : ℕ) : ℤ)
  let S2 : ℤ := ∑ x ∈ Finset.Ico 1 p, (x : ℤ) * ((x * q / p : ℕ) : ℤ)
  let S3 : ℤ := ∑ x ∈ Finset.Ico 1 p, ((x * q / p : ℕ) : ℤ) ^ 2
  let T1 : ℤ := ∑ y ∈ Finset.Ico 1 q, ((y * p / q : ℕ) : ℤ)
  let T2 : ℤ := ∑ y ∈ Finset.Ico 1 q, (y : ℤ) * ((y * p / q : ℕ) : ℤ)
  let T3 : ℤ := ∑ y ∈ Finset.Ico 1 q, ((y * p / q : ℕ) : ℤ) ^ 2
  have hsum_p1 := sum_Ico_id p hp
  have hsum_p2 := sum_Ico_sq p hp
  have hsum_q1 := sum_Ico_id q hq
  have hsum_q2 := sum_Ico_sq q hq
  have hDqp : 3 * dedekindSumScaled q p =
      (p : ℤ) * ((p : ℤ) - 1) * ((q : ℤ) * (p : ℤ) - 2 * (q : ℤ)) +
      6 * (p : ℤ) ^ 2 * S1 - 12 * (p : ℤ) * S2 := dedekind_expand p q hp
  have hDpq : 3 * dedekindSumScaled p q =
      (q : ℤ) * ((q : ℤ) - 1) * ((p : ℤ) * (q : ℤ) - 2 * (p : ℤ)) +
      6 * (q : ℤ) ^ 2 * T1 - 12 * (q : ℤ) * T2 := dedekind_expand q p hq
  -- Bijection b ↦ b * q % p on Ico 1 p gives ∑ (b * q % p)^2 = ∑ b^2
  have hbij_sq : ∀ (a m : ℕ), 1 ≤ m → Nat.Coprime a m →
      ∑ b ∈ Finset.Ico 1 m, ((b * a % m : ℕ) : ℤ) ^ 2 = ∑ b ∈ Finset.Ico 1 m, (b : ℤ) ^ 2 := by
    intro a m hm hcop_am
    apply Finset.sum_bij (fun b _ => b * a % m)
    · intro b hb
      rw [Finset.mem_Ico] at hb ⊢
      refine ⟨?_, Nat.mod_lt _ (by omega)⟩
      by_contra h0
      have hdiv : m ∣ b * a := Nat.dvd_of_mod_eq_zero (by omega)
      have hdivb : m ∣ b := hcop_am.symm.dvd_of_dvd_mul_right hdiv
      have := Nat.le_of_dvd (by omega) hdivb
      omega
    · intro b1 hb1 b2 hb2 heq
      rw [Finset.mem_Ico] at hb1 hb2
      have hmod : (b1 : ZMod m) * (a : ZMod m) = (b2 : ZMod m) * (a : ZMod m) := by
        have h1 : ((b1 * a % m : ℕ) : ZMod m) = (b1 : ZMod m) * (a : ZMod m) := by
          rw [ZMod.natCast_mod, Nat.cast_mul]
        have h2 : ((b2 * a % m : ℕ) : ZMod m) = (b2 : ZMod m) * (a : ZMod m) := by
          rw [ZMod.natCast_mod, Nat.cast_mul]
        rw [← h1, ← h2, heq]
      haveI : NeZero m := ⟨by omega⟩
      let u := ZMod.unitOfCoprime a hcop_am
      have hu : (u : ZMod m) = (a : ZMod m) := ZMod.coe_unitOfCoprime a hcop_am
      rw [← hu] at hmod
      have hb_eq : (b1 : ZMod m) = (b2 : ZMod m) := u.isUnit.mul_right_cancel hmod
      have hval := congrArg ZMod.val hb_eq
      rwa [ZMod.val_natCast_of_lt hb1.2, ZMod.val_natCast_of_lt hb2.2] at hval
    · intro c hc
      rw [Finset.mem_Ico] at hc
      haveI : NeZero m := ⟨by omega⟩
      let u := ZMod.unitOfCoprime a hcop_am
      let b := ((c : ZMod m) * (u⁻¹ : (ZMod m)ˣ)).val
      have hb_lt : b < m := ZMod.val_lt _
      have hb_mul : (b : ZMod m) * (a : ZMod m) = (c : ZMod m) := by
        have hu : (u : ZMod m) = (a : ZMod m) := ZMod.coe_unitOfCoprime a hcop_am
        rw [← hu]
        simp [b, mul_assoc]
      have hb_pos : 1 ≤ b := by
        by_contra h0
        have hb0 : b = 0 := by omega
        rw [hb0, Nat.cast_zero, zero_mul] at hb_mul
        have := congrArg ZMod.val hb_mul
        rw [ZMod.val_zero, ZMod.val_natCast_of_lt hc.2] at this
        omega
      refine ⟨b, Finset.mem_Ico.mpr ⟨hb_pos, hb_lt⟩, ?_⟩
      have h1 : ((b * a % m : ℕ) : ZMod m) = (c : ZMod m) := by
        rw [ZMod.natCast_mod, Nat.cast_mul, hb_mul]
      have hval := congrArg ZMod.val h1
      rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega)), ZMod.val_natCast_of_lt hc.2] at hval
    · intro _ _; rfl
  -- Relation between T3 and T2
  have hT3 : 6 * (q : ℤ) ^ 2 * T3 =
      12 * (p : ℤ) * (q : ℤ) * T2 +
      (q : ℤ) * ((q : ℤ) - 1) * (2 * (q : ℤ) - 1) * (1 - (p : ℤ) ^ 2) := by
    have hsq := hbij_sq p q hq hcop.symm
    have hexp : ∑ y ∈ Finset.Ico 1 q, ((y * p % q : ℕ) : ℤ) ^ 2 =
        (p : ℤ) ^ 2 * (∑ y ∈ Finset.Ico 1 q, (y : ℤ) ^ 2) -
        2 * (p : ℤ) * (q : ℤ) * T2 + (q : ℤ) ^ 2 * T3 := by
      have hterm : ∀ y ∈ Finset.Ico 1 q,
          ((y * p % q : ℕ) : ℤ) ^ 2 =
          (p : ℤ) ^ 2 * (y : ℤ) ^ 2 - 2 * (p : ℤ) * (q : ℤ) * ((y : ℤ) * ((y * p / q : ℕ) : ℤ)) +
          (q : ℤ) ^ 2 * ((y * p / q : ℕ) : ℤ) ^ 2 := by
        intro y _
        have h0 : (q : ℤ) * ((y * p / q : ℕ) : ℤ) + ((y * p % q : ℕ) : ℤ) = (y : ℤ) * (p : ℤ) := by
          exact_mod_cast Nat.div_add_mod (y * p) q
        have hdiv : ((y * p % q : ℕ) : ℤ) = (y : ℤ) * (p : ℤ) - (q : ℤ) * ((y * p / q : ℕ) : ℤ) := by
          linarith
        rw [hdiv]; ring
      rw [Finset.sum_congr rfl hterm]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← my_mul_sum, T2, T3]
    calc 6 * (q : ℤ) ^ 2 * T3
        = 12 * (p : ℤ) * (q : ℤ) * T2 + (1 - (p : ℤ) ^ 2) * (6 * ∑ y ∈ Finset.Ico 1 q, (y : ℤ) ^ 2) := by
            linarith [hsq, hexp]
      _ = 12 * (p : ℤ) * (q : ℤ) * T2 +
          (q : ℤ) * ((q : ℤ) - 1) * (2 * (q : ℤ) - 1) * (1 - (p : ℤ) ^ 2) := by
            rw [hsum_q2]; ring
  -- Double counting on Ico 1 p × Ico 1 q (no lattice point on diagonal since Coprime q p)
  have hdiag : ∀ x ∈ Finset.Ico 1 p, ∀ y ∈ Finset.Ico 1 q, x * q ≠ y * p := by
    intro x hx y hy heq
    rw [Finset.mem_Ico] at hx hy
    have hdiv : p ∣ x * q := ⟨y, by linarith⟩
    have hdivx : p ∣ x := hcop.symm.dvd_of_dvd_mul_right hdiv
    have := Nat.le_of_dvd (by omega) hdivx
    omega
  have hS1T1 : S1 + T1 = ((p : ℤ) - 1) * ((q : ℤ) - 1) := by
    have h1 : S1 = ∑ x ∈ Finset.Ico 1 p, ∑ y ∈ Finset.Ico 1 q, if y * p < x * q then (1 : ℤ) else 0 := by
      simp only [S1]
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.mem_Ico] at hx
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hfilt : (Finset.Ico 1 q).filter (fun y => y * p < x * q) = Finset.Ico 1 (x * q / p + 1) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_Ico]
        constructor
        · rintro ⟨⟨hy1, hyq⟩, hlt⟩
          refine ⟨hy1, ?_⟩
          have : y ≤ x * q / p := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
          omega
        · rintro ⟨hy1, hyle⟩
          have hy_le : y ≤ x * q / p := by omega
          have hmul : y * p ≤ x * q := (Nat.le_div_iff_mul_le (by omega)).mp hy_le
          have hyq : y < q := by
            have : x * q < p * q := Nat.mul_lt_mul_of_pos_right hx.2 (by omega)
            nlinarith
          have hne : x * q ≠ y * p := hdiag x (Finset.mem_Ico.mpr hx) y (Finset.mem_Ico.mpr ⟨hy1, hyq⟩)
          exact ⟨⟨hy1, hyq⟩, by omega⟩
      rw [hfilt, Nat.card_Ico, Nat.add_sub_cancel]
    have h2 : T1 = ∑ y ∈ Finset.Ico 1 q, ∑ x ∈ Finset.Ico 1 p, if x * q < y * p then (1 : ℤ) else 0 := by
      simp only [T1]
      apply Finset.sum_congr rfl
      intro y hy
      rw [Finset.mem_Ico] at hy
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hfilt : (Finset.Ico 1 p).filter (fun x => x * q < y * p) = Finset.Ico 1 (y * p / q + 1) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_Ico]
        constructor
        · rintro ⟨⟨hx1, hxp⟩, hlt⟩
          refine ⟨hx1, ?_⟩
          have : x ≤ y * p / q := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
          omega
        · rintro ⟨hx1, hxle⟩
          have hx_le : x ≤ y * p / q := by omega
          have hmul : x * q ≤ y * p := (Nat.le_div_iff_mul_le (by omega)).mp hx_le
          have hxp : x < p := by
            have : y * p < q * p := Nat.mul_lt_mul_of_pos_right hy.2 (by omega)
            nlinarith
          have hne : x * q ≠ y * p := hdiag x (Finset.mem_Ico.mpr ⟨hx1, hxp⟩) y (Finset.mem_Ico.mpr hy)
          exact ⟨⟨hx1, hxp⟩, by omega⟩
      rw [hfilt, Nat.card_Ico, Nat.add_sub_cancel]
    rw [h1, h2, Finset.sum_comm (s := Finset.Ico 1 q), ← Finset.sum_add_distrib]
    have htot : ∑ x ∈ Finset.Ico 1 p,
        ((∑ y ∈ Finset.Ico 1 q, if y * p < x * q then (1 : ℤ) else 0) +
         (∑ y ∈ Finset.Ico 1 q, if x * q < y * p then (1 : ℤ) else 0)) =
        ∑ _x ∈ Finset.Ico 1 p, ∑ _y ∈ Finset.Ico 1 q, (1 : ℤ) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro y hy
      have hne := hdiag x hx y hy
      split_ifs <;> omega
    rw [htot]
    simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
    have hp' : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
    have hq' : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
    rw [hp', hq']
  have hS2T3 : 2 * S2 + T3 + T1 = (p : ℤ) * ((p : ℤ) - 1) * ((q : ℤ) - 1) := by
    have h1 : 2 * S2 = ∑ x ∈ Finset.Ico 1 p, ∑ y ∈ Finset.Ico 1 q,
        if y * p < x * q then (2 * (x : ℤ)) else 0 := by
      simp only [S2, my_mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.mem_Ico] at hx
      rw [← Finset.sum_filter]
      have hfilt : (Finset.Ico 1 q).filter (fun y => y * p < x * q) = Finset.Ico 1 (x * q / p + 1) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_Ico]
        constructor
        · rintro ⟨⟨hy1, hyq⟩, hlt⟩
          refine ⟨hy1, ?_⟩
          have : y ≤ x * q / p := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
          omega
        · rintro ⟨hy1, hyle⟩
          have hy_le : y ≤ x * q / p := by omega
          have hmul : y * p ≤ x * q := (Nat.le_div_iff_mul_le (by omega)).mp hy_le
          have hyq : y < q := by
            have : x * q < p * q := Nat.mul_lt_mul_of_pos_right hx.2 (by omega)
            nlinarith
          have hne : x * q ≠ y * p := hdiag x (Finset.mem_Ico.mpr hx) y (Finset.mem_Ico.mpr ⟨hy1, hyq⟩)
          exact ⟨⟨hy1, hyq⟩, by omega⟩
      rw [hfilt, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.add_sub_cancel]
      ring
    have h2 : T3 + T1 = ∑ y ∈ Finset.Ico 1 q, ∑ x ∈ Finset.Ico 1 p,
        if x * q < y * p then (2 * (x : ℤ)) else 0 := by
      simp only [T3, T1, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro y hy
      rw [Finset.mem_Ico] at hy
      rw [← Finset.sum_filter]
      have hfilt : (Finset.Ico 1 p).filter (fun x => x * q < y * p) = Finset.Ico 1 (y * p / q + 1) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_Ico]
        constructor
        · rintro ⟨⟨hx1, hxp⟩, hlt⟩
          refine ⟨hx1, ?_⟩
          have : x ≤ y * p / q := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
          omega
        · rintro ⟨hx1, hxle⟩
          have hx_le : x ≤ y * p / q := by omega
          have hmul : x * q ≤ y * p := (Nat.le_div_iff_mul_le (by omega)).mp hx_le
          have hxp : x < p := by
            have : y * p < q * p := Nat.mul_lt_mul_of_pos_right hy.2 (by omega)
            nlinarith
          have hne : x * q ≠ y * p := hdiag x (Finset.mem_Ico.mpr ⟨hx1, hxp⟩) y (Finset.mem_Ico.mpr hy)
          exact ⟨⟨hx1, hxp⟩, by omega⟩
      rw [hfilt, ← my_mul_sum]
      have hsum := sum_Ico_id (y * p / q + 1) (Nat.succ_pos _)
      rw [Nat.cast_add, Nat.cast_one] at hsum
      nlinarith
    rw [add_assoc, h1, h2, Finset.sum_comm (s := Finset.Ico 1 q), ← Finset.sum_add_distrib]
    have htot : ∑ x ∈ Finset.Ico 1 p,
        ((∑ y ∈ Finset.Ico 1 q, if y * p < x * q then (2 * (x : ℤ)) else 0) +
         (∑ y ∈ Finset.Ico 1 q, if x * q < y * p then (2 * (x : ℤ)) else 0)) =
        ∑ x ∈ Finset.Ico 1 p, ∑ _y ∈ Finset.Ico 1 q, (2 * (x : ℤ)) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro y hy
      have hne := hdiag x hx y hy
      split_ifs <;> omega
    rw [htot]
    simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, ← my_mul_sum]
    have hq' : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
    rw [hq']
    have : 2 * ∑ x ∈ Finset.Ico 1 p, (x : ℤ) = (p : ℤ) * ((p : ℤ) - 1) := hsum_p1
    nlinarith
  have h2T1 : 2 * T1 = ((p : ℤ) - 1) * ((q : ℤ) - 1) := by
    have hsym : T1 = ∑ y ∈ Finset.Ico 1 q, (((q - y) * p / q : ℕ) : ℤ) := by
      dsimp only [T1]
      apply Finset.sum_bij (fun y _ => q - y)
      · intro y hy; rw [Finset.mem_Ico] at hy ⊢; omega
      · intro y1 hy1 y2 hy2 heq; rw [Finset.mem_Ico] at hy1 hy2; omega
      · intro y hy; rw [Finset.mem_Ico] at hy; exact ⟨q - y, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro y hy; rw [Finset.mem_Ico] at hy; congr 3; omega
    have hpair : ∀ y ∈ Finset.Ico 1 q,
        ((y * p / q : ℕ) : ℤ) + (((q - y) * p / q : ℕ) : ℤ) = (p : ℤ) - 1 := by
      intro y hy
      rw [Finset.mem_Ico] at hy
      have hndvd : ¬ (q ∣ y * p) := by
        intro hd
        have hd' : q ∣ y := hcop.dvd_of_dvd_mul_right hd
        exact absurd (Nat.le_of_dvd (by omega) hd') (by omega)
      have hmod_pos : 0 < y * p % q := Nat.pos_of_ne_zero (fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0))
      have hmod_lt : y * p % q < q := Nat.mod_lt _ (by omega)
      have h1 : y * p = q * (y * p / q) + y * p % q := (Nat.div_add_mod (y * p) q).symm
      have h2 : (q - y) * p = q * (p - 1 - y * p / q) + (q - y * p % q) := by
        have hsub : y * p < q * p := Nat.mul_lt_mul_of_pos_right hy.2 (by omega)
        have hdiv_lt : y * p / q < p := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by linarith)
        zify [hy.2.le, hdiv_lt.le, hmod_lt.le, hp, show y * p / q ≤ p - 1 by omega] at h1 ⊢
        nlinarith
      have hdiv2 : (q - y) * p / q = p - 1 - y * p / q := by
        rw [h2, Nat.mul_add_div (by omega : 0 < q),
          Nat.div_eq_of_lt (by omega : q - y * p % q < q), add_zero]
      have hdiv_le : y * p / q ≤ p - 1 := by
        have hsub : y * p < q * p := Nat.mul_lt_mul_of_pos_right hy.2 (by omega)
        have hdiv_lt : y * p / q < p := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by linarith)
        omega
      rw [hdiv2]; omega
    calc 2 * T1 = T1 + ∑ y ∈ Finset.Ico 1 q, (((q - y) * p / q : ℕ) : ℤ) := by
            conv_lhs => rw [two_mul]
            rw [← hsym]
      _ = ∑ y ∈ Finset.Ico 1 q, (((y * p / q : ℕ) : ℤ) + (((q - y) * p / q : ℕ) : ℤ)) := by
            dsimp only [T1]; rw [← Finset.sum_add_distrib]
      _ = ∑ _y ∈ Finset.Ico 1 q, ((p : ℤ) - 1) := Finset.sum_congr rfl hpair
      _ = ((p : ℤ) - 1) * ((q : ℤ) - 1) := by
            simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
            have hq' : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
            rw [hq']; ring
  calc 3 * (q : ℤ) ^ 2 * dedekindSumScaled q p + 3 * (p : ℤ) ^ 2 * dedekindSumScaled p q
      = (q : ℤ) ^ 2 * (3 * dedekindSumScaled q p) + (p : ℤ) ^ 2 * (3 * dedekindSumScaled p q) := by ring
    _ = (q : ℤ) ^ 2 * ((p : ℤ) * ((p : ℤ) - 1) * ((q : ℤ) * (p : ℤ) - 2 * (q : ℤ)) +
          6 * (p : ℤ) ^ 2 * S1 - 12 * (p : ℤ) * S2) +
        (p : ℤ) ^ 2 * ((q : ℤ) * ((q : ℤ) - 1) * ((p : ℤ) * (q : ℤ) - 2 * (p : ℤ)) +
          6 * (q : ℤ) ^ 2 * T1 - 12 * (q : ℤ) * T2) := by rw [hDqp, hDpq]
    _ = (q : ℤ) ^ 2 * (p : ℤ) * ((p : ℤ) - 1) * ((q : ℤ) * (p : ℤ) - 2 * (q : ℤ)) +
        (p : ℤ) ^ 2 * (q : ℤ) * ((q : ℤ) - 1) * ((p : ℤ) * (q : ℤ) - 2 * (p : ℤ)) +
        6 * (p : ℤ) ^ 2 * (q : ℤ) ^ 2 * (S1 + T1) -
        6 * (p : ℤ) * (q : ℤ) ^ 2 * (2 * S2 + T3 + T1) +
        (p : ℤ) * (6 * (q : ℤ) ^ 2 * T3) - 12 * (p : ℤ) ^ 2 * (q : ℤ) * T2 +
        3 * (p : ℤ) * (q : ℤ) ^ 2 * (2 * T1) := by ring
    _ = (q : ℤ) ^ 2 * (p : ℤ) * ((p : ℤ) - 1) * ((q : ℤ) * (p : ℤ) - 2 * (q : ℤ)) +
        (p : ℤ) ^ 2 * (q : ℤ) * ((q : ℤ) - 1) * ((p : ℤ) * (q : ℤ) - 2 * (p : ℤ)) +
        6 * (p : ℤ) ^ 2 * (q : ℤ) ^ 2 * (((p : ℤ) - 1) * ((q : ℤ) - 1)) -
        6 * (p : ℤ) * (q : ℤ) ^ 2 * ((p : ℤ) * ((p : ℤ) - 1) * ((q : ℤ) - 1)) +
        (p : ℤ) * (12 * (p : ℤ) * (q : ℤ) * T2 + (q : ℤ) * ((q : ℤ) - 1) * (2 * (q : ℤ) - 1) * (1 - (p : ℤ) ^ 2)) -
        12 * (p : ℤ) ^ 2 * (q : ℤ) * T2 +
        3 * (p : ℤ) * (q : ℤ) ^ 2 * (((p : ℤ) - 1) * ((q : ℤ) - 1)) := by rw [hS1T1, hS2T3, hT3, h2T1]
    _ = (p : ℤ) * (q : ℤ) * ((p : ℤ) ^ 2 + (q : ℤ) ^ 2 + 1 - 3 * (p : ℤ) * (q : ℤ)) := by ring

private lemma dedekind_dvd (p q : ℕ) (hp : 1 ≤ p) (_hq : 1 ≤ q) (_hcop : Nat.Coprime q p) :
    (p : ℤ) ∣ 3 * dedekindSumScaled q p := by
  let S1 : ℤ := ∑ x ∈ Finset.Ico 1 p, ((x * q / p : ℕ) : ℤ)
  let S2 : ℤ := ∑ x ∈ Finset.Ico 1 p, (x : ℤ) * ((x * q / p : ℕ) : ℤ)
  have hDqp : 3 * dedekindSumScaled q p =
      (p : ℤ) * ((p : ℤ) - 1) * ((q : ℤ) * (p : ℤ) - 2 * (q : ℤ)) +
      6 * (p : ℤ) ^ 2 * S1 - 12 * (p : ℤ) * S2 := dedekind_expand p q hp
  refine ⟨((p : ℤ) - 1) * ((q : ℤ) * (p : ℤ) - 2 * (q : ℤ)) +
      6 * (p : ℤ) * S1 - 12 * S2, ?_⟩
  linarith

private lemma dedekind_congr (p q1 q2 : ℕ) (h : (q1 : ZMod p) = (q2 : ZMod p)) :
    dedekindSumScaled q1 p = dedekindSumScaled q2 p := by
  unfold dedekindSumScaled
  apply Finset.sum_congr rfl
  intro b _
  have hmod : b * q1 % p = b * q2 % p := by
    by_cases hp0 : p = 0
    · subst hp0
      have hq : q1 = q2 := by simpa using h
      rw [hq]
    · haveI : NeZero p := ⟨hp0⟩
      have h1 : ((b * q1 % p : ℕ) : ZMod p) = ((b * q2 % p : ℕ) : ZMod p) := by
        rw [ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul, h]
      have hval := congrArg ZMod.val h1
      rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega)),
           ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega))] at hval
  rw [hmod]

private lemma dedekind_neg (p q1 q2 : ℕ) (hp : 2 ≤ p) (hcop : Nat.Coprime q1 p)
    (h : (q2 : ZMod p) = -(q1 : ZMod p)) :
    dedekindSumScaled q2 p = -dedekindSumScaled q1 p := by
  unfold dedekindSumScaled
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro b hb
  rw [Finset.mem_Ico] at hb
  haveI : NeZero p := ⟨by omega⟩
  have hpos : 0 < b * q1 % p := by
    by_contra h0
    have hdiv : p ∣ b * q1 := Nat.dvd_of_mod_eq_zero (by omega)
    have hdivb : p ∣ b := hcop.symm.dvd_of_dvd_mul_right hdiv
    have := Nat.le_of_dvd (by omega) hdivb
    omega
  have hmod : b * q2 % p = p - b * q1 % p := by
    have h1 : ((b * q2 % p : ℕ) : ZMod p) = ((p - b * q1 % p : ℕ) : ZMod p) := by
      rw [ZMod.natCast_mod, Nat.cast_mul, h, mul_neg, Nat.cast_sub (Nat.mod_lt _ (by omega)).le,
          ZMod.natCast_self, zero_sub, ZMod.natCast_mod, Nat.cast_mul]
    have hval := congrArg ZMod.val h1
    rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega)),
         ZMod.val_natCast_of_lt (by omega)] at hval
  rw [hmod]
  have hsub : ((p - b * q1 % p : ℕ) : ℤ) = (p : ℤ) - ((b * q1 % p : ℕ) : ℤ) := by
    have := (Nat.mod_lt (b * q1) (by omega : 0 < p)).le
    omega
  rw [hsub]
  ring

private lemma dedekind_inv (p q1 q2 : ℕ) (hp : 2 ≤ p) (hcop1 : Nat.Coprime q1 p)
    (h : (q1 : ZMod p) * (q2 : ZMod p) = 1) :
    dedekindSumScaled q2 p = dedekindSumScaled q1 p := by
  unfold dedekindSumScaled
  symm
  apply Finset.sum_bij (fun b _ => b * q1 % p)
  · intro b hb
    rw [Finset.mem_Ico] at hb ⊢
    refine ⟨?_, Nat.mod_lt _ (by omega)⟩
    by_contra h0
    have hdiv : p ∣ b * q1 := Nat.dvd_of_mod_eq_zero (by omega)
    have hdivb : p ∣ b := hcop1.symm.dvd_of_dvd_mul_right hdiv
    have := Nat.le_of_dvd (by omega) hdivb
    omega
  · intro b1 hb1 b2 hb2 heq
    rw [Finset.mem_Ico] at hb1 hb2
    haveI : NeZero p := ⟨by omega⟩
    have h1 : (b1 : ZMod p) * (q1 : ZMod p) = (b2 : ZMod p) * (q1 : ZMod p) := by
      have hm1 : ((b1 * q1 % p : ℕ) : ZMod p) = (b1 : ZMod p) * (q1 : ZMod p) := by
        rw [ZMod.natCast_mod, Nat.cast_mul]
      have hm2 : ((b2 * q1 % p : ℕ) : ZMod p) = (b2 : ZMod p) * (q1 : ZMod p) := by
        rw [ZMod.natCast_mod, Nat.cast_mul]
      rw [← hm1, ← hm2, heq]
    have h2 : (b1 : ZMod p) = (b2 : ZMod p) := by
      calc (b1 : ZMod p) = (b1 : ZMod p) * ((q1 : ZMod p) * (q2 : ZMod p)) := by rw [h, mul_one]
        _ = ((b1 : ZMod p) * (q1 : ZMod p)) * (q2 : ZMod p) := by ring
        _ = ((b2 : ZMod p) * (q1 : ZMod p)) * (q2 : ZMod p) := by rw [h1]
        _ = (b2 : ZMod p) * ((q1 : ZMod p) * (q2 : ZMod p)) := by ring
        _ = (b2 : ZMod p) := by rw [h, mul_one]
    have hval := congrArg ZMod.val h2
    rwa [ZMod.val_natCast_of_lt hb1.2, ZMod.val_natCast_of_lt hb2.2] at hval
  · intro c hc
    rw [Finset.mem_Ico] at hc
    haveI : NeZero p := ⟨by omega⟩
    let b := c * q2 % p
    have hb_lt : b < p := Nat.mod_lt _ (by omega)
    have hb_mul : (b : ZMod p) * (q1 : ZMod p) = (c : ZMod p) := by
      simp only [b, ZMod.natCast_mod, Nat.cast_mul]
      calc (c : ZMod p) * (q2 : ZMod p) * (q1 : ZMod p)
          = (c : ZMod p) * ((q1 : ZMod p) * (q2 : ZMod p)) := by ring
        _ = (c : ZMod p) := by rw [h, mul_one]
    have hb_pos : 1 ≤ b := by
      by_contra h0
      have hb0 : b = 0 := by omega
      rw [hb0, Nat.cast_zero, zero_mul] at hb_mul
      have := congrArg ZMod.val hb_mul
      rw [ZMod.val_zero, ZMod.val_natCast_of_lt hc.2] at this
      omega
    refine ⟨b, Finset.mem_Ico.mpr ⟨hb_pos, hb_lt⟩, ?_⟩
    have h1 : ((b * q1 % p : ℕ) : ZMod p) = (c : ZMod p) := by
      rw [ZMod.natCast_mod, Nat.cast_mul, hb_mul]
    have hval := congrArg ZMod.val h1
    rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega)), ZMod.val_natCast_of_lt hc.2] at hval
  · intro b hb
    rw [Finset.mem_Ico] at hb
    haveI : NeZero p := ⟨by omega⟩
    have hback : (b * q1 % p) * q2 % p = b := by
      have h1 : (((b * q1 % p) * q2 % p : ℕ) : ZMod p) = (b : ZMod p) := by
        rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul]
        calc (b : ZMod p) * (q1 : ZMod p) * (q2 : ZMod p)
            = (b : ZMod p) * ((q1 : ZMod p) * (q2 : ZMod p)) := by ring
          _ = (b : ZMod p) := by rw [h, mul_one]
      have hval := congrArg ZMod.val h1
      rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega)), ZMod.val_natCast_of_lt hb.2] at hval
    rw [hback]
    ring

private lemma dedekind_eq_zero_iff (p q : ℕ) (hp : 2 ≤ p) (hq : 1 ≤ q) (hcop : Nat.Coprime q p) :
    dedekindSumScaled q p = 0 ↔ (q : ZMod p) ^ 2 = -1 := by
  constructor
  · intro h0
    have hrec := dedekind_reciprocity p q (by omega) hq hcop
    rw [h0, mul_zero, zero_add] at hrec
    have hdvd_q : (q : ℤ) ∣ 3 * dedekindSumScaled p q := dedekind_dvd q p hq (by omega) hcop.symm
    obtain ⟨m, hm⟩ := hdvd_q
    have h1 : (p : ℤ) * ((p : ℤ) * m) = (p : ℤ) * ((p : ℤ) ^ 2 + (q : ℤ) ^ 2 + 1 - 3 * (p : ℤ) * (q : ℤ)) := by
      have : (q : ℤ) * (3 * (p : ℤ) ^ 2 * dedekindSumScaled p q) =
          (q : ℤ) * ((p : ℤ) * (q : ℤ) * ((p : ℤ) ^ 2 + (q : ℤ) ^ 2 + 1 - 3 * (p : ℤ) * (q : ℤ))) := by
        rw [hrec]
      have h2 : (p : ℤ) ^ 2 * (q : ℤ) * m =
          (p : ℤ) * (q : ℤ) * ((p : ℤ) ^ 2 + (q : ℤ) ^ 2 + 1 - 3 * (p : ℤ) * (q : ℤ)) := by
        have : 3 * (p : ℤ) ^ 2 * dedekindSumScaled p q = (p : ℤ) ^ 2 * (3 * dedekindSumScaled p q) := by ring
        rw [this, hm] at hrec
        linarith
      have hq0 : (q : ℤ) ≠ 0 := by omega
      have h3 : (q : ℤ) * ((p : ℤ) * ((p : ℤ) * m)) =
          (q : ℤ) * ((p : ℤ) * ((p : ℤ) ^ 2 + (q : ℤ) ^ 2 + 1 - 3 * (p : ℤ) * (q : ℤ))) := by linarith
      exact mul_left_cancel₀ hq0 h3
    have hp0 : (p : ℤ) ≠ 0 := by omega
    have h2 : (p : ℤ) * m = (p : ℤ) ^ 2 + (q : ℤ) ^ 2 + 1 - 3 * (p : ℤ) * (q : ℤ) :=
      mul_left_cancel₀ hp0 h1
    have hdvd_p : (p : ℤ) ∣ (q : ℤ) ^ 2 + 1 := ⟨m - (p : ℤ) + 3 * (q : ℤ), by linarith⟩
    have hz : (((q : ℤ) ^ 2 + 1 : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd_p
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  · intro hsq
    have hneg : dedekindSumScaled q p = -dedekindSumScaled q p := by
      haveI : NeZero p := ⟨by omega⟩
      let q' := (-(q : ZMod p)).val
      have hq' : (q' : ZMod p) = -(q : ZMod p) := ZMod.natCast_zmod_val _
      have hinv : (q : ZMod p) * (q' : ZMod p) = 1 := by
        rw [hq', mul_neg, ← sq, hsq, neg_neg]
      have h1 := dedekind_neg p q q' hp hcop hq'
      have h2 := dedekind_inv p q q' hp hcop hinv
      linarith
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_468409.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: Homeomorphic + equal Dedekind sum ↔ orientation-preserving homeomorphic
    intro p q1 q2 hp hcop1 hcop2
    have hq1 : 1 ≤ q1 := by
      by_contra h0
      have : q1 = 0 := by omega
      subst this; simp at hcop1; omega
    have hq2 : 1 ≤ q2 := by
      by_contra h0
      have : q2 = 0 := by omega
      subst this; simp at hcop2; omega
    constructor
    · rintro ⟨hhomeo, hded⟩
      rcases hhomeo with h | h | h | h
      · exact Or.inl h
      · have hneg := dedekind_neg p q1 q2 hp hcop1 h
        have h0 : dedekindSumScaled q1 p = 0 := by linarith
        have hsq := (dedekind_eq_zero_iff p q1 hp hq1 hcop1).mp h0
        right
        rw [h, mul_neg, ← sq, hsq, neg_neg]
      · exact Or.inr h
      · haveI : NeZero p := ⟨by omega⟩
        let q3 := (-(q2 : ZMod p)).val
        have hq3 : (q3 : ZMod p) = -(q2 : ZMod p) := ZMod.natCast_zmod_val _
        have hinv : (q1 : ZMod p) * (q3 : ZMod p) = 1 := by
          rw [hq3, mul_neg, h, neg_neg]
        have h1 := dedekind_inv p q1 q3 hp hcop1 hinv
        have h2 := dedekind_neg p q2 q3 hp hcop2 hq3
        have h0 : dedekindSumScaled q1 p = 0 := by linarith
        have hsq := (dedekind_eq_zero_iff p q1 hp hq1 hcop1).mp h0
        left
        have hmul : (q1 : ZMod p) * (q2 : ZMod p) = (q1 : ZMod p) * (q1 : ZMod p) := by
          rw [h, ← sq, hsq]
        let u := ZMod.unitOfCoprime q1 hcop1
        have hu : (u : ZMod p) = (q1 : ZMod p) := ZMod.coe_unitOfCoprime q1 hcop1
        rw [← hu] at hmul
        exact u.isUnit.mul_left_cancel hmul
    · intro horient
      rcases horient with h | h
      · exact ⟨Or.inl h, dedekind_congr p q1 q2 h.symm⟩
      · exact ⟨Or.inr (Or.inr (Or.inl h)), (dedekind_inv p q1 q2 hp hcop1 h).symm⟩
  · -- Part 2: Dedekind reciprocity, divisibility, and vanishing criterion
    intro p q hp hq hcop
    exact ⟨dedekind_reciprocity p q hp hq hcop, dedekind_dvd p q hp hq hcop,
      fun hp2 => dedekind_eq_zero_iff p q hp2 hq hcop⟩
  · -- Part 3: When -1 is not a square mod p, homeo + orient-homotopy → orient-homeo
    intro p q1 q2 hnosq hhomeo ⟨u, hu⟩
    rcases hhomeo with h | h | h | h
    · exact Or.inl h
    · exfalso
      apply hnosq
      refine ⟨(u : ZMod p) * (q1⁻¹ : (ZMod p)ˣ), ?_⟩
      have h1 : (q1 : ZMod p) * (q2 : ZMod p) = -((q1 : ZMod p) ^ 2) := by rw [h]; ring
      rw [h1] at hu
      calc ((u : ZMod p) * (q1⁻¹ : (ZMod p)ˣ)) ^ 2
          = (u : ZMod p) ^ 2 * ((q1⁻¹ : (ZMod p)ˣ) : ZMod p) ^ 2 := by ring
        _ = -((q1 : ZMod p) ^ 2) * ((q1⁻¹ : (ZMod p)ˣ) : ZMod p) ^ 2 := by rw [← hu]
        _ = -(((q1 : ZMod p) * (q1⁻¹ : (ZMod p)ˣ)) ^ 2) := by ring
        _ = -1 := by simp
    · exact Or.inr h
    · exfalso
      apply hnosq
      exact ⟨u, by rw [← hu, h]⟩
  · -- Part 4: Separation of L(p, 1) and L(p, p - 1) for p ≥ 5 when -1 is a square mod p
    intro p hp ⟨u, hu⟩
    haveI : NeZero p := ⟨by omega⟩
    have hpm1 : ((p - 1 : ℕ) : ZMod p) = -1 := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, Nat.cast_one]
    have hD1 : 0 < dedekindSumScaled 1 p := by
      have h3 := dedekind_reciprocity p 1 (by omega) le_rfl (Nat.coprime_one_left p)
      have hD11 : dedekindSumScaled p 1 = 0 := by simp [dedekindSumScaled]
      rw [hD11, mul_zero, add_zero] at h3
      have hp5 : (5 : ℤ) ≤ (p : ℤ) := by omega
      simp only [Nat.cast_one, one_pow, mul_one] at h3
      have hquad : (0 : ℤ) < (p : ℤ) ^ 2 + 1 + 1 - 3 * (p : ℤ) := by nlinarith
      nlinarith
    have hDm1 : dedekindSumScaled (p - 1) p = -dedekindSumScaled 1 p :=
      dedekind_neg p 1 (p - 1) (by omega) (Nat.coprime_one_left p) (by simpa using hpm1)
    refine ⟨?_, ?_, ?_, by linarith, hD1⟩
    · exact Or.inr (Or.inl hpm1)
    · exact ⟨u, by rw [one_mul, hpm1, hu]⟩
    · rintro (h | h)
      · rw [hpm1] at h
        have h2 : (2 : ZMod p) = 0 := by
          have h0 : (-1 : ZMod p) + 1 = 1 + 1 := congrArg (· + 1) h
          rw [neg_add_cancel, one_add_one_eq_two] at h0
          exact h0.symm
        have hval := congrArg ZMod.val h2
        rw [ZMod.val_zero] at hval
        have h2lt : 2 < p := by omega
        have : (2 : ZMod p).val = 2 := by
          rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_num, ZMod.val_natCast_of_lt h2lt]
        omega
      · rw [one_mul, hpm1] at h
        have h2 : (2 : ZMod p) = 0 := by
          have h0 : (-1 : ZMod p) + 1 = 1 + 1 := congrArg (· + 1) h
          rw [neg_add_cancel, one_add_one_eq_two] at h0
          exact h0.symm
        have hval := congrArg ZMod.val h2
        rw [ZMod.val_zero] at hval
        have h2lt : 2 < p := by omega
        have : (2 : ZMod p).val = 2 := by
          rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_num, ZMod.val_natCast_of_lt h2lt]
        omega
