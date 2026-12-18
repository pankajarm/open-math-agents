import OMAStatements.S_mo_282761

namespace OMA.S_mo_282761

private lemma coeff_UpOp {R : Type*} [CommRing R] (p : ℕ) (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (UpOp p f) = PowerSeries.coeff (p * n) f := by
  simp [UpOp]

private lemma coeff_VpOp {R : Type*} [CommRing R] (p : ℕ) (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (VpOp p f) = if p ∣ n then PowerSeries.coeff (n / p) f else 0 := by
  simp [VpOp]

private lemma UpOp_add {R : Type*} [CommRing R] (p : ℕ) (f g : PowerSeries R) :
    UpOp p (f + g) = UpOp p f + UpOp p g := by
  ext n
  simp [coeff_UpOp]

private lemma UpOp_sub {R : Type*} [CommRing R] (p : ℕ) (f g : PowerSeries R) :
    UpOp p (f - g) = UpOp p f - UpOp p g := by
  ext n
  simp [coeff_UpOp]

private lemma UpOp_C_mul {R : Type*} [CommRing R] (p : ℕ) (c : R) (f : PowerSeries R) :
    UpOp p (PowerSeries.C c * f) = PowerSeries.C c * UpOp p f := by
  ext n
  simp [coeff_UpOp, PowerSeries.coeff_C_mul]

private lemma UpOp_VpOp {R : Type*} [CommRing R] {p : ℕ} (hp : 0 < p) (g : PowerSeries R) :
    UpOp p (VpOp p g) = g := by
  ext n
  simp [coeff_UpOp, coeff_VpOp, Nat.mul_div_cancel_left n hp]

private lemma UpOp_VpOp_mul {R : Type*} [CommRing R] {p : ℕ} (hp : 0 < p)
    (f g : PowerSeries R) :
    UpOp p (VpOp p g * f) = g * UpOp p f := by
  ext n
  rw [coeff_UpOp, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  rw [← Finset.sum_filter_of_ne (p := fun x => p ∣ x.1)]
  · symm
    refine Finset.sum_bij (fun x _ => (p * x.1, p * x.2)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hx ⊢
      exact ⟨by rw [← Nat.mul_add, hx], dvd_mul_right p x.1⟩
    · intro x _ y _ hxy
      simp only [Prod.mk.injEq] at hxy
      exact Prod.ext (Nat.eq_of_mul_eq_mul_left hp hxy.1) (Nat.eq_of_mul_eq_mul_left hp hxy.2)
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hx
      rcases hx.2 with ⟨a, ha⟩
      have hb : p ∣ x.2 := by
        have h1 : x.2 = p * n - p * a := by omega
        rw [h1, ← Nat.mul_sub_left_distrib]
        exact dvd_mul_right p _
      rcases hb with ⟨b, hb⟩
      refine ⟨(a, b), ?_, Prod.ext ha.symm hb.symm⟩
      simp only [Finset.mem_antidiagonal]
      have : p * (a + b) = p * n := by linarith
      exact Nat.eq_of_mul_eq_mul_left hp this
    · intro x _
      simp [coeff_VpOp, coeff_UpOp, Nat.mul_div_cancel_left _ hp]
  · intro x _ hx
    simp only [coeff_VpOp] at hx
    by_contra h
    simp [h] at hx

private lemma coeff_X_mul_deriv {R : Type*} [CommRing R] (h : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X * PowerSeries.derivative R h) =
      (n : R) * PowerSeries.coeff n h := by
  cases n with
  | zero =>
    simp [PowerSeries.coeff_zero_X_mul]
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    push_cast
    ring

private lemma UpOp_X_mul_deriv {R : Type*} [CommRing R] (p : ℕ) (h : PowerSeries R) :
    UpOp p (PowerSeries.X * PowerSeries.derivative R h) =
      PowerSeries.C (p : R) * (PowerSeries.X * PowerSeries.derivative R (UpOp p h)) := by
  ext n
  rw [coeff_UpOp, coeff_X_mul_deriv, PowerSeries.coeff_C_mul, coeff_X_mul_deriv, coeff_UpOp]
  push_cast
  ring

private lemma coeff_pow_eq_zero_of_le {R : Type*} [CommRing R] {h : PowerSeries R} {n : ℕ}
    (hh : ∀ k ≤ n, PowerSeries.coeff k h = 0) :
    ∀ m ≥ 1, ∀ k ≤ n, PowerSeries.coeff k (h ^ m) = 0 := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    intro k hk
    by_cases hm0 : m = 0
    · subst hm0
      simpa using hh k hk
    · rw [pow_succ, PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [Finset.mem_antidiagonal] at hx
      have hxk : x.2 ≤ n := by omega
      rw [hh x.2 hxk, mul_zero]

private lemma natCast_eq_zero_ps (p : ℕ) : (p : PowerSeries (ZMod p)) = 0 := by
  rw [← map_natCast PowerSeries.C, ZMod.natCast_self, map_zero]

private lemma add_pow_prime_of_char {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime)
    (hchar : (p : R) = 0) (a b : R) :
    (a + b) ^ p = a ^ p + b ^ p := by
  rw [add_pow, Finset.sum_range_succ]
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
  have hmid : ∑ k ∈ Finset.range (p - 1),
      a ^ (k + 1) * b ^ (p - (k + 1)) * ↑(p.choose (k + 1)) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk1 : k + 1 ≠ 0 := Nat.succ_ne_zero k
    have hk2 : k + 1 < p := by
      have := Finset.mem_range.mp hk
      omega
    have hdvd : p ∣ p.choose (k + 1) := by
      have hmul : p * (p - 1).choose k = p.choose (k + 1) * (k + 1) := by
        have h1 := Nat.add_one_mul_choose_eq (p - 1) k
        rwa [Nat.sub_add_cancel hp.one_le] at h1
      have hcop : Nat.Coprime p (k + 1) :=
        hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos k) hk2)
      exact hcop.dvd_of_dvd_mul_right ⟨(p - 1).choose k, hmul.symm⟩
    rcases hdvd with ⟨m, hm⟩
    rw [hm, Nat.cast_mul, hchar, zero_mul, mul_zero]
  have hhead : ∑ k ∈ Finset.range p, a ^ k * b ^ (p - k) * ↑(p.choose k) = b ^ p := by
    conv_lhs => rw [← hp1, Finset.sum_range_succ']
    simp only [hp1, pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      hmid, zero_add]
  rw [hhead]
  simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, add_comm]

private lemma zmod_pow_prime {p : ℕ} (hp : p.Prime) (a : ZMod p) : a ^ p = a := by
  have hnat : ∀ n : ℕ, (n : ZMod p) ^ p = (n : ZMod p) := by
    intro n
    induction n with
    | zero => simp [zero_pow hp.ne_zero]
    | succ n ih =>
      rw [Nat.cast_succ, add_pow_prime_of_char hp (ZMod.natCast_self p), ih, one_pow]
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val a]
  exact hnat a.val

private lemma sum_pow_prime_ps {ι : Type*} {p : ℕ} (hp : p.Prime) (s : Finset ι)
    (f : ι → PowerSeries (ZMod p)) :
    (∑ i ∈ s, f i) ^ p = ∑ i ∈ s, f i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_pow hp.ne_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, add_pow_prime_of_char hp (natCast_eq_zero_ps p), ih,
      Finset.sum_insert ha]

private lemma VpOp_eq_pow_zmod (p : ℕ) [Fact p.Prime] (g : PowerSeries (ZMod p)) :
    VpOp p g = g ^ p := by
  have hp : p.Prime := Fact.out
  ext n
  let P : PowerSeries (ZMod p) :=
    ∑ k ∈ Finset.range (n + 1), PowerSeries.C (PowerSeries.coeff k g) * PowerSeries.X ^ k
  have hP_coeff : ∀ k ≤ n, PowerSeries.coeff k P = PowerSeries.coeff k g := by
    intro k hk
    simp only [P, map_sum, PowerSeries.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · intro hk'
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hk'
  have hdiff : ∀ k ≤ n, PowerSeries.coeff k (g - P) = 0 := by
    intro k hk
    simp [hP_coeff k hk]
  have hgp : g ^ p = P ^ p + (g - P) ^ p := by
    have h1 : g = P + (g - P) := by ring
    conv_lhs => rw [h1]
    exact add_pow_prime_of_char hp (natCast_eq_zero_ps p) P (g - P)
  have hdiffp : PowerSeries.coeff n ((g - P) ^ p) = 0 :=
    coeff_pow_eq_zero_of_le hdiff p hp.one_le n le_rfl
  rw [hgp, map_add, hdiffp, add_zero]
  have hPp : P ^ p = ∑ k ∈ Finset.range (n + 1),
      PowerSeries.C (PowerSeries.coeff k g) * PowerSeries.X ^ (p * k) := by
    dsimp only [P]
    rw [sum_pow_prime_ps hp]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow, ← map_pow, zmod_pow_prime hp, ← pow_mul, mul_comm k p]
  rw [hPp, map_sum, coeff_VpOp]
  by_cases hdvd : p ∣ n
  · rw [if_pos hdvd]
    have hlt : n / p < n + 1 := Nat.lt_succ_of_le (Nat.div_le_self n p)
    rw [Finset.sum_eq_single (n / p)]
    · rw [PowerSeries.coeff_C_mul_X_pow, if_pos (Nat.mul_div_cancel' hdvd).symm]
    · intro k _ hk
      rw [PowerSeries.coeff_C_mul_X_pow, if_neg]
      intro heq
      apply hk
      have := congrArg (· / p) heq
      simpa [Nat.mul_div_cancel_left _ hp.pos] using this.symm
    · intro hmem
      exact absurd (Finset.mem_range.mpr hlt) hmem
  · rw [if_neg hdvd]
    symm
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [PowerSeries.coeff_C_mul_X_pow, if_neg]
    intro heq
    exact hdvd ⟨k, heq⟩

private lemma map_UpOp_zmod (p : ℕ) (f : PowerSeries ℤ) :
    PowerSeries.map (Int.castRingHom (ZMod p)) (UpOp p f) =
      UpOp p (PowerSeries.map (Int.castRingHom (ZMod p)) f) := by
  ext n
  simp [coeff_UpOp, PowerSeries.coeff_map]

private lemma map_HeckeTp_zmod (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 2 ≤ k) (f : PowerSeries ℤ) :
    PowerSeries.map (Int.castRingHom (ZMod p)) (HeckeTp p k f) =
      UpOp p (PowerSeries.map (Int.castRingHom (ZMod p)) f) := by
  have hk1 : k - 1 ≠ 0 := by omega
  simp only [HeckeTp, map_add, map_mul, map_pow, map_natCast, natCast_eq_zero_ps, zero_pow hk1,
    zero_mul, add_zero]
  exact map_UpOp_zmod p f

end OMA.S_mo_282761

open OMA.S_mo_282761 in
theorem OMA.solution : type_of% @OMA.S_mo_282761.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p _
    have hp : p.Prime := Fact.out
    have hVp : ∀ g : PowerSeries (ZMod p), VpOp p g = g ^ p := VpOp_eq_pow_zmod p
    have hProj : ∀ f g : PowerSeries (ZMod p), UpOp p (g ^ p * f) = g * UpOp p f := by
      intro f g
      rw [← hVp g]
      exact UpOp_VpOp_mul hp.pos f g
    have hDeriv : ∀ h : PowerSeries (ZMod p),
        UpOp p (PowerSeries.X * PowerSeries.derivative (ZMod p) h) = 0 := by
      intro h
      rw [UpOp_X_mul_deriv]
      simp
    have hDecomp : ∀ f : PowerSeries (ZMod p), ∃ h : PowerSeries (ZMod p),
        f = (UpOp p f) ^ p + PowerSeries.X * PowerSeries.derivative (ZMod p) h := by
      intro f
      refine ⟨PowerSeries.mk fun n =>
        if p ∣ n then 0 else ((Nat.gcdA n p : ℤ) : ZMod p) * PowerSeries.coeff n f, ?_⟩
      ext n
      rw [← hVp (UpOp p f), map_add, coeff_VpOp, coeff_X_mul_deriv, PowerSeries.coeff_mk]
      by_cases hdvd : p ∣ n
      · rw [if_pos hdvd, if_pos hdvd, coeff_UpOp, Nat.mul_div_cancel' hdvd, mul_zero, add_zero]
      · rw [if_neg hdvd, if_neg hdvd, zero_add]
        have hcop : Nat.Coprime n p := (hp.coprime_iff_not_dvd.mpr hdvd).symm
        have hbez : ((Nat.gcd n p : ℕ) : ℤ) = (n : ℤ) * Nat.gcdA n p + (p : ℤ) * Nat.gcdB n p :=
          Nat.gcd_eq_gcd_ab n p
        rw [hcop.gcd_eq_one] at hbez
        have hbez' := congrArg (Int.cast : ℤ → ZMod p) hbez
        simp only [Nat.cast_one, Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast,
          ZMod.natCast_self, zero_mul, add_zero] at hbez'
        rw [← mul_assoc, ← hbez', one_mul]
    refine ⟨hVp, hProj, hDeriv, hDecomp, ?_⟩
    intro Ψ hadd hpow hzero f
    rcases hDecomp f with ⟨h, hf⟩
    conv_lhs => rw [hf]
    rw [hadd, hpow, hzero, add_zero]
  · intro p _
    have hp : p.Prime := Fact.out
    refine ⟨map_UpOp_zmod p, ?_, ?_, ?_⟩
    · intro R _ f g
      exact ⟨UpOp_VpOp_mul hp.pos f g, UpOp_VpOp hp.pos g⟩
    · intro R _ h
      exact UpOp_X_mul_deriv p h
    · refine ⟨map_HeckeTp_zmod p 2 le_rfl, ?_⟩
      intro heq
      have hcp := congrArg (PowerSeries.coeff p) heq
      simp only [HeckeTp, map_add, PowerSeries.coeff_C_mul, coeff_VpOp, dvd_refl, ite_true,
        Nat.div_self hp.pos, PowerSeries.coeff_one_X, mul_one, show 2 - 1 = 1 from rfl,
        pow_one] at hcp
      have hp0 : (p : ℤ) = 0 := by linarith
      exact hp.ne_zero (Int.ofNat_eq_zero.mp hp0)
  · intro p _ k hk
    have hp : p.Prime := Fact.out
    refine ⟨map_HeckeTp_zmod p k hk, ?_, ?_⟩
    · intro R _ a_p f hEig
      have hEig' : UpOp p f + PowerSeries.C ((p : R) ^ (k - 1)) * VpOp p f =
          PowerSeries.C a_p * f := hEig
      refine ⟨?_, ?_, ?_⟩
      · have h1 := congrArg (UpOp p) hEig'
        rw [UpOp_add, UpOp_C_mul, UpOp_C_mul, UpOp_VpOp hp.pos] at h1
        rw [← h1]
        ring
      · rw [UpOp_VpOp hp.pos]
        rw [← hEig']
        ring
      · intro α β hsum hprod
        rw [UpOp_sub, UpOp_C_mul, UpOp_VpOp hp.pos]
        have hUp : UpOp p f =
            PowerSeries.C a_p * f - PowerSeries.C ((p : R) ^ (k - 1)) * VpOp p f := by
          rw [← hEig']
          ring
        rw [hUp, ← hsum, ← hprod, map_add, map_mul]
        ring
    · intro a_p f hEig
      have h1 := congrArg (PowerSeries.map (Int.castRingHom (ZMod p))) hEig
      rw [map_HeckeTp_zmod p k hk f, map_mul, PowerSeries.map_C] at h1
      simpa using h1
