import OMAStatements.S_mo_428113_c2

open OMA.S_mo_428113_c2
open Finset PowerSeries

namespace ExtremalShells

variable {k : ℕ} {L : TypeII k}

private lemma constantTerm (L : TypeII k) : shell L 0 = 1 := by
  apply Nat.card_eq_one_iff_unique.mpr
  have h (x : {v : Vec k // normSq L.G v = 2 * ((0 : ℕ) : ℤ)}) : x.val = 0 := by
    by_contra hn
    have hx := L.positive _ hn
    rw [x.property] at hx
    norm_num at hx
  exact ⟨⟨fun x y => Subtype.ext ((h x).trans (h y).symm)⟩, ⟨⟨0, by simp [normSq]⟩⟩⟩

private lemma gap (hl : Extremal L) {n : ℕ} (hn : 0 < n) (hnk : n ≤ k) :
    shell L n = 0 := by
  have : IsEmpty {v : Vec k // normSq L.G v = 2 * (n : ℤ)} := by
    constructor
    rintro ⟨v, hv⟩
    by_cases h : v = 0
    · subst v
      simp [normSq] at hv
      omega
    · have := hl _ h
      omega
  simp [shell]

private lemma lowerTriangular (k i n : ℕ) (h : n < i) : basisCoeff k i n = 0 := by
  rw [basisCoeff, coeff_X_pow_mul', if_neg h.not_ge]

private lemma diagonal (k i : ℕ) : basisCoeff k i i = 1 := by
  have ha : constantCoeff E4 = 1 := by simp [E4]
  have hb : constantCoeff deltaTail = 1 := by simp [deltaTail]
  rw [basisCoeff, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
    coeff_zero_eq_constantCoeff, map_mul, map_pow, map_pow, ha, hb, one_pow, one_pow, one_mul]

-- The first k+1 coefficients detect divisibility of the entire weight space.
private lemma propagate (c : ℕ → ℤ) (M : ℤ)
    (h : ∀ i, i ≤ k → M ∣ expansion k c i) :
    ∀ n, M ∣ expansion k c n := by
  have hcoeff (i : ℕ) (hi : i ≤ k) : M ∣ c i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      have hm : i ∈ range (k+1) := mem_range.mpr (by omega)
      have hs : M ∣ ∑ j ∈ (range (k+1)).erase i, c j * basisCoeff k j i := by
        apply Finset.dvd_sum
        intro j hj
        rcases lt_or_gt_of_ne (mem_erase.mp hj).1 with hji | hij
        · exact dvd_mul_of_dvd_left (ih j hji (hji.le.trans hi)) _
        · rw [lowerTriangular _ _ _ hij, mul_zero]
          exact dvd_zero M
      have total := h i hi
      rw [expansion, ← Finset.sum_erase_add _ _ hm, diagonal, mul_one] at total
      exact (dvd_add_right hs).mp total
  intro n
  apply Finset.dvd_sum
  intro i hi
  exact dvd_mul_of_dvd_left (hcoeff i (Nat.le_of_lt_succ (mem_range.mp hi))) _

private lemma shellDivisible (eis : EisensteinModularity) (hk : 0 < k)
    (hl : Extremal L) (a : ℕ → ℤ) (ha : ∀ n, expansion k a n = (shell L n : ℤ))
    (n : ℕ) : 0 < n → jOrder k ∣ shell L n := by
  intro hn
  obtain ⟨b, hb⟩ := eis k hk
  let N := (bernoulliRatio k).num
  let M := (jOrder k : ℤ)
  let c := fun i => N * a i - b i
  have eq (m : ℕ) : expansion k c m = N * shell L m - expansion k b m := by
    rw [← ha m]
    simp only [c, expansion, sub_mul, mul_assoc, Finset.mul_sum, Finset.sum_sub_distrib]
  have head (m : ℕ) (hm : m ≤ k) : M ∣ expansion k c m := by
    rw [eq, hb]
    rcases Nat.eq_zero_or_pos m with rfl | hp
    · simp [constantTerm, N]
    · rw [gap hl hp hm, Nat.cast_zero, mul_zero, zero_sub, if_neg hp.ne', neg_mul, neg_neg]
      exact dvd_mul_right _ _
  have h := propagate c M head n
  rw [eq, hb, if_neg hn.ne'] at h
  have h' : M ∣ N * (shell L n : ℤ) :=
    (dvd_sub_left (show M ∣ -(jOrder k : ℤ) * divisorSum (12*k - 1) n from
      dvd_mul_of_dvd_left (dvd_neg.mpr (dvd_refl _)) _)).mp h
  have H : jOrder k ∣ N.natAbs * shell L n := by
    have e := Int.natCast_dvd.mp h'
    rwa [Int.natAbs_mul, Int.natAbs_natCast] at e
  exact (bernoulliRatio k).reduced.symm.dvd_of_dvd_mul_left H

-- A common prime-power divisor forces a weight congruence at every p-unit.
private lemma weightCondition (scale : IntegralScaling) (hk : 0 < k)
    (a : ℕ → ℤ) (ha : ∀ n, expansion k a n = (shell L n : ℤ))
    {p r : ℕ} (hp : p.Prime) (hd : ∀ n, 0 < n → p^r ∣ shell L n) :
    ∀ u : ℤ, ¬ (p : ℤ) ∣ u → (p : ℤ)^r ∣ u^(12*k) - 1 := by
  let c : ℕ → ℕ → ℤ := fun j => if j = 0 then fun _ => -1 else a
  have e0 (n : ℕ) : expansion 0 (c 0) n = if n = 0 then -1 else 0 := by
    simp [expansion, c, basisCoeff, PowerSeries.coeff_one]
    split <;> simp
  have ek (n : ℕ) : expansion k (c k) n = shell L n := by
    simp only [c, if_neg hk.ne', ha]
  have h0 : k ∉ ({0} : Finset ℕ) := by simpa using hk.ne'
  have congruent (n : ℕ) : (p : ℤ)^r ∣ ∑ j ∈ ({k, 0} : Finset ℕ), expansion j (c j) n := by
    rw [sum_insert h0, sum_singleton, e0, ek]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [constantTerm]
    · rw [if_neg hn.ne', add_zero]
      exact_mod_cast hd n hn
  intro u hu
  have h := scale p r hp {k, 0} c congruent u hu 0
  rw [sum_insert h0, sum_singleton, ek, e0, constantTerm, Nat.cast_one, mul_one,
    if_pos rfl, mul_zero, pow_zero, one_mul, ← sub_eq_add_neg] at h
  exact h

private lemma residueExponent {p r w : ℕ} (hp : p.Prime) (hr : 0 < r)
    (units : ∀ u : ℤ, ¬ (p : ℤ) ∣ u → (p : ℤ)^r ∣ u^w - 1) : p - 1 ∣ w := by
  let : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.card p, ← FiniteField.forall_pow_eq_one_iff]
  intro x
  have hx : ¬ (p : ℤ) ∣ ((x.val.val : ℕ) : ℤ) := by
    rw [Int.natCast_dvd_natCast, ← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val]
    exact x.ne_zero
  have h := (dvd_pow_self (p : ℤ) hr.ne').trans (units _ hx)
  have z := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h
  rw [Int.cast_sub, Int.cast_pow, Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_one,
      sub_eq_zero] at z
  exact Units.ext z

private lemma lteBound {p r w : ℕ} (hp : p.Prime)
    (units : ∀ u : ℤ, ¬ (p : ℤ) ∣ u → (p : ℤ)^r ∣ u^w - 1) :
    p^r ∣ 2 * p * w := by
  by_cases h2 : p = 2
  · subst p
    have h := units 5 (by norm_num)
    have hL := Int.two_pow_sub_pow' (x := 5) (y := 1) w (by norm_num) (by norm_num)
    rw [one_pow, show (5 : ℤ) - 1 = 4 by norm_num] at hL
    norm_num only [Nat.cast_ofNat] at h
    rw [pow_dvd_iff_le_emultiplicity, hL, ← emultiplicity_mul Int.prime_two,
      ← pow_dvd_iff_le_emultiplicity] at h
    change 2^r ∣ 4 * w
    exact_mod_cast h
  · have hx : ¬ (p : ℤ) ∣ (p : ℤ) + 1 := by
      rw [dvd_add_right (dvd_refl _)]
      exact (Nat.prime_iff_prime_int.mp hp).not_dvd_one
    have h := units _ hx
    have hL := Int.emultiplicity_pow_sub_pow hp (hp.odd_of_ne_two h2)
      (x := (p : ℤ) + 1) (y := 1) (by simp) hx w
    rw [one_pow, add_sub_cancel_right, Int.natCast_emultiplicity] at hL
    rw [pow_dvd_iff_le_emultiplicity, hL, ← emultiplicity_mul hp.prime,
      ← pow_dvd_iff_le_emultiplicity] at h
    rw [mul_assoc]
    exact dvd_mul_of_dvd_right h _

-- Isolate the term 1/p in the von Staudt–Clausen correction to B_{12k}.
private lemma bernoulliPrime (hk : 0 < k) {p : ℕ} (hp : p.Prime)
    (hw : p - 1 ∣ 12*k) : p ∣ (bernoulli (12*k)).den := by
  let T := (range (12*k + 2)).filter (fun q => q.Prime ∧ q - 1 ∣ 12*k)
  have h : p ∈ T := by
    have hle := Nat.le_of_dvd (by omega : 0 < 12*k) hw
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), hp, hw⟩
  let S := ∑ q ∈ T.erase p, (1 : ℚ) / q
  obtain ⟨z, hz⟩ : bernoulli (12*k) + ∑ q ∈ T, (1 : ℚ) / q ∈ Set.range Int.cast := by
    have v := Bernoulli.vonStaudt_clausen (6*k)
    rw [show 2 * (6*k) = 12*k by ring] at v
    exact v
  have eq : (z : ℚ) - (bernoulli (12*k) + S) = 1 / (p : ℚ) := by
    rw [hz, ← Finset.sum_erase_add _ _ h]
    unfold S
    ring
  have hs : S.den.Coprime p := by
    apply Nat.Coprime.of_dvd_left (Finset.Rat.den_sum_dvd_prod_den _ _)
    apply Nat.Coprime.prod_left
    intro q hq
    obtain ⟨hne, hqT⟩ := mem_erase.mp hq
    have hq' := (mem_filter.mp hqT).2.1
    rw [one_div, Rat.inv_natCast_den, if_neg hq'.ne_zero]
    exact (Nat.coprime_primes hq' hp).mpr hne
  have hd := Rat.sub_den_dvd (z : ℚ) (bernoulli (12*k) + S)
  rw [eq, one_div, Rat.inv_natCast_den, if_neg hp.ne_zero] at hd
  rw [show (z : ℚ).den = 1 by simp, one_mul] at hd
  exact (hp.dvd_mul.mp (hd.trans (Rat.add_den_dvd _ _))).resolve_right
    (hp.coprime_iff_not_dvd.mp hs.symm)

-- Dividing a reduced rational by a number cannot cancel any prime already
-- in its denominator.
private lemma ratioPrimePower (A : ℚ) (m : ℕ) (hm : 0 < m) {p r : ℕ}
    (hp : p ∣ A.den) (hr : p^r ∣ A.den * m) : p^r ∣ (A / (m : ℚ)).den := by
  let B := A / (m : ℚ)
  have h : (A.num : ℚ) * B.den = (B.num : ℚ) * (A.den * (m : ℚ)) := by
    rw [← Rat.den_mul_eq_num A, ← Rat.den_mul_eq_num B]
    have eq : B * (m : ℚ) = A := div_mul_cancel₀ A (by exact_mod_cast hm.ne')
    calc
      _ = ((B.den : ℚ) * A) * A.den := by ring
      _ = _ := by rw [← eq]; ring
  have hz : A.num * (B.den : ℤ) = B.num * ((A.den : ℤ) * (m : ℤ)) := by exact_mod_cast h
  have hd : ((p^r : ℕ) : ℤ) ∣ A.num * (B.den : ℤ) := by
    rw [hz]
    exact dvd_mul_of_dvd_right (by exact_mod_cast hr) _
  have hd' := Int.natCast_dvd.mp hd
  rw [Int.natAbs_mul, Int.natAbs_natCast] at hd'
  exact ((Nat.Coprime.of_dvd_left hp A.reduced.symm).pow_left r).dvd_of_dvd_mul_left hd'

private lemma commonDivisor (scale : IntegralScaling) (hk : 0 < k)
    (a : ℕ → ℤ) (ha : ∀ n, expansion k a n = (shell L n : ℤ))
    (d : ℕ) (hd : ∀ n, 0 < n → d ∣ shell L n) : d ∣ jOrder k := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ d).mpr
  intro p r hp hr
  rcases Nat.eq_zero_or_pos r with rfl | hpos
  · simp
  have units := weightCondition scale hk a ha hp (fun n hn => hr.trans (hd n hn))
  have hB := bernoulliPrime hk hp (residueExponent hp hpos units)
  apply ratioPrimePower _ _ (by omega) hB
  apply dvd_trans (lteBound hp units)
  rw [show 2*p*(12*k) = p*(24*k) by ring]
  exact mul_dvd_mul hB (dvd_refl _)

end ExtremalShells

open ExtremalShells

theorem OMA.solution : type_of% @OMA.S_mo_428113_c2.main := by
  intro theta
  constructor
  · intro eis k hk L hl n hn
    obtain ⟨a, ha⟩ := theta k L
    exact shellDivisible eis hk hl a ha n hn
  constructor
  · intro scale k hk L d h
    obtain ⟨a, ha⟩ := theta k L
    exact commonDivisor scale hk a ha d h
  · intro eis scale k hk L hl d
    obtain ⟨a, ha⟩ := theta k L
    exact ⟨commonDivisor scale hk a ha d,
      fun hd n hn => hd.trans (shellDivisible eis hk hl a ha n hn)⟩
