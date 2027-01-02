import OMAStatements.S_mo_53607_c2
import Mathlib

namespace P_mo_53607

open Polynomial


theorem dvd_form {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] {p q r : R} (hp : Prime p) (hq : Prime q) (hr : Prime r)
    {f : R} {m : ℕ} (h : f ∣ (p * q * r) ^ m) : ∃ (a b c : ℕ) (u : Rˣ), f = u * p ^ a * q ^ b * r ^ c := by
  let _ := Classical.decEq R
  let _ : GCDMonoid R := UniqueFactorizationMonoid.toGCDMonoid R
  rw [mul_pow, mul_pow] at h
  obtain ⟨w, z, hw, hz, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul h
  obtain ⟨x, y, hx, hy, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hw
  obtain ⟨a, -, ha⟩ := (dvd_prime_pow hp _).1 hx
  obtain ⟨b, -, hb⟩ := (dvd_prime_pow hq _).1 hy
  obtain ⟨c, -, hc⟩ := (dvd_prime_pow hr _).1 hz
  obtain ⟨ua, ha⟩ := ha.symm
  obtain ⟨ub, hb⟩ := hb.symm
  obtain ⟨uc, hc⟩ := hc.symm
  exact ⟨a, b, c, ua * ub * uc, by rw [← ha, ← hb, ← hc]; push_cast; ring⟩

variable {Y2 : Type} [CommRing Y2] [Algebra ℤ[X] Y2] [IsLocalization.Away (2 * X * (X - 1) : ℤ[X]) Y2]

theorem units_form (u : Y2ˣ) : ∃ (s : ℤˣ) (a b c : ℤ) (t l m : Y2ˣ), (t:Y2) = algebraMap ℤ[X] Y2 2 ∧ (l:Y2) = algebraMap ℤ[X] Y2 X ∧ (m:Y2) = algebraMap ℤ[X] Y2 (X-1) ∧
    (u : Y2) = ((s : ℤ) : Y2) * ((t ^ a * l ^ b * m ^ c : Y2ˣ) : Y2) := by
  have hs : IsUnit (algebraMap ℤ[X] Y2 (2 * X * (X - 1))) := IsLocalization.Away.algebraMap_isUnit _
  have hs' := hs
  simp only [map_mul, IsUnit.mul_iff] at hs
  obtain ⟨⟨⟨t, ht⟩, ⟨l, hl⟩⟩, ⟨m, hm⟩⟩ := hs
  have inj : Function.Injective (algebraMap ℤ[X] Y2) := by
    have h0 : (2 * X * (X - 1) : ℤ[X]) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero X_ne_zero) (X_sub_C_ne_zero (1:ℤ))
    exact IsLocalization.injective Y2 (powers_le_nonZeroDivisors_of_noZeroDivisors h0)
  obtain ⟨n, f, hf⟩ := IsLocalization.Away.surj (2 * X * (X - 1) : ℤ[X]) (u : Y2)
  obtain ⟨n', f', hf'⟩ := IsLocalization.Away.surj (2 * X * (X - 1) : ℤ[X]) ((u⁻¹ : Y2ˣ) : Y2)
  have hd : f ∣ (2 * X * (X - 1)) ^ (n + n') := by
    refine ⟨f', inj ?_⟩
    rw [map_mul, ← hf, ← hf', map_pow, pow_add]
    have : (u : Y2) * ((u⁻¹ : Y2ˣ) : Y2) = 1 := by simp
    linear_combination (-(algebraMap ℤ[X] Y2 (2 * X * (X - 1)))^n * (algebraMap ℤ[X] Y2 (2 * X * (X - 1)))^n') * this
  have p2 : Prime (2 : ℤ[X]) := by
    have := (Polynomial.prime_C_iff (R := ℤ) (r := 2)).2 Int.prime_two
    simpa using this
  have p1 : Prime (X - 1 : ℤ[X]) := by simpa using prime_X_sub_C (1:ℤ)
  obtain ⟨a, b, c, v, hv⟩ := dvd_form p2 prime_X p1 hd
  obtain ⟨s, hsu, hsv⟩ := Polynomial.isUnit_iff.1 v.isUnit
  obtain ⟨s, rfl⟩ := hsu
  refine ⟨s, a - n, b - n, c - n, t, l, m, ht, hl, hm, ?_⟩
  have e : ((t * l * m : Y2ˣ) : Y2) = algebraMap ℤ[X] Y2 (2 * X * (X - 1)) := by
    rw [Units.val_mul, Units.val_mul, ht, hl, hm, map_mul, map_mul]
  have : (u : Y2) * ((t * l * m : Y2ˣ) : Y2) ^ n = ((s : ℤ) : Y2) * ((t ^ a * l ^ b * m ^ c : Y2ˣ) : Y2) := by
    rw [e, hf, hv, ← hsv]; push_cast; rw [ht, hl, hm]; simp [mul_assoc]
  have h2 : (t ^ ((a:ℤ) - n) * l ^ ((b:ℤ) - n) * m ^ ((c:ℤ) - n) : Y2ˣ) = (t ^ a * l ^ b * m ^ c) * ((t * l * m) ^ n)⁻¹ := by
    simp only [zpow_sub, zpow_natCast, mul_pow, mul_inv]
    simp only [mul_left_comm, mul_assoc]
  rw [h2, Units.val_mul, ← mul_assoc, ← this, ← Units.val_pow_eq_pow_val]
  exact (Units.mul_inv_cancel_right _ _).symm

variable (Y2) in
noncomputable def evq (x : ℤ) (hx : x ≠ 0) (h1 : x ≠ 1) : Y2 →+* ℚ :=
  IsLocalization.Away.lift (2 * X * (X - 1) : ℤ[X]) (g := (Int.castRingHom ℚ).comp (evalRingHom x)) (by
    have : (x:ℚ) ≠ 0 := by exact_mod_cast hx
    have h2 : (x:ℚ) - 1 ≠ 0 := by rw [sub_ne_zero]; exact_mod_cast h1
    simp [isUnit_iff_ne_zero, this, h2])

theorem evq_el (x : ℤ) (hx : x ≠ 0) (h1 : x ≠ 1) (f : ℤ[X]) : evq Y2 x hx h1 (algebraMap ℤ[X] Y2 f) = ((f.eval x : ℤ) : ℚ) := by
  simp [evq, IsLocalization.Away.lift_eq]

theorem indep (s : ℤˣ) (a b c : ℤ) (t l m : Y2ˣ) (ht : (t:Y2) = algebraMap ℤ[X] Y2 2) (hl : (l:Y2) = algebraMap ℤ[X] Y2 X) (hm : (m:Y2) = algebraMap ℤ[X] Y2 (X-1))
    (h : ((s : ℤ) : Y2) * ((t ^ a * l ^ b * m ^ c : Y2ˣ) : Y2) = 1) : s = 1 ∧ a = 0 ∧ b = 0 ∧ c = 0 := by
  have key : ∀ (x : ℤ) (hx : x ≠ 0) (h1 : x ≠ 1), ((s:ℤ):ℚ) * ((2:ℚ) ^ a * (x:ℚ) ^ b * ((x:ℚ) - 1) ^ c) = 1 := by
    intro x hx h1
    have := congrArg (evq Y2 x hx h1) h
    have hz : ∀ (w : Y2ˣ) (k : ℤ), evq Y2 x hx h1 ((w ^ k : Y2ˣ) : Y2) = (evq Y2 x hx h1 w) ^ k := by
      intro w k
      have := map_zpow (Units.map (evq Y2 x hx h1 : Y2 →* ℚ)) w k
      have := congrArg Units.val this
      rw [Units.val_zpow_eq_zpow_val] at this
      exact this
    rw [map_mul, Units.val_mul, Units.val_mul, map_mul, map_mul, hz, hz, hz, ht, hl, hm, evq_el, evq_el, evq_el] at this
    simpa using this
  have ab : ∀ (x : ℤ) (hx : x ≠ 0) (h1 : x ≠ 1), (2:ℚ) ^ a * |(x:ℚ)| ^ b * |(x:ℚ) - 1| ^ c = 1 := by
    intro x hx h1
    have := congrArg abs (key x hx h1)
    rcases Int.units_eq_one_or s with rfl | rfl <;> simpa [abs_mul, abs_zpow] using this
  have e1 := ab 2 (by norm_num) (by norm_num)
  have e2 := ab (-1) (by norm_num) (by norm_num)
  have e3 := ab 3 (by norm_num) (by norm_num)
  have e4 := ab 4 (by norm_num) (by norm_num)
  have e9 := ab 9 (by norm_num) (by norm_num)
  norm_num at e1 e2 e3 e4 e9
  rw [← zpow_add₀ (by norm_num)] at e1 e2
  have i2 : ∀ k : ℤ, (2:ℚ)^k = 1 → k = 0 := fun k hk =>
    zpow_right_injective₀ (by norm_num : (0:ℚ) < 2) (by norm_num) (by simpa using hk)
  have i3 : ∀ k : ℤ, (3:ℚ)^k = 1 → k = 0 := fun k hk =>
    zpow_right_injective₀ (by norm_num : (0:ℚ) < 3) (by norm_num) (by simpa using hk)
  have f1 := i2 _ e1
  have f2 := i2 _ e2
  have f3 : (3:ℚ)^b = 1 := by
    have : (2:ℚ)^a * 2^c = 1 := by rw [← zpow_add₀ (by norm_num)]; exact e2
    calc (3:ℚ)^b = (2:ℚ)^a * 3^b * 2^c := by linear_combination (-(3:ℚ)^b) * this
      _ = 1 := e3
  have f3 := i3 _ f3
  have ha : a = 0 := by omega
  have hc : c = 0 := by omega
  subst f3 ha hc
  have := key 2 (by norm_num) (by norm_num)
  refine ⟨?_, rfl, rfl, rfl⟩
  rcases Int.units_eq_one_or s with rfl | rfl
  · rfl
  · norm_num at this

theorem T : (∀ u : ℤ[X]ˣ, u = 1 ∨ u = -1) ∧
    ∀ (S : Type) [CommRing S] [Algebra ℤ[X] S] [IsLocalization.Away (2 * X * (X - 1) : ℤ[X]) S],
      ∃ t l m : Sˣ, (t : S) = algebraMap ℤ[X] S 2 ∧ (l : S) = algebraMap ℤ[X] S X ∧
        (m : S) = algebraMap ℤ[X] S (X - 1) ∧
        ∀ u : Sˣ, ∃! e : ℤˣ × ℤ × ℤ × ℤ,
          (u : S) = ((e.1 : ℤ) : S) * ((t ^ e.2.1 * l ^ e.2.2.1 * m ^ e.2.2.2 : Sˣ) : S) := by
  constructor
  · intro u
    obtain ⟨r, hr, h⟩ := Polynomial.isUnit_iff.1 u.isUnit
    rcases Int.isUnit_iff.1 hr with rfl | rfl
    · left; ext1; rw [← h]; simp
    · right; ext1; rw [← h]; simp
  · intro S _ _ _
    obtain ⟨-, -, -, -, t, l, m, ht, hl, hm, -⟩ := units_form (Y2 := S) 1
    refine ⟨t, l, m, ht, hl, hm, fun u => ?_⟩
    obtain ⟨s, a, b, c, t', l', m', ht', hl', hm', h⟩ := units_form u
    obtain rfl : t' = t := Units.ext (ht'.trans ht.symm)
    obtain rfl : l' = l := Units.ext (hl'.trans hl.symm)
    obtain rfl : m' = m := Units.ext (hm'.trans hm.symm)
    refine ⟨(s, a, b, c), h, ?_⟩
    rintro ⟨s2, a2, b2, c2⟩ h2
    simp only at h2
    have hs : ((s : ℤ) : S) * ((s : ℤ) : S) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
    have e : (t' ^ (a2 - a) * l' ^ (b2 - b) * m' ^ (c2 - c) : Sˣ) =
        (t' ^ a2 * l' ^ b2 * m' ^ c2) * (t' ^ a * l' ^ b * m' ^ c)⁻¹ := by
      simp only [zpow_sub, mul_inv]
      simp only [mul_left_comm, mul_assoc]
    have h3 := h2.symm.trans h
    have := indep (s2 * s) (a2 - a) (b2 - b) (c2 - c) t' l' m' ht hl hm (by
      rw [e, Units.val_mul (t' ^ a2 * l' ^ b2 * m' ^ c2), Units.val_mul s2, Int.cast_mul]
      have h4 := Units.mul_inv (t' ^ a * l' ^ b * m' ^ c)
      calc _ = ((s:ℤ):S) * (((s2:ℤ):S) * ((t' ^ a2 * l' ^ b2 * m' ^ c2 : Sˣ) : S)) * (((t' ^ a * l' ^ b * m' ^ c)⁻¹ : Sˣ) : S) := by ring
        _ = (((s:ℤ):S) * ((s:ℤ):S)) * (((t' ^ a * l' ^ b * m' ^ c : Sˣ) : S) * (((t' ^ a * l' ^ b * m' ^ c)⁻¹ : Sˣ) : S)) := by rw [h3]; ring
        _ = 1 := by rw [hs, h4, one_mul])
    obtain ⟨h5, h6, h7, h8⟩ := this
    have : s2 = s := by
      have := congrArg (· * s) h5
      simpa [mul_assoc, Int.units_mul_self] using this
    subst this
    obtain rfl : a2 = a := by omega
    obtain rfl : b2 = b := by omega
    obtain rfl : c2 = c := by omega
    rfl

end P_mo_53607

theorem OMA.solution : type_of% @OMA.S_mo_53607_c2.main := P_mo_53607.T
