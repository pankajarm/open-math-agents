import OMAStatements.S_mo_420531_c2
import Mathlib

/-!
Proof for mo-420531-c2.

Necessity. Let `u v ≡ 1` modulo `R`. Choose a monic `d ≡ u`. The gcd of `d v` and `d (v + R)` is
`d`, since `v` and `v + R` are coprime, while both products leave remainder `1`. So the identity
forces `u ≡ 1`: the residue ring `K[x]/(R)` has no unit except `1`. Constants give `|K| = 2`, and
a finite ring whose only unit is `1` is Boolean, so `R` divides `x ^ 2 - x = x (x + 1)`.

Sufficiency. For such `R` every residue is idempotent. The two sides of the identity generate the
same ideal modulo `R`, and in a Boolean ring generators of the same principal ideal are equal.
-/

open Polynomial

namespace OMA.P_mo_420531_c2

section
variable {K : Type} [Field K] [DecidableEq K]

theorem gcd_one_of_coprime {P Q : K[X]} (h : IsCoprime P Q) : gcd P Q = 1 := by
  have h1 : IsUnit (gcd P Q) := (gcd_isUnit_iff P Q).2 h
  rw [← normalize_gcd, normalize_eq_one.2 h1]

/-- Every residue class modulo a nonzero `R` has a monic representative. -/
theorem exists_monic_rep {R : K[X]} (hR : R ≠ 0) (u : K[X]) :
    ∃ d : K[X], d.Monic ∧ R ∣ d - u := by
  have hN : (normalize R).Monic := monic_normalize hR
  have hRN : R ∣ normalize R := (associated_normalize R).dvd
  refine ⟨X ^ (u.natDegree + 1) * normalize R + u, ?_, ?_⟩
  · refine Monic.add_of_left ((monic_X_pow _).mul hN) ?_
    apply degree_lt_degree
    rw [(monic_X_pow _).natDegree_mul hN, natDegree_X_pow]
    omega
  · rw [add_sub_cancel_right]
    exact hRN.mul_left _

/-- If reduction modulo `R` commutes with every gcd and `R` is not a unit, then
`1` is the only invertible residue. -/
theorem unit_eq_one {R : K[X]} (hR : R ≠ 0) (hu : ¬ IsUnit R)
    (H : ∀ P Q : K[X], gcd P Q % R = gcd (P % R) (Q % R)) {u v : K[X]}
    (huv : R ∣ u * v - 1) : R ∣ u - 1 := by
  obtain ⟨d, hd, hdu⟩ := exists_monic_rep hR u
  have hdeg : (1 : K[X]).degree < R.degree := by
    rw [degree_one]
    exact degree_pos_of_ne_zero_of_nonunit hR hu
  have h1 : (1 : K[X]) % R = 1 := (mod_eq_self_iff hR).2 hdeg
  have hdv : R ∣ d * v - 1 := by
    have : d * v - 1 = (d - u) * v + (u * v - 1) := by ring
    rw [this]
    exact dvd_add (hdu.mul_right v) huv
  have hP : (d * v) % R = 1 := by rw [mod_eq_of_dvd_sub hdv, h1]
  have hQ : (d * (v + R)) % R = 1 := by
    have : R ∣ d * (v + R) - 1 := by
      have e : d * (v + R) - 1 = (d * v - 1) + R * d := by ring
      rw [e]
      exact dvd_add hdv (dvd_mul_right _ _)
    rw [mod_eq_of_dvd_sub this, h1]
  have hco : IsCoprime v (v + R) := by
    obtain ⟨k, hk⟩ := hdv
    refine ⟨d + k, -k, ?_⟩
    linear_combination hk
  have hg : gcd (d * v) (d * (v + R)) = d := by
    rw [gcd_mul_left, gcd_one_of_coprime hco, hd.normalize_eq_self, mul_one]
  have h := H (d * v) (d * (v + R))
  rw [hg, hP, hQ, gcd_one_of_coprime isCoprime_one_left] at h
  have hd1 : R ∣ d - 1 := by
    have := EuclideanDomain.mod_eq_sub_mul_div d R
    rw [h] at this
    exact ⟨d / R, by rw [this]; ring⟩
  have : u - 1 = (d - 1) - (d - u) := by ring
  rw [this]
  exact dvd_sub hd1 hdu

end

/-- A finite commutative ring in which `1` is the only unit is Boolean. -/
theorem sq_eq_self {A : Type} [CommRing A] [Finite A] (h : ∀ u v : A, u * v = 1 → u = 1)
    (a : A) : a ^ 2 = a := by
  obtain ⟨n, hn, he⟩ : ∃ n : ℕ, 0 < n ∧ a ^ n * a ^ n = a ^ n := by
    obtain ⟨i, j, hij, hf⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => a ^ k)
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm hf.symm (by omega)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    have hf' : a ^ i = a ^ (i + (k + 1)) := by simpa [add_assoc] using hf
    have step : ∀ m, i ≤ m → a ^ (m + (k + 1)) = a ^ m := by
      intro m hm
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
      calc a ^ (i + t + (k + 1)) = a ^ (i + (k + 1)) * a ^ t := by ring
        _ = a ^ (i + t) := by rw [← hf', pow_add]
    have steps : ∀ t m, i ≤ m → a ^ (m + t * (k + 1)) = a ^ m := by
      intro t
      induction t with
      | zero => intro m _; simp
      | succ t ih =>
        intro m hm
        have : m + (t + 1) * (k + 1) = (m + t * (k + 1)) + (k + 1) := by ring
        rw [this, step _ (by omega), ih m hm]
    refine ⟨(i + 1) * (k + 1), by positivity, ?_⟩
    rw [← pow_add]
    exact steps (i + 1) _ (by nlinarith)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set e := a ^ (m + 1) with hedef
  have hae : a * a ^ m = e := by rw [hedef]; ring
  -- `a e + (1 - e)` is a unit, so `a e = e`
  have h1 : a * e + (1 - e) = 1 := by
    refine h _ (a ^ m * e + (1 - e)) ?_
    linear_combination (e * e) * hae + (e + 2 - a - a ^ m) * he
  have h1' : a * e = e := by linear_combination h1
  -- `a (1 - e)` is nilpotent, so `1 - a (1 - e)` is a unit
  have hnil : (a * (1 - e)) ^ (m + 1) = 0 := by
    have hidem : IsIdempotentElem (1 - e) := by
      unfold IsIdempotentElem; linear_combination he
    rw [mul_pow, hidem.pow_succ_eq, ← hedef]
    linear_combination -he
  have hun : IsUnit (1 - a * (1 - e)) := IsNilpotent.isUnit_one_sub ⟨_, hnil⟩
  obtain ⟨w, hw⟩ := hun.exists_right_inv
  have h2 := h _ _ hw
  have h3 : a = e := by linear_combination -h2 + h1'
  rw [pow_two]
  calc a * a = a * e := by rw [← h3]
    _ = e := h1'
    _ = a := h3.symm

section
variable {K : Type} [Field K] [DecidableEq K]

theorem necessity [Finite K] {R : K[X]} (hR : R ≠ 0) (hu : ¬ IsUnit R)
    (H : ∀ P Q : K[X], gcd P Q % R = gcd (P % R) (Q % R)) :
    Nat.card K = 2 ∧ (R = X ∨ R = X + 1 ∨ R = X ^ 2 + X) := by
  have hdeg : 0 < R.degree := degree_pos_of_ne_zero_of_nonunit hR hu
  have hK : ∀ c : K, c ≠ 0 → c = 1 := by
    intro c hc
    have h1 : R ∣ C c - 1 := unit_eq_one hR hu H (v := C c⁻¹) (by
      rw [← C_mul, mul_inv_cancel₀ hc, C_1, sub_self]; exact dvd_zero _)
    have h2 : (C c - 1 : K[X]) = C (c - 1) := by simp
    rw [h2] at h1
    by_contra hne
    have := degree_le_of_dvd h1 (by rw [Ne, C_eq_zero, sub_eq_zero]; exact hne)
    exact absurd (hdeg.trans_le this) (not_lt.2 degree_C_le)
  have hcard : Nat.card K = 2 := by
    refine Nat.card_eq_two_iff.2 ⟨0, 1, zero_ne_one, ?_⟩
    ext c
    by_cases hc : c = 0
    · simp [hc]
    · simp [hK c hc]
  have h2 : (2 : K) = 0 := by
    by_contra h
    have := hK 2 h
    exact one_ne_zero (by linear_combination this : (1 : K) = 0)
  have h2X : (2 : K[X]) = 0 := by
    have : (2 : K[X]) = C 2 := (map_ofNat C 2).symm
    rw [this, h2, C_0]
  have hunit : ∀ p : K[X], IsUnit p → p = 1 := by
    intro p hp
    obtain ⟨r, hr, rfl⟩ := Polynomial.isUnit_iff.1 hp
    rw [hK r hr.ne_zero, C_1]
  refine ⟨hcard, ?_⟩
  have : Module.Finite K (AdjoinRoot R) := (AdjoinRoot.powerBasis hR).finite
  have : Finite (AdjoinRoot R) := Module.finite_of_finite K
  have hA : ∀ u v : AdjoinRoot R, u * v = 1 → u = 1 := by
    intro u v huv
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective u
    obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective v
    rw [← map_mul, ← map_one (AdjoinRoot.mk R), AdjoinRoot.mk_eq_mk] at huv
    rw [← map_one (AdjoinRoot.mk R), AdjoinRoot.mk_eq_mk]
    exact unit_eq_one hR hu H huv
  have hX : R ∣ X * (X + 1) := by
    have := sq_eq_self hA (AdjoinRoot.mk R X)
    rw [← map_pow, AdjoinRoot.mk_eq_mk] at this
    have e : (X * (X + 1) : K[X]) = X ^ 2 - X := by linear_combination X * h2X
    rwa [e]
  obtain ⟨S, T, hS, hT, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hX
  have hS' : S = 1 ∨ S = X := by
    rcases (irreducible_X (R := K)).dvd_iff.1 hS with h | h
    · exact Or.inl (hunit _ h)
    · obtain ⟨w, hw⟩ := h
      rw [hunit _ w.isUnit, mul_one] at hw
      exact Or.inr hw.symm
  have hT' : T = 1 ∨ T = X + 1 := by
    have hirr : Irreducible (X + 1 : K[X]) := by
      have := irreducible_X_sub_C (-1 : K)
      simpa using this
    rcases hirr.dvd_iff.1 hT with h | h
    · exact Or.inl (hunit _ h)
    · obtain ⟨w, hw⟩ := h
      rw [hunit _ w.isUnit, mul_one] at hw
      exact Or.inr hw.symm
  rcases hS' with rfl | rfl <;> rcases hT' with rfl | rfl
  · exact absurd (by simp) hu
  · right; left; ring
  · left; ring
  · right; right; ring

theorem sufficiency (hcard : Nat.card K = 2) {R : K[X]} (hR : R ≠ 0) (hX : R ∣ X * (X + 1))
    (P Q : K[X]) : gcd P Q % R = gcd (P % R) (Q % R) := by
  have hK : ∀ c : K, c = 0 ∨ c = 1 := by
    obtain ⟨x, y, hxy, hs⟩ := Nat.card_eq_two_iff.1 hcard
    have mem : ∀ c : K, c = x ∨ c = y := fun c => by
      have : c ∈ ({x, y} : Set K) := by rw [hs]; trivial
      simpa using this
    intro c
    have h01 : (0 : K) ≠ 1 := zero_ne_one
    rcases mem 0 with h0 | h0 <;> rcases mem 1 with h1 | h1 <;> rcases mem c with hc | hc <;>
      simp_all
  have h11 : (1 : K) + 1 = 0 := by
    rcases hK (1 + 1) with h | h
    · exact h
    · exact absurd (by linear_combination h : (1 : K) = 0) one_ne_zero
  -- squares agree with the identity modulo `R`
  have hsq : ∀ a : K[X], R ∣ a ^ 2 - a := by
    intro a
    refine hX.trans (IsCoprime.mul_dvd ⟨-1, 1, by ring⟩ ?_ ?_)
    · have : (X : K[X]) = X - C 0 := by simp
      rw [this, dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow]
      rcases hK (a.eval 0) with h | h <;> rw [h] <;> ring
    · have : (X + 1 : K[X]) = X - C (-1) := by simp
      rw [this, dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow]
      rcases hK (a.eval (-1)) with h | h <;> rw [h] <;> ring
  set d := gcd P Q with hd
  set e := gcd (P % R) (Q % R) with he
  have hPm : R ∣ P - P % R := ⟨P / R, by rw [EuclideanDomain.mod_eq_sub_mul_div]; ring⟩
  have hQm : R ∣ Q - Q % R := ⟨Q / R, by rw [EuclideanDomain.mod_eq_sub_mul_div]; ring⟩
  -- `d` is a multiple of `e` modulo `R`, and conversely
  have h1 : ∃ a, R ∣ d - e * a := by
    obtain ⟨s, t, hst⟩ := exists_gcd_eq_mul_add_mul P Q
    obtain ⟨p', hp'⟩ : e ∣ P % R := gcd_dvd_left _ _
    obtain ⟨q', hq'⟩ : e ∣ Q % R := gcd_dvd_right _ _
    refine ⟨p' * s + q' * t, ?_⟩
    have : d - e * (p' * s + q' * t) = (P - P % R) * s + (Q - Q % R) * t := by
      linear_combination hst + s * hp' + t * hq'
    rw [this]
    exact dvd_add (hPm.mul_right _) (hQm.mul_right _)
  have h2 : ∃ b, R ∣ e - d * b := by
    obtain ⟨s, t, hst⟩ := exists_gcd_eq_mul_add_mul (P % R) (Q % R)
    obtain ⟨p', hp'⟩ : d ∣ P := gcd_dvd_left _ _
    obtain ⟨q', hq'⟩ : d ∣ Q := gcd_dvd_right _ _
    refine ⟨p' * s + q' * t, ?_⟩
    have : e - d * (p' * s + q' * t) = -((P - P % R) * s + (Q - Q % R) * t) := by
      linear_combination hst + s * hp' + t * hq'
    rw [this]
    exact (dvd_add (hPm.mul_right _) (hQm.mul_right _)).neg_right
  have hde : R ∣ d - e := by
    obtain ⟨a, x, hx⟩ := h1
    obtain ⟨b, y, hy⟩ := h2
    obtain ⟨z, hz⟩ := hsq d
    obtain ⟨w, hw⟩ := hsq e
    -- `d ≡ d e ≡ e`
    refine ⟨x * (1 - e) - w * a - y * (1 - d) + z * b, ?_⟩
    linear_combination (1 - e) * hx - a * hw - (1 - d) * hy + b * hz
  rw [Polynomial.mod_eq_of_dvd_sub hde, mod_eq_self_iff hR]
  by_cases hp : P % R = 0
  · by_cases hq : Q % R = 0
    · rw [he, hp, hq, gcd_zero_right, normalize_zero, degree_zero]
      exact bot_lt_iff_ne_bot.2 (by simpa using hR)
    · exact (degree_le_of_dvd (gcd_dvd_right _ _) hq).trans_lt (degree_mod_lt Q hR)
  · exact (degree_le_of_dvd (gcd_dvd_left _ _) hp).trans_lt (degree_mod_lt P hR)

end

theorem main : ∀ (K : Type) [Field K] [Finite K] [DecidableEq K] (R : K[X]), R ≠ 0 →
    ((∀ P Q : K[X], gcd P Q % R = gcd (P % R) (Q % R)) ↔
      IsUnit R ∨ (Nat.card K = 2 ∧ (R = X ∨ R = X + 1 ∨ R = X ^ 2 + X))) := by
  intro K _ _ _ R hR
  constructor
  · intro H
    by_cases hu : IsUnit R
    · exact Or.inl hu
    · exact Or.inr (necessity hR hu H)
  · rintro (hu | ⟨hc, h⟩) P Q
    · have : ∀ a : K[X], a % R = 0 := fun a => EuclideanDomain.mod_eq_zero.2 hu.dvd
      rw [this, this, this, gcd_zero_right, normalize_zero]
    · refine sufficiency hc hR ?_ P Q
      rcases h with rfl | rfl | rfl
      · exact dvd_mul_right _ _
      · exact dvd_mul_left _ _
      · exact ⟨1, by ring⟩

end OMA.P_mo_420531_c2

theorem OMA.solution : type_of% @OMA.S_mo_420531_c2.main := OMA.P_mo_420531_c2.main
