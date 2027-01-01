import OMAStatements.S_mo_476720_c2
import Mathlib

/-! Hensel's lemma for the upper bound over `ℚ₂`; squares modulo 8 and the norm to `ℚ₂` for the lower bounds. -/

namespace P476720
open OMA.S_mo_476720_c2

lemma int_of_sq {x : ℚ_[2]} {m : ℤ} (h : (m : ℚ_[2]) = x * x) : ∃ y : ℤ_[2], (y : ℚ_[2]) = x := by
  have h1 : ‖x‖ * ‖x‖ ≤ 1 := by rw [← norm_mul, ← h]; exact Padic.norm_int_le_one m
  have : ‖x‖ ≤ 1 := by nlinarith [norm_nonneg x]
  exact ⟨⟨x, this⟩, rfl⟩

lemma sq_mod {m : ℤ} (h : IsSquare (m : ℚ_[2])) : IsSquare (m : ZMod 8) := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨y, rfl⟩ := int_of_sq hx
  have e : (m : ℤ_[2]) = y * y := by
    apply Subtype.coe_injective; push_cast; exact hx
  have := congrArg (PadicInt.toZModPow (p := 2) 3) e
  rw [map_mul, map_intCast] at this
  exact ⟨_, this⟩

lemma hensel {u : ℤ_[2]} (h : PadicInt.toZModPow (p := 2) 3 u = 1) : ∃ z : ℤ_[2], u = z * z := by
  have h1 : ‖1 - u‖ ≤ (2 : ℝ) ^ (-3 : ℤ) := by
    have : (1 - u) ∈ RingHom.ker (PadicInt.toZModPow (p := 2) 3) := by rw [RingHom.mem_ker, map_sub, map_one, h, sub_self]
    rw [PadicInt.ker_toZModPow] at this
    exact_mod_cast (PadicInt.norm_le_pow_iff_mem_span_pow (1 - u) 3).2 this
  have h2 : ‖(2 : ℤ_[2])‖ = 2⁻¹ := by exact_mod_cast PadicInt.norm_p (p := 2)
  obtain ⟨z, hz, -⟩ := hensels_lemma (p := 2) (R := ℤ_[2]) (F := Polynomial.X ^ 2 - Polynomial.C u) (a := 1) (by
    simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, one_pow, Polynomial.derivative_X_pow,
      Polynomial.derivative_C, sub_zero, Algebra.algebraMap_self, RingHom.id_apply]
    simp [h2]
    refine lt_of_le_of_lt h1 ?_
    norm_num)
  refine ⟨z, ?_⟩
  simp at hz
  linear_combination -hz

/-- a class in `Kum` of a product that is a square -/
lemma mk_eq {K : Type} [CommRing K] {u v : Kˣ} : (QuotientGroup.mk u : Kum K) = QuotientGroup.mk v ↔ ∃ w : Kˣ, (u : K) * v = w * w := by
  rw [QuotientGroup.eq]
  constructor
  · rintro ⟨w, hw⟩
    have hv : v = u * (w * w) := by
      have : w * w = u⁻¹ * v := by rw [← hw]; simp [pow_two]
      rw [this]; simp
    exact ⟨u * w, by rw [hv]; push_cast; ring⟩
  · rintro ⟨w, hw⟩
    have : u * v = w * w := Units.ext (by push_cast; exact hw)
    refine ⟨u⁻¹ * w, ?_⟩
    change (u⁻¹ * w) ^ 2 = _
    rw [pow_two, mul_mul_mul_comm, ← this, ← mul_assoc]; simp

def r (b : Fin 4) : ℤ := ![1, 3, 5, 7] b

lemma r_ne (b : Fin 4) : (r b : ℚ_[2]) ≠ 0 := by
  have : r b ≠ 0 := by fin_cases b <;> decide
  exact_mod_cast this

noncomputable def g (a : Fin 2 × Fin 4) : ℚ_[2]ˣ := Units.mk0 (2 ^ (a.1 : ℕ) * (r a.2 : ℚ_[2])) (mul_ne_zero (pow_ne_zero _ two_ne_zero) (r_ne _))

lemma g_inj : Function.Injective fun a => (QuotientGroup.mk (g a) : Kum ℚ_[2]) := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  obtain ⟨w, hw⟩ := mk_eq.1 h
  simp only [g, Units.val_mk0] at hw
  have key : IsSquare (((if a = a' then 1 else 2) * (r b * r b') : ℤ) : ℚ_[2]) := by
    fin_cases a <;> fin_cases a'
    · exact ⟨w, by rw [← hw]; push_cast; simp⟩
    · exact ⟨w, by rw [← hw]; push_cast; simp; ring⟩
    · exact ⟨w, by rw [← hw]; push_cast; simp; ring⟩
    · refine ⟨w / 2, ?_⟩
      have : (w : ℚ_[2]) / 2 * (w / 2) = (w * w) / 4 := by ring
      rw [this, ← hw]; push_cast; simp; ring
  have := sq_mod key
  revert this
  clear h hw key
  revert a b a' b'
  decide

lemma g_surj : Function.Surjective fun a => (QuotientGroup.mk (g a) : Kum ℚ_[2]) := by
  intro y
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
  have hx : (x : ℚ_[2]) ≠ 0 := x.ne_zero
  set v := (x : ℚ_[2]).valuation with hv
  have hu : ‖(x : ℚ_[2]) * 2 ^ (-v)‖ = 1 := by
    rw [norm_mul, Padic.norm_eq_zpow_neg_valuation hx, ← hv]
    have : ‖(2 : ℚ_[2]) ^ (-v)‖ = (2 : ℝ) ^ v := by
      have := Padic.norm_p_zpow (p := 2) (-v)
      rw [neg_neg] at this; exact_mod_cast this
    rw [this]; push_cast; rw [← zpow_add₀ (by norm_num)]; simp
  let u : ℤ_[2] := ⟨_, hu.le⟩
  have uu : IsUnit u := PadicInt.isUnit_iff.2 hu
  have un := uu.map (PadicInt.toZModPow (p := 2) 3)
  obtain ⟨b, hb⟩ : ∃ b : Fin 4, PadicInt.toZModPow (p := 2) 3 u * (r b : ZMod (2 ^ 3)) = 1 := by
    revert un
    generalize PadicInt.toZModPow (p := 2) 3 u = t
    revert t; decide
  obtain ⟨z, hz⟩ := hensel (u := u * (r b : ℤ_[2])) (by rw [map_mul, map_intCast]; exact hb)
  have hz' : (x : ℚ_[2]) * 2 ^ (-v) * (r b : ℚ_[2]) = z * z := by
    have := congrArg (fun t : ℤ_[2] => (t : ℚ_[2])) hz
    push_cast at this; exact this
  have h2 : (2 : ℚ_[2]) ≠ 0 := two_ne_zero
  have hz0 : (z : ℚ_[2]) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hz'
    exact mul_ne_zero (mul_ne_zero hx (zpow_ne_zero _ h2)) (r_ne b) hz'
  have hx' : (x : ℚ_[2]) * (r b : ℚ_[2]) = 2 ^ v * (z * z) := by
    rw [← hz', zpow_neg]
    have := zpow_ne_zero v h2
    field_simp
  rcases Int.even_or_odd' v with ⟨k, hk | hk⟩
  · refine ⟨(0, b), mk_eq.2 ⟨Units.mk0 (2 ^ k * z) (mul_ne_zero (zpow_ne_zero _ h2) hz0), ?_⟩⟩
    simp only [g, Units.val_mk0, Fin.val_zero, pow_zero, one_mul]
    rw [mul_comm, hx', hk, two_mul, zpow_add₀ h2]; ring
  · have e1 : (2 : ℚ_[2]) ^ (2 * k + 1) = 2 ^ k * 2 ^ k * 2 := by
      rw [zpow_add₀ h2, two_mul k, zpow_add₀ h2, zpow_one]
    have e2 : (2 : ℚ_[2]) ^ (k + 1) = 2 ^ k * 2 := by rw [zpow_add₀ h2, zpow_one]
    refine ⟨(1, b), mk_eq.2 ⟨Units.mk0 (2 ^ (k + 1) * z) (mul_ne_zero (zpow_ne_zero _ h2) hz0), ?_⟩⟩
    simp only [g, Units.val_mk0, Fin.val_one, pow_one]
    rw [mul_assoc, mul_comm (r b : ℚ_[2]), hx', hk, e1, e2]; ring

/-! the field `ℚ₂(√2)` -/

def d (b : Fin 4) : ℤ := ![1, -1, 3, -3] b

lemma d_ne (b : Fin 4) : (d b : ℚ_[2]) ≠ 0 := by
  have : d b ≠ 0 := by fin_cases b <;> decide
  exact_mod_cast this

noncomputable def w0 : K2 := ⟨0, 1⟩
noncomputable def w1 : K2 := ⟨1, 1⟩
noncomputable def dd (b : Fin 4) : K2 := ⟨d b, 0⟩

lemma nw0 : QuadraticAlgebra.norm w0 = -2 := by simp [w0, QuadraticAlgebra.norm_def]
lemma nw1 : QuadraticAlgebra.norm w1 = -1 := by simp [w1, QuadraticAlgebra.norm_def]; norm_num
lemma ndd (b : Fin 4) : QuadraticAlgebra.norm (dd b) = (d b : ℚ_[2]) ^ 2 := by simp [dd, QuadraticAlgebra.norm_def]; ring

lemma unit_of {z : K2} (h : QuadraticAlgebra.norm z ≠ 0) : IsUnit z :=
  QuadraticAlgebra.isUnit_iff_norm_isUnit.2 (isUnit_iff_ne_zero.2 h)

noncomputable def u0 : K2ˣ := (unit_of (z := w0) (by rw [nw0]; norm_num)).unit
noncomputable def u1 : K2ˣ := (unit_of (z := w1) (by rw [nw1]; norm_num)).unit
noncomputable def ud (b : Fin 4) : K2ˣ := (unit_of (z := dd b) (by rw [ndd]; exact pow_ne_zero _ (d_ne b))).unit

noncomputable def e (a : Fin 2 × Fin 2 × Fin 4) : K2ˣ := u0 ^ (a.1 : ℕ) * u1 ^ (a.2.1 : ℕ) * ud a.2.2

lemma ne_e (a : Fin 2 × Fin 2 × Fin 4) : QuadraticAlgebra.norm ((e a : K2ˣ) : K2)
    = (-2) ^ (a.1 : ℕ) * (-1) ^ (a.2.1 : ℕ) * (d a.2.2 : ℚ_[2]) ^ 2 := by
  have h0 : ((u0 : K2ˣ) : K2) = w0 := rfl
  have h1 : ((u1 : K2ˣ) : K2) = w1 := rfl
  have h2 : ∀ b, ((ud b : K2ˣ) : K2) = dd b := fun _ => rfl
  simp only [e, Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, h0, h1, h2, nw0, nw1, ndd]

lemma nonsq {m : ℤ} (h : IsSquare (m : ℚ_[2])) (h' : ¬ IsSquare (m : ZMod 8)) : False := h' (sq_mod h)

lemma e_inj : Function.Injective fun a => (QuotientGroup.mk (e a) : Kum K2) := by
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
  obtain ⟨w, hw⟩ := mk_eq.1 h
  have hn := congrArg QuadraticAlgebra.norm hw
  rw [map_mul, map_mul, ne_e, ne_e] at hn
  simp only at hn
  have hc := d_ne c
  have hc' := d_ne c'
  have n2 : ∀ t : ℚ_[2], t * ((d c : ℚ_[2]) * d c') ^ 2 = QuadraticAlgebra.norm (w : K2) * QuadraticAlgebra.norm (w : K2) →
      IsSquare t := fun t ht => ⟨QuadraticAlgebra.norm (w : K2) / (d c * d c'), by
        rw [div_mul_div_comm, ← ht]; field_simp⟩
  have n8 : ∀ t : ℚ_[2], 4 * t * ((d c : ℚ_[2]) * d c') ^ 2 = QuadraticAlgebra.norm (w : K2) * QuadraticAlgebra.norm (w : K2) →
      IsSquare t := fun t ht => ⟨QuadraticAlgebra.norm (w : K2) / (2 * (d c * d c')), by
        rw [div_mul_div_comm, ← ht]; field_simp; ring⟩
  have hab : a = a' ∧ b = b' := by
    have m1 : ¬ IsSquare (-1 : ℚ_[2]) := fun h => nonsq (m := -1) (by push_cast; exact h) (by decide)
    have m2 : ¬ IsSquare (-2 : ℚ_[2]) := fun h => nonsq (m := -2) (by push_cast; exact h) (by decide)
    have m3 : ¬ IsSquare (2 : ℚ_[2]) := fun h => nonsq (m := 2) (by push_cast; exact h) (by decide)
    fin_cases a <;> fin_cases a' <;> fin_cases b <;> fin_cases b' <;> simp at hn ⊢
    all_goals first
      | exact m1 (n2 _ (by linear_combination hn))
      | exact m2 (n2 _ (by linear_combination hn))
      | exact m3 (n2 _ (by linear_combination hn))
      | exact m1 (n8 _ (by linear_combination hn))
      | exact m2 (n8 _ (by linear_combination hn))
      | exact m3 (n8 _ (by linear_combination hn))
  obtain ⟨rfl, rfl⟩ := hab
  have hs : ∃ z : K2, dd c * dd c' = z * z := by
    have hU : (ud c * ud c' : K2ˣ) = (w * (u0 ^ (a : ℕ) * u1 ^ (b : ℕ))⁻¹) * (w * (u0 ^ (a : ℕ) * u1 ^ (b : ℕ))⁻¹) := by
      have hw' : e (a, b, c) * e (a, b, c') = w * w := Units.ext (by push_cast; exact hw)
      rw [mul_mul_mul_comm, ← hw']
      simp only [e]
      generalize u0 ^ (a : ℕ) * u1 ^ (b : ℕ) = s
      rw [mul_mul_mul_comm s, mul_comm (s * s), mul_assoc, mul_mul_mul_comm s s]; simp
    exact ⟨_, congrArg Units.val hU⟩
  obtain ⟨⟨x, y⟩, hz⟩ := hs
  have h1 := congrArg QuadraticAlgebra.re hz
  have h2 := congrArg QuadraticAlgebra.im hz
  simp [dd] at h1 h2
  have h3 : x = 0 ∨ y = 0 := by
    have : (2 : ℚ_[2]) * (x * y) = 0 := by linear_combination -h2
    simpa using this
  have k : IsSquare ((d c * d c' : ℤ) : ℚ_[2]) ∨ IsSquare ((2 * (d c * d c') : ℤ) : ℚ_[2]) := by
    rcases h3 with h | h
    · right; exact ⟨2 * y, by push_cast; rw [h1, h]; ring⟩
    · left; exact ⟨x, by push_cast; rw [h1, h]; ring⟩
  have k' := k.imp sq_mod sq_mod
  have : c = c' := by
    clear h hw hn n2 n8 hz h1 h2 k hc hc'
    revert c c'; decide
  rw [this]

end P476720

open P476720 OMA.S_mo_476720_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_476720_c2.main := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · have h : wp (ZMod 2) = ⊥ := by
      ext y; rw [AddSubgroup.mem_bot]
      constructor
      · rintro ⟨x, rfl⟩; revert x; decide
      · rintro rfl; exact ⟨0, by simp⟩
    have := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (wp (ZMod 2))
    rw [h] at this
    change Nat.card (ZMod 2 ⧸ wp (ZMod 2)) = 2
    rw [h]; simpa using this.symm
  · let φ : DualNumber (ZMod 2) →+ ZMod 2 := (TrivSqZeroExt.fstHom (ZMod 2) (ZMod 2) (ZMod 2)).toRingHom.toAddMonoidHom
    have hφ : ∀ x, φ x = x.fst := fun _ => rfl
    have hk : wp (DualNumber (ZMod 2)) = φ.ker := by
      ext y
      rw [AddMonoidHom.mem_ker, hφ]
      constructor
      · rintro ⟨x, rfl⟩
        have : ∀ t : ZMod 2, t ^ 2 - t = 0 := by decide
        simpa using this x.fst
      · intro h
        have : ∀ t : ZMod 2, -t = t := by decide
        refine ⟨TrivSqZeroExt.inr y.snd, TrivSqZeroExt.ext ?_ ?_⟩
        · rw [h]; simp [pow_two]
        · simp [pow_two, this]
    change Nat.card (DualNumber (ZMod 2) ⧸ wp (DualNumber (ZMod 2))) = 2
    rw [hk, Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective φ (fun t => ⟨TrivSqZeroExt.inl t, rfl⟩)).toEquiv]
    simp
  · rw [← Nat.card_congr (Equiv.ofBijective _ ⟨g_inj, g_surj⟩)]; simp
  · intro h
    exact nonsq (m := 2) (by push_cast; exact h) (by decide)
  · have : Fintype.card (Fin 2 × Fin 2 × Fin 4) = 16 := by simp
    exact ⟨_, e_inj.comp (Fintype.equivFinOfCardEq this).symm.injective⟩
