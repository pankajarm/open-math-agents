import OMAStatements.S_arxiv_2611_23687_c2
import Mathlib

namespace Lane5KF1V2611
open OMA.S_arxiv_2611_23687_c2 Polynomial

lemma L0_eq : L0 = algebraMap (Polynomial CField) Coeff X := (RatFunc.algebraMap_X).symm

lemma cK_eq : cK = algebraMap (Polynomial CField) Coeff (C cc) := by
  rw [cK, RatFunc.algebraMap_C]; rfl

lemma tau_L0 (r : CField) : tau r L0 = L0 + algebraMap CField Coeff r := by
  rw [L0_eq, ← div_one (algebraMap (Polynomial CField) Coeff X),
    ← map_one (algebraMap (Polynomial CField) Coeff)]
  unfold tau
  rw [RatFunc.liftAlgHom_apply_div]
  simp [Polynomial.taylor_X]

lemma tau_cK (r : CField) : tau r cK = cK := (tau r).commutes cc

lemma am_ne {p : Polynomial CField} (hp : p ≠ 0) : algebraMap (Polynomial CField) Coeff p ≠ 0 :=
  (map_ne_zero_iff _ (RatFunc.algebraMap_injective CField)).mpr hp

/-- `Q = τ₋₂ K₂`. -/
noncomputable def Q : Coeff := 16 * L0 ^ 2 + 2 * cK * L0 - 74 * L0 - 3 * cK + 84
noncomputable def Qp : Polynomial CField := C 16 * X ^ 2 + C (2 * cc - 74) * X + C (84 - 3 * cc)

lemma Q_eq : Q = algebraMap (Polynomial CField) Coeff Qp := by
  simp only [Q, Qp, L0_eq, cK_eq, map_add, map_mul, map_pow, map_sub, map_ofNat, RatFunc.algebraMap_C]
  ring

lemma Qp_ne : Qp ≠ 0 := by
  intro h
  have := congrArg (fun p => Polynomial.coeff p 2) h
  simp [Qp] at this

lemma Q_ne : Q ≠ 0 := by rw [Q_eq]; exact am_ne Qp_ne

lemma R_ne : 16 * L0 ^ 2 + 2 * cK * L0 - 10 * L0 + cK ≠ 0 := by
  have h : 16 * L0 ^ 2 + 2 * cK * L0 - 10 * L0 + cK =
      algebraMap (Polynomial CField) Coeff (C 16 * X ^ 2 + C (2 * cc - 10) * X + C cc) := by
    simp only [L0_eq, cK_eq, map_add, map_mul, map_pow, map_sub, map_ofNat, RatFunc.algebraMap_C]
    ring
  rw [h]; apply am_ne
  intro h
  have := congrArg (fun p => Polynomial.coeff p 2) h
  simp at this

lemma L0_ne : L0 ≠ 0 := RatFunc.X_ne_zero

lemma L0_add_ne (a : ℂ) : L0 + (algebraMap ℂ Coeff a) ≠ 0 := by
  have h : L0 + algebraMap ℂ Coeff a = algebraMap (Polynomial CField) Coeff (X + C (algebraMap ℂ CField a)) := by
    simp only [L0_eq, map_add, RatFunc.algebraMap_C]
    rfl
  rw [h]; exact am_ne (Polynomial.X_add_C_ne_zero _)

lemma L0p1 : L0 + 1 ≠ 0 := by simpa using L0_add_ne 1
lemma L0m1 : L0 - 1 ≠ 0 := by simpa [sub_eq_add_neg] using L0_add_ne (-1)


noncomputable def b1s : Coeff := -1 / (2 * (L0 - 1))
noncomputable def Bs : Matrix (Fin 2) (Fin 2) Coeff :=
  !![(8 * L0 + cK - 34) / (4 * (L0 - 1) * Q), 3 / Q; 3 / Q, -(4 * L0 - 6) / Q]

noncomputable def Rr : Coeff := 16 * L0 ^ 2 + 2 * cK * L0 - 10 * L0 + cK

lemma tau1_b1s : tau 1 b1s = -1 / (2 * L0) := by
  simp only [b1s, map_div₀, map_neg, map_one, map_mul, map_sub, map_ofNat, tau_L0]
  ring

lemma tau2_b1s : tau 2 b1s = -1 / (2 * (L0 + 1)) := by
  simp only [b1s, map_div₀, map_neg, map_one, map_mul, map_sub, map_ofNat, tau_L0]
  ring

lemma tau2_Q : tau 2 Q = Rr := by
  simp only [Q, Rr, map_add, map_mul, map_sub, map_pow, map_ofNat, tau_L0, tau_cK]
  ring

lemma tau2_L0m1 : tau 2 (L0 - 1) = L0 + 1 := by
  simp only [map_sub, map_one, map_ofNat, tau_L0]
  ring

lemma tau2_B00 : tau 2 (Bs 0 0) = (8 * L0 + cK - 18) / (4 * (L0 + 1) * Rr) := by
  simp only [Bs, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.empty_val',
    Matrix.cons_val_fin_one]
  rw [map_div₀, map_mul, map_mul, tau2_Q, tau2_L0m1]
  simp only [map_add, map_sub, map_mul, map_ofNat, tau_L0, tau_cK]
  ring

lemma tau2_B01 : tau 2 (Bs 0 1) = 3 / Rr := by
  simp only [Bs, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  rw [map_div₀, tau2_Q, map_ofNat]

lemma tau2_B10 : tau 2 (Bs 1 0) = 3 / Rr := by
  simp only [Bs, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  rw [map_div₀, tau2_Q, map_ofNat]

lemma tau2_B11 : tau 2 (Bs 1 1) = -(4 * L0 + 2) / Rr := by
  simp only [Bs, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  rw [map_div₀, tau2_Q]
  simp only [map_neg, map_sub, map_mul, map_ofNat, tau_L0]
  ring

lemma Rr_ne : Rr ≠ 0 := R_ne

lemma sol : IsP2 b1s Bs := by
  have h0 := L0_ne; have h1 := L0p1; have hR := Rr_ne
  refine ⟨?_, ?_⟩
  · rw [tau1_b1s, shap1]; field_simp; ring
  · intro l e
    fin_cases l <;> fin_cases e <;>
      simp [Fin.sum_univ_two, tau2_b1s, tau2_B00, tau2_B01, tau2_B10, tau2_B11, shap2, t2] <;>
      field_simp <;> (try unfold Rr) <;> ring


lemma tau_inj (r : CField) : Function.Injective (tau r) := (tau r).toRingHom.injective

lemma uniq2 {s00 s01 s10 s11 a b a' b' r0 r1 : Coeff} (hdet : s00 * s11 - s01 * s10 ≠ 0)
    (h1 : a * s00 + b * s10 = r0) (h2 : a * s01 + b * s11 = r1)
    (h1' : a' * s00 + b' * s10 = r0) (h2' : a' * s01 + b' * s11 = r1) : a = a' ∧ b = b' := by
  have ea : (a - a') * (s00 * s11 - s01 * s10) = 0 := by
    linear_combination s11 * h1 - s11 * h1' - s10 * h2 + s10 * h2'
  have eb : (b - b') * (s00 * s11 - s01 * s10) = 0 := by
    linear_combination s00 * h2 - s00 * h2' - s01 * h1 + s01 * h1'
  rcases mul_eq_zero.mp ea with ha | ha
  · rcases mul_eq_zero.mp eb with hb | hb
    · exact ⟨sub_eq_zero.mp ha, sub_eq_zero.mp hb⟩
    · exact absurd hb hdet
  · exact absurd ha hdet

lemma det_ne : shap2 0 0 * shap2 1 1 - shap2 0 1 * shap2 1 0 ≠ 0 := by
  have h : shap2 0 0 * shap2 1 1 - shap2 0 1 * shap2 1 0 = 2 * L0 * Rr := by
    simp [shap2, Rr]; ring
  rw [h]
  exact mul_ne_zero (mul_ne_zero two_ne_zero L0_ne) Rr_ne

lemma uniq (b1 : Coeff) (B : Matrix (Fin 2) (Fin 2) Coeff) (h : IsP2 b1 B) : b1 = b1s ∧ B = Bs := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨s1, s2⟩ := sol
  have hb : b1 = b1s := by
    apply tau_inj 1
    have hs : shap1 ≠ 0 := mul_ne_zero two_ne_zero L0_ne
    have : (tau 1 b1 - tau 1 b1s) * shap1 = 0 := by linear_combination h1 - s1
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hs)
  subst hb
  refine ⟨rfl, ?_⟩
  have row : ∀ l : Fin 2, tau 2 (B l 0) = tau 2 (Bs l 0) ∧ tau 2 (B l 1) = tau 2 (Bs l 1) := by
    intro l
    have a0 := h2 l 0; have a1 := h2 l 1; have c0 := s2 l 0; have c1 := s2 l 1
    simp only [Fin.sum_univ_two] at a0 a1 c0 c1
    exact uniq2 (s00 := shap2 0 0) (s01 := shap2 0 1) (s10 := shap2 1 0) (s11 := shap2 1 1)
      (r0 := -((if l = 0 then 1 else 0) + tau 2 b1s * t2 l 0))
      (r1 := -((if l = 1 then 1 else 0) + tau 2 b1s * t2 l 1)) det_ne
      (by linear_combination a0) (by linear_combination a1) (by linear_combination c0)
      (by linear_combination c1)
  ext l m
  fin_cases m
  · exact tau_inj 2 (row l).1
  · exact tau_inj 2 (row l).2


lemma D2_eq : D2 = (L0 - 1) * Q := by
  simp only [D2, K1, K2, Q, map_add, map_mul, map_sub, map_pow, map_ofNat, map_neg, map_one, tau_L0,
    tau_cK]
  ring

lemma polyAt_X : polyAt X = L0 := by simp [polyAt]
lemma polyAt_cX : polyAt (C X) = cK := by
  simp [polyAt, cK, cc, RatFunc.algebraMap_X]

lemma polyAt_C (a : ℂ) : polyAt (C (C a)) = algebraMap ℂ Coeff a := by
  simp only [polyAt, eval₂_C, RingHom.comp_apply, RatFunc.algebraMap_C]
  rfl

noncomputable def Qpp : Polynomial (Polynomial ℂ) := 16 * X ^ 2 + 2 * C X * X - 74 * X - 3 * C X + 84

lemma polyAt_Qpp : polyAt Qpp = Q := by
  simp only [Qpp, polyAt, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, eval₂_ofNat]
  simp only [RingHom.comp_apply, RatFunc.algebraMap_X, Q, cK, cc]

lemma int_b1 : D2 * b1s = polyAt (C (C (-1 / 2)) * Qpp) := by
  rw [polyAt, eval₂_mul, ← polyAt, ← polyAt, polyAt_Qpp, polyAt_C, D2_eq, b1s]
  have := L0m1
  simp only [map_div₀, map_neg, map_one, map_ofNat]
  try field_simp

lemma int_B (l m : Fin 2) : ∃ p, D2 * Bs l m = polyAt p := by
  have h1 := L0m1; have hQ := Q_ne
  rw [D2_eq]
  fin_cases l <;> fin_cases m
  · refine ⟨C (C (1 / 4)) * (8 * X + C X - 34), ?_⟩
    rw [polyAt, eval₂_mul, ← polyAt, polyAt_C]
    simp only [eval₂_add, eval₂_sub, eval₂_mul, eval₂_X, eval₂_C, eval₂_ofNat]
    simp only [RingHom.comp_apply, RatFunc.algebraMap_X, cK, cc, Bs, map_div₀, map_one, map_ofNat]
    simp
    try field_simp
    try ring
  · refine ⟨3 * (X - 1), ?_⟩
    simp only [polyAt, eval₂_mul, eval₂_sub, eval₂_X, eval₂_one, eval₂_ofNat]
    simp [Bs]
    field_simp
  · refine ⟨3 * (X - 1), ?_⟩
    simp only [polyAt, eval₂_mul, eval₂_sub, eval₂_X, eval₂_one, eval₂_ofNat]
    simp [Bs]
    field_simp
  · refine ⟨-((X - 1) * (4 * X - 6)), ?_⟩
    simp only [polyAt, eval₂_neg, eval₂_mul, eval₂_sub, eval₂_X, eval₂_one, eval₂_ofNat]
    simp [Bs]
    field_simp
    ring


lemma cc_ne : (26 : CField) - cc ≠ 0 := by
  intro h
  have h' : algebraMap (Polynomial ℂ) CField X = algebraMap (Polynomial ℂ) CField 26 := by
    rw [RatFunc.algebraMap_X, map_ofNat]; unfold cc at h; linear_combination -h
  have h'' := RatFunc.algebraMap_injective ℂ h'
  have := congrArg (fun p => Polynomial.coeff p 1) h''
  simp at this

lemma cop : IsCoprime (X - C 1 : Polynomial CField) Qp := by
  set k : CField := ((26 : CField) - cc)⁻¹ with hk
  have hk1 : k * (26 - cc) = 1 := inv_mul_cancel₀ cc_ne
  have hC : C k * (26 - C cc) = (1 : Polynomial CField) := by
    have := congrArg (C : CField → Polynomial CField) hk1
    simpa [map_mul, map_sub, map_ofNat] using this
  refine ⟨-(C k * (C 16 * X + C (2 * cc - 58))), C k, ?_⟩
  simp only [Qp, map_sub, map_mul, map_ofNat, map_one]
  linear_combination hC

lemma am_X_sub : algebraMap (Polynomial CField) Coeff (X - C 1) = L0 - 1 := by
  simp [L0_eq]

lemma minim (d : Polynomial CField)
    (h1 : ∃ p : Polynomial CField, algebraMap _ Coeff d * b1s = algebraMap _ Coeff p)
    (h2 : ∃ p : Polynomial CField, algebraMap _ Coeff d * Bs 0 1 = algebraMap _ Coeff p) :
    ∃ q : Polynomial CField, algebraMap _ Coeff d = D2 * algebraMap _ Coeff q := by
  obtain ⟨p1, hp1⟩ := h1
  obtain ⟨p2, hp2⟩ := h2
  have hm1 := L0m1; have hQ := Q_ne
  have hA : (X - C 1 : Polynomial CField) ∣ d := by
    have e : algebraMap _ Coeff d = algebraMap _ Coeff (C (-2) * (X - C 1) * p1) := by
      have : algebraMap _ Coeff d = algebraMap _ Coeff d * b1s * (-2 * (L0 - 1)) := by
        rw [b1s]; field_simp
      rw [this, hp1, map_mul, map_mul, am_X_sub, RatFunc.algebraMap_C]
      simp only [map_neg, map_ofNat]; ring
    rw [RatFunc.algebraMap_injective CField e]
    exact ⟨C (-2) * p1, by ring⟩
  have hB : Qp ∣ d := by
    have e : algebraMap _ Coeff d = algebraMap _ Coeff (C (1 / 3) * Qp * p2) := by
      have : algebraMap _ Coeff d = algebraMap _ Coeff d * Bs 0 1 * (Q / 3) := by
        simp only [Bs, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.empty_val', Matrix.cons_val_fin_one]
        field_simp
      rw [this, hp2, map_mul, map_mul, ← Q_eq, RatFunc.algebraMap_C]
      simp only [map_div₀, map_one, map_ofNat]; ring
    rw [RatFunc.algebraMap_injective CField e]
    exact ⟨C (1 / 3) * p2, by ring⟩
  obtain ⟨q, hq⟩ := cop.mul_dvd hA hB
  refine ⟨q, ?_⟩
  rw [hq, map_mul, map_mul, am_X_sub, ← Q_eq, D2_eq]

end Lane5KF1V2611

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_23687_c2.main := by
  open OMA.S_arxiv_2611_23687_c2 Lane5KF1V2611 in
  refine ⟨⟨b1s, Bs, sol⟩, fun b1 B b1' B' h h' => ?_, fun b1 B h => ?_⟩
  · obtain ⟨rfl, rfl⟩ := uniq _ _ h
    obtain ⟨rfl, rfl⟩ := uniq _ _ h'
    exact ⟨rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := uniq _ _ h
    exact ⟨⟨_, int_b1⟩, int_B, fun d h1 h2 => minim d h1 (h2 0 1)⟩
