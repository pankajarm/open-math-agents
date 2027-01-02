import OMAStatements.S_mo_76777_c2
import Mathlib

namespace OMA.S_mo_76777_c2

open Polynomial in
theorem f1e : f₁ = X ^ 6 - X ^ 5 - 10 * X ^ 4 + 10 * X ^ 3 + X ^ 2 - X := by rw [f₁]; ring

open Polynomial in
theorem f2e : f₂ = X ^ 6 - 11 * X ^ 4 + 36 * X ^ 2 - 36 := by rw [f₂]; ring

open Polynomial in
theorem sep1 : f₁.Separable := by
  have h : (-3942*X^4 + 2955*X^3 + 26357*X^2 - 17411*X - 1643) * f₁ +
      (657*X^5 - 602*X^4 - 6592*X^3 + 5998*X^2 + 875*X - 384) * derivative f₁ = 384 := by
    rw [f1e]; simp only [derivative_add, derivative_sub, derivative_mul, derivative_X_pow, derivative_X, derivative_one, derivative_ofNat, Nat.cast_ofNat, C_ofNat]; ring
  have h2 : (C (1 / 384 : ℚ)) * (384 : ℚ[X]) = 1 := by
    rw [show (384 : ℚ[X]) = C 384 from rfl, ← C_mul]; norm_num
  exact ⟨C (1 / 384) * (-3942*X^4 + 2955*X^3 + 26357*X^2 - 17411*X - 1643),
    C (1 / 384) * (657*X^5 - 602*X^4 - 6592*X^3 + 5998*X^2 + 875*X - 384), by linear_combination C (1 / 384) * h + h2⟩

open Polynomial in
theorem sep2 : f₂.Separable := by
  have h : (-30*X^4 + 142*X^2 - 4) * f₂ + (5*X^5 - 42*X^3 + 73*X) * derivative f₂ = 144 := by
    rw [f2e]; simp only [derivative_add, derivative_sub, derivative_mul, derivative_X_pow, derivative_X, derivative_one, derivative_ofNat, Nat.cast_ofNat, C_ofNat]; ring
  have h2 : (C (1 / 144 : ℚ)) * (144 : ℚ[X]) = 1 := by
    rw [show (144 : ℚ[X]) = C 144 from rfl, ← C_mul]; norm_num
  exact ⟨C (1 / 144) * (-30*X^4 + 142*X^2 - 4),
    C (1 / 144) * (5*X^5 - 42*X^3 + 73*X), by linear_combination C (1 / 144) * h + h2⟩

theorem norat (q : ℚ) : f₂.eval q ≠ 0 := by
  have h2 : ¬ IsSquare (2 : ℚ) := by norm_num
  have h3 : ¬ IsSquare (3 : ℚ) := by norm_num
  have h6 : ¬ IsSquare (6 : ℚ) := by norm_num
  have e : f₂.eval q = (q ^ 2 - 2) * (q ^ 2 - 3) * (q ^ 2 - 6) := by simp [f₂]
  rw [e]
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
  · exact fun h => h2 ⟨q, by linarith⟩
  · exact fun h => h3 ⟨q, by linarith⟩
  · exact fun h => h6 ⟨q, by linarith⟩

theorem noiso : IsEmpty (Coord f₁ ≃ₐ[ℚ] Coord f₂) := by
  refine ⟨fun e => ?_⟩
  let π : Coord f₁ →ₐ[ℚ] ℚ := AdjoinRoot.liftAlgHom f₁ (Algebra.ofId ℚ ℚ) 0 (by simp [f₁])
  let ψ : Coord f₂ →ₐ[ℚ] ℚ := π.comp e.symm.toAlgHom
  apply norat (ψ (AdjoinRoot.root f₂))
  have h : Polynomial.aeval (AdjoinRoot.root f₂) f₂ = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have h2 := Polynomial.aeval_algHom_apply ψ (AdjoinRoot.root f₂) f₂
  rw [h, map_zero, Polynomial.coe_aeval_eq_eval] at h2
  exact h2

theorem ae1 (x : Qbar) : Polynomial.aeval x f₁ = x * (x - 1) * (x ^ 4 - 10 * x ^ 2 + 1) := by
  simp only [f₁, map_mul, map_sub, map_add, map_pow, Polynomial.aeval_X, map_one, map_ofNat]
theorem ae2 (x : Qbar) : Polynomial.aeval x f₂ = (x ^ 2 - 2) * (x ^ 2 - 3) * (x ^ 2 - 6) := by
  simp only [f₂, map_mul, map_sub, map_pow, Polynomial.aeval_X, map_ofNat]

theorem fin_card (f : Polynomial ℚ) (hf : f.Separable) (n : ℕ) (hn : f.natDegree = n) :
    Finite (points f) ∧ Nat.card (points f) = n := by
  have e : points f ≃ f.rootSet Qbar := Equiv.subtypeEquivRight fun x => by
    rw [Polynomial.mem_rootSet]; exact ⟨fun h => ⟨hf.ne_zero, h⟩, fun h => h.2⟩
  refine ⟨Finite.of_equiv _ e.symm, ?_⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Polynomial.card_rootSet_eq_natDegree hf (IsAlgClosed.splits _), hn]

theorem deg1 : f₁.natDegree = 6 := by rw [f1e]; compute_degree!
theorem deg2 : f₂.natDegree = 6 := by rw [f2e]; compute_degree!

section
variable {E : Type} [Field E] [CharZero E]

open Classical in
/-- Extension by zero. -/
noncomputable def ext0 {f : Polynomial ℚ} (φ : H0 E f) (x : Qbar) : E :=
  if h : Polynomial.aeval x f = 0 then φ ⟨x, h⟩ else 0

theorem ext0_add {f : Polynomial ℚ} (φ ψ : H0 E f) (x : Qbar) : ext0 (φ + ψ) x = ext0 φ x + ext0 ψ x := by
  unfold ext0; split_ifs
  · rfl
  · simp

theorem ext0_smul {f : Polynomial ℚ} (c : E) (φ : H0 E f) (x : Qbar) : ext0 (c • φ) x = c * ext0 φ x := by
  unfold ext0; split_ifs
  · rfl
  · simp

theorem ext0_act {f : Polynomial ℚ} (g : Gal) (φ : H0 E f) (x : Qbar) :
    ext0 (fun y => φ (act g y)) x = ext0 φ (g x) := by
  have h : Polynomial.aeval (g x) f = g (Polynomial.aeval x f) := Polynomial.aeval_algHom_apply g.toAlgHom x f
  unfold ext0
  by_cases h0 : Polynomial.aeval x f = 0
  · rw [dif_pos h0, dif_pos (by rw [h, h0, map_zero])]; rfl
  · rw [dif_neg h0, dif_neg (by rw [h]; exact fun h1 => h0 (g.injective (h1.trans (map_zero g).symm)))]

open Classical in
/-- The transfer map. -/
noncomputable def Tfun (a b : Qbar) (φ : H0 E f₁) (y : Qbar) : E :=
  if y ^ 2 = 2 then ext0 φ (y + b) + ext0 φ (y - b) + ext0 φ 0
  else if y ^ 2 = 3 then ext0 φ (y + a) + ext0 φ (y - a) + ext0 φ 1
  else ext0 φ (a + y / a) + ext0 φ (-a - y / a)

/-- The transfer map as a linear map. -/
noncomputable def Tlin (a b : Qbar) : H0 E f₁ →ₗ[E] H0 E f₂ where
  toFun φ := fun y => Tfun a b φ y.1
  map_add' φ ψ := by
    funext y; simp only [Tfun, ext0_add, Pi.add_apply]; split_ifs <;> ring
  map_smul' c φ := by
    funext y; simp only [Tfun, ext0_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

theorem sq_cases {a c : Qbar} {g : Gal} (n : ℕ) (h : a ^ 2 = n) : g a = a ∨ g a = -a := by
  apply sq_eq_sq_iff_eq_or_eq_neg.1
  rw [← map_pow, h, map_natCast]

theorem Tequiv {a b : Qbar} (ha : a ^ 2 = 2) (hb : b ^ 2 = 3) (g : Gal) (φ : H0 E f₁) (y : Qbar) :
    Tfun a b (fun x => φ (act g x)) y = Tfun a b φ (g y) := by
  have e : ∀ n : ℕ, (g y) ^ 2 = n ↔ y ^ 2 = n := fun n => by
    rw [← map_pow]; exact ⟨fun h => g.injective (h.trans (map_natCast g n).symm), fun h => by rw [h, map_natCast]⟩
  have e2 : (g y) ^ 2 = 2 ↔ y ^ 2 = 2 := by exact_mod_cast e 2
  have e3 : (g y) ^ 2 = 3 ↔ y ^ 2 = 3 := by exact_mod_cast e 3
  have ga : g a = a ∨ g a = -a := sq_cases (c := a) 2 (by exact_mod_cast ha)
  have gb : g b = b ∨ g b = -b := sq_cases (c := a) 3 (by exact_mod_cast hb)
  have n32 : (3 : Qbar) ≠ 2 := by norm_num
  simp only [Tfun, ext0_act, map_add, map_sub, map_neg, map_div₀, map_zero, map_one]
  by_cases h2 : y ^ 2 = 2
  · rw [if_pos h2, if_pos (e2.2 h2)]
    rcases gb with h | h <;> rw [h]
    rw [sub_neg_eq_add, ← sub_eq_add_neg]; ring
  rw [if_neg h2, if_neg (fun h => h2 (e2.1 h))]
  by_cases h3 : y ^ 2 = 3
  · rw [if_pos h3, if_pos (e3.2 h3)]
    rcases ga with h | h <;> rw [h]
    rw [sub_neg_eq_add, ← sub_eq_add_neg]; ring
  · rw [if_neg h3, if_neg (fun h => h3 (e3.1 h))]
    rcases ga with h | h <;> rw [h]
    rw [neg_neg, div_neg, sub_neg_eq_add, ← sub_eq_add_neg]; ring

theorem Tinj {a b : Qbar} (ha : a ^ 2 = 2) (hb : b ^ 2 = 3) : Function.Injective (Tlin (E := E) a b) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro φ hφ
  have ha0 : a ≠ 0 := by rintro rfl; norm_num at ha
  have h : ∀ y : Qbar, (y ^ 2 - 2) * (y ^ 2 - 3) * (y ^ 2 - 6) = 0 → Tfun a b φ y = 0 := fun y hy =>
    congrFun hφ ⟨y, by rw [ae2, hy]⟩
  have n32 : (3 : Qbar) ≠ 2 := by norm_num
  have n62 : (6 : Qbar) ≠ 2 := by norm_num
  have n63 : (6 : Qbar) ≠ 3 := by norm_num
  have h1 := h a (by rw [ha]; ring)
  have h2 := h (-a) (by rw [neg_sq, ha]; ring)
  have h3 := h b (by rw [hb]; ring)
  have h4 := h (-b) (by rw [neg_sq, hb]; ring)
  have hab : (a * b) ^ 2 = 6 := by rw [mul_pow, ha, hb]; norm_num
  have h5 := h (a * b) (by rw [hab]; ring)
  have h6 := h (-(a * b)) (by rw [neg_sq, hab]; ring)
  simp only [Tfun, neg_sq, ha, hb, hab, n32, n62, n63, if_true, if_false, neg_div, mul_div_cancel_left₀ b ha0] at h1 h2 h3 h4 h5 h6
  rw [show b + a = a + b by ring, show b - a = -a + b by ring] at h3
  rw [show -b + a = a - b by ring, show -b - a = -a - b by ring] at h4
  rw [show a + -b = a - b by ring, show -a - -b = -a + b by ring] at h6
  have hA : ext0 φ 0 = 0 := by linear_combination (h1 + h2 - h5 - h6) / 2
  have hB : ext0 φ 1 = 0 := by linear_combination (h3 + h4 - h5 - h6) / 2
  have hpm : ext0 φ (a - b) = 0 := by linear_combination (h1 - hA - h3 + hB + h6) / 2
  have hmp : ext0 φ (-a + b) = 0 := by linear_combination h6 - hpm
  have hpp : ext0 φ (a + b) = 0 := by linear_combination h1 - hA - hpm
  have hmm : ext0 φ (-a - b) = 0 := by linear_combination h5 - hpp
  funext x
  have hx : φ x = ext0 φ x.1 := by unfold ext0; rw [dif_pos x.2]; rfl
  rw [hx]
  have h0 := x.2
  rw [ae1, show x.1 ^ 4 - 10 * x.1 ^ 2 + 1 =
    (x.1 - (a + b)) * (x.1 - (a - b)) * ((x.1 - (-a + b)) * (x.1 - (-a - b))) by
      linear_combination (2 * x.1 ^ 2 - a ^ 2 - 2 + 2 * b ^ 2) * ha + (2 * x.1 ^ 2 + 4 - b ^ 2 - 3) * hb] at h0
  rcases mul_eq_zero.1 h0 with h0 | h0
  · rcases mul_eq_zero.1 h0 with h0 | h0
    · rw [h0]; exact hA
    · rw [sub_eq_zero.1 h0]; exact hB
  · rcases mul_eq_zero.1 h0 with h0 | h0 <;> rcases mul_eq_zero.1 h0 with h0 | h0 <;> rw [sub_eq_zero.1 h0] <;> assumption
end


theorem aux :
    (∀ (l : ℕ) [Fact l.Prime], ∃ T : H0 ℚ_[l] f₁ ≃ₗ[ℚ_[l]] H0 ℚ_[l] f₂,
      ∀ (g : Gal) (φ : H0 ℚ_[l] f₁), T (fun x => φ (act g x)) = fun y => T φ (act g y)) ∧
    f₁.Separable ∧ f₂.Separable ∧
    (∃ q : ℚ, f₁.eval q = 0) ∧ (∀ q : ℚ, f₂.eval q ≠ 0) ∧
    IsEmpty (Coord f₁ ≃ₐ[ℚ] Coord f₂) := by
  refine ⟨fun l _ => ?_, sep1, sep2, ⟨0, by simp [f₁]⟩, norat, noiso⟩
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (2 : Qbar) (show 0 < 2 by norm_num)
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (3 : Qbar) (show 0 < 2 by norm_num)
  obtain ⟨i1, c1⟩ := fin_card f₁ sep1 6 deg1
  obtain ⟨i2, c2⟩ := fin_card f₂ sep2 6 deg2
  have := Fintype.ofFinite (points f₁)
  have := Fintype.ofFinite (points f₂)
  have hr : Module.finrank ℚ_[l] (H0 ℚ_[l] f₁) = Module.finrank ℚ_[l] (H0 ℚ_[l] f₂) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card, c1, c2]
  refine ⟨LinearEquiv.ofInjectiveOfFinrankEq _ (Tinj ha hb) hr, fun g φ => ?_⟩
  funext y
  exact Tequiv ha hb g φ y.1

end OMA.S_mo_76777_c2

theorem OMA.solution : type_of% @OMA.S_mo_76777_c2.main := @OMA.S_mo_76777_c2.aux
