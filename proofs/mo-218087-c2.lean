import OMAStatements.S_mo_218087_c2
import Mathlib

namespace P218087
open OMA.S_mo_218087_c2

theorem disc (a b : ℂ) : (E a b).Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2) := by
  simp [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem sec12 : IsSection 12 (fun a b => (E a b).Δ) := by
  intro C a b a' b' _ h
  show (E a b).Δ = _ * (E a' b').Δ
  rw [← h, WeierstrassCurve.variableChange_Δ]
  have hu : (C.u : ℂ) ≠ 0 := C.u.ne_zero
  rw [Units.val_inv_eq_inv_val]
  have : ((C.u : ℂ) ^ (12 : ℤ)) = (C.u : ℂ) ^ 12 := by norm_cast
  rw [this]; field_simp

theorem simple (a b : ℂ) (h0 : (a, b) ≠ (0, 0)) (_h : (E a b).Δ = 0) :
    ∃ p q : ℂ, deriv (fun t : ℂ => (E (a + t * p) (b + t * q)).Δ) 0 ≠ 0 := by
  have key : ∀ p q : ℂ, deriv (fun t : ℂ => (E (a + t * p) (b + t * q)).Δ) 0 = -16 * (12 * a ^ 2 * p + 54 * b * q) := by
    intro p q
    simp only [disc]
    have h1 : HasDerivAt (fun t : ℂ => a + t * p) p 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).mul_const p).const_add a
    have h2 : HasDerivAt (fun t : ℂ => b + t * q) q 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).mul_const q).const_add b
    have h3 := (((h1.fun_pow 3).const_mul 4).fun_add ((h2.fun_pow 2).const_mul 27)).const_mul (-16)
    rw [h3.deriv]; push_cast; ring
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by rintro rfl; exact h0 (by rw [ha])
    refine ⟨0, 1, ?_⟩
    rw [key]; simpa using hb
  · refine ⟨1, 0, ?_⟩
    rw [key]; simpa using ha

theorem scale (u : ℂˣ) (a b : ℂ) (ha : (u : ℂ) ^ 4 * a = a) (hb : (u : ℂ) ^ 6 * b = b) :
    (⟨u, 0, 0, 0⟩ : WeierstrassCurve.VariableChange ℂ) • E a b = E a b := by
  have hu : (u : ℂ) ≠ 0 := u.ne_zero
  have h4 : ((u : ℂ)⁻¹) ^ 4 * a = a := by rw [inv_pow, inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ hu), ha]
  have h6 : ((u : ℂ)⁻¹) ^ 6 * b = b := by rw [inv_pow, inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ hu), hb]
  ext <;> simp [E, WeierstrassCurve.variableChange_def, h4, h6, -inv_pow]

theorem twelve (N : ℤ) (F : ℂ → ℂ → ℂ) (hF : IsSection N F) (h0 : ∀ a b, (E a b).Δ ≠ 0 → F a b ≠ 0) : 12 ∣ N := by
  have gen : ∀ (n : ℕ) (_ : n ≠ 0) (a b : ℂ), (E a b).Δ ≠ 0 →
      (∀ u : ℂ, u ^ n = 1 → u ^ 4 * a = a ∧ u ^ 6 * b = b) → (n : ℤ) ∣ N := by
    intro n hn a b hD hu
    have hz := Complex.isPrimitiveRoot_exp n hn
    obtain ⟨e4, e6⟩ := hu _ hz.pow_eq_one
    have := hF ⟨Units.mk0 _ (Complex.exp_ne_zero (2 * Real.pi * Complex.I / n)), 0, 0, 0⟩ a b a b hD (scale _ a b e4 e6)
    have h1 : Complex.exp (2 * Real.pi * Complex.I / n) ^ N = 1 :=
      mul_right_cancel₀ (h0 a b hD) (by rw [one_mul]; exact this.symm)
    exact (hz.zpow_eq_one_iff_dvd N).1 h1
  have h4 := gen 4 (by norm_num) 1 0 (by rw [disc]; norm_num) (fun u hu => by simp [hu])
  have h6 := gen 6 (by norm_num) 0 1 (by rw [disc]; norm_num) (fun u hu => by simp [hu])
  push_cast at h4 h6
  omega

end P218087

theorem OMA.solution : type_of% @OMA.S_mo_218087_c2.main :=
  ⟨P218087.disc, P218087.sec12, P218087.simple, P218087.twelve⟩
