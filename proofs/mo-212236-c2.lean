import OMAStatements.S_mo_212236_c2
import Mathlib

namespace MO212236C2
open OMA.S_mo_212236_c2

theorem arg_exp (a : ℝ) (h1 : -Real.pi < a) (h2 : a ≤ Real.pi) :
    Complex.arg (Complex.exp (a * Complex.I)) = a := by
  rw [Complex.arg_exp_mul_I, toIocMod_eq_self]
  constructor <;> linarith

theorem key (ℓ : ℝ) (u : ℝ → ℝ) (hℓ : 0 < ℓ) (hℓ2 : ℓ ≤ 2 * Real.pi)
    (hc : ∀ θ₀ : ℝ, ∀ z ∈ sector (ℓ / 4), ∀ w ∈ sector (ℓ / 4), ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      t * chart u θ₀ z + (1 - t) * chart u θ₀ w ≤ chart u θ₀ (t • z + (1 - t) • w))
    (θ : ℝ) :
    (u (θ + ℓ / 6) + u (θ - ℓ / 6)) / 2 ≤ Real.cos (ℓ / 6) * u θ := by
  set a := ℓ / 6 with ha
  have hpi := Real.pi_pos
  have ha0 : 0 < a := by positivity
  have ha1 : a < Real.pi := by linarith
  have hcos : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hz : Complex.exp (a * Complex.I) ∈ sector (ℓ / 4) := by
    refine ⟨Complex.exp_ne_zero _, ?_⟩
    rw [arg_exp a (by linarith) (by linarith), abs_of_pos ha0]; linarith
  have hw : Complex.exp ((-a : ℝ) * Complex.I) ∈ sector (ℓ / 4) := by
    refine ⟨Complex.exp_ne_zero _, ?_⟩
    rw [arg_exp (-a) (by linarith) (by linarith), abs_neg, abs_of_pos ha0]; linarith
  have h := hc θ _ hz _ hw (1 / 2) (by norm_num) (by norm_num)
  have hmid : (1 / 2 : ℝ) • Complex.exp (a * Complex.I) + (1 - 1 / 2 : ℝ) •
      Complex.exp ((-a : ℝ) * Complex.I) = (Real.cos a : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos]
    simp only [Complex.real_smul]
    push_cast
    ring_nf
  unfold chart at h
  rw [hmid, arg_exp a (by linarith) (by linarith), arg_exp (-a) (by linarith) (by linarith),
    Complex.arg_ofReal_of_nonneg hcos.le, Complex.norm_exp_ofReal_mul_I,
    Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcos] at h
  simp only [add_zero, ← sub_eq_add_neg] at h
  linarith

end MO212236C2

theorem OMA.solution : type_of% @OMA.S_mo_212236_c2.main := by
  intro ℓ u hℓ hℓ2 hper hc hnn θ
  have K := MO212236C2.key ℓ u hℓ hℓ2 hc
  set a := ℓ / 6 with ha
  have hpi := Real.pi_pos
  have hcos1 : Real.cos a < 1 := by
    have : Real.cos a < Real.cos 0 :=
      Real.cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl (by linarith) (by positivity)
    simpa using this
  have hp : ∀ k : ℕ, u (θ + k * a) = u (θ + (k + 6 : ℕ) * a) := by
    intro k
    have : θ + ((k + 6 : ℕ) : ℝ) * a = (θ + k * a) + ℓ := by push_cast; rw [ha]; ring
    rw [this, hper]
  have e : ∀ k : ℕ, (u (θ + (k + 1 : ℕ) * a + a) + u (θ + (k + 1 : ℕ) * a - a)) / 2 ≤
      Real.cos a * u (θ + (k + 1 : ℕ) * a) := fun k => K _
  have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3; have e4 := e 4; have e5 := e 5
  have p0 := hp 0
  have p1 := hp 1
  push_cast at e0 e1 e2 e3 e4 e5 p0 p1
  ring_nf at e0 e1 e2 e3 e4 e5 p0 p1 ⊢
  have n1 := hnn (θ + a); have n2 := hnn (θ + a * 2); have n3 := hnn (θ + a * 3)
  have n4 := hnn (θ + a * 4); have n5 := hnn (θ + a * 5); have n6 := hnn (θ + a * 6)
  have n0 := hnn θ
  have hS : (u (θ + a) + u (θ + a * 2) + u (θ + a * 3) + u (θ + a * 4) + u (θ + a * 5)
      + u (θ + a * 6)) * (1 - Real.cos a) ≤ 0 := by nlinarith
  have hS0 : u (θ + a) + u (θ + a * 2) + u (θ + a * 3) + u (θ + a * 4) + u (θ + a * 5)
      + u (θ + a * 6) ≤ 0 := by
    by_contra hcon
    rw [not_le] at hcon
    have := mul_pos hcon (by linarith : (0:ℝ) < 1 - Real.cos a)
    linarith
  have : u θ = u (θ + a * 6) := by simpa using p0
  linarith
