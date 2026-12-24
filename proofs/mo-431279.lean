import OMAStatements.S_mo_431279
import Mathlib

namespace OMA_H_S
open OMA.S_mo_431279

def N (z : R) : ℤ := z.re ^ 2 + 30 * z.im ^ 2

lemma N_mul (x y : R) : N (x * y) = N x * N y := by
  simp [N, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
  ring

lemma unit_of (x : R) (h : N x = 1) : IsUnit x := by
  refine IsUnit.of_mul_eq_one (⟨x.re, -x.im⟩ : R) ?_
  unfold N at h
  ext
  · simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_one]
    linear_combination h
  · simp [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_one]
    ring

lemma irr (z : R) (n : ℤ) (hz : N z = n) (hn : n ≠ 1)
    (h : ∀ a b : ℤ, 0 ≤ a → 0 ≤ b → a * b = n → (∀ x : R, N x = a → ∀ y : R, N y = b → a = 1 ∨ b = 1)) :
    Irreducible z := by
  constructor
  · intro hu
    obtain ⟨w, hw⟩ := hu.exists_right_inv
    have := congrArg N hw
    rw [N_mul, hz] at this
    have h1 : N (1 : R) = 1 := by simp [N, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
    rw [h1] at this
    have h0 : 0 ≤ n := by rw [← hz]; unfold N; positivity
    exact hn (Int.eq_one_of_mul_eq_one_right h0 this)
  · intro a b hab
    have e : N a * N b = n := by rw [← N_mul, ← hab, hz]
    have pos : ∀ x : R, 0 ≤ N x := fun x => by unfold N; positivity
    rcases h _ _ (pos a) (pos b) e a rfl b rfl with h | h
    · exact Or.inl (unit_of _ h)
    · exact Or.inr (unit_of _ h)

lemma rep (x : R) (a : ℤ) (h : N x = a) (ha : a < 30) : ∃ r : ℤ, -5 ≤ r ∧ r ≤ 5 ∧ r ^ 2 = a := by
  unfold N at h
  have : x.im = 0 := by
    by_contra hc
    have : 0 < x.im ^ 2 := by positivity
    nlinarith [sq_nonneg x.re]
  rw [this] at h
  refine ⟨x.re, ?_, ?_, by simpa using h⟩ <;> nlinarith

lemma no (x : R) (a : ℤ) (h : N x = a) (ha : a = 2 ∨ a = 3 ∨ a = 6 ∨ a = 11) : False := by
  obtain ⟨r, h1, h2, h3⟩ := rep x a h (by omega)
  interval_cases r <;> omega

end OMA_H_S

open OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_431279.main := by
  intro p q
  have key : ∀ z : OMA.S_mo_431279.R, N z = 66 → Irreducible z := by
    intro z hz
    refine irr z 66 hz (by norm_num) (fun a b ha hb hab x hx y hy => ?_)
    have h1 : a ≤ 66 := Int.le_of_dvd (by norm_num) ⟨b, hab.symm⟩
    interval_cases a <;> first
      | omega
      | exact (no x _ hx (by omega)).elim
      | exact (no y b hy (by omega)).elim
  refine ⟨?_, ?_, ?_, ?_, ?_, key p (by simp [N, p]), key q (by simp [N, q]), ?_⟩
  · norm_num
  · ext <;> simp [p, q, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]
  · refine irr 2 4 (by simp [N, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]) (by norm_num) (fun a b ha hb hab x hx y hy => ?_)
    have h1 : a ≤ 4 := Int.le_of_dvd (by norm_num) ⟨b, hab.symm⟩
    interval_cases a <;> first
      | omega
      | exact (no x _ hx (by omega)).elim
  · refine irr 3 9 (by simp [N, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]) (by norm_num) (fun a b ha hb hab x hx y hy => ?_)
    have h1 : a ≤ 9 := Int.le_of_dvd (by norm_num) ⟨b, hab.symm⟩
    interval_cases a <;> first
      | omega
      | exact (no x _ hx (by omega)).elim
  · refine irr 11 121 (by simp [N, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]) (by norm_num) (fun a b ha hb hab x hx y hy => ?_)
    have h1 : a ≤ 121 := Int.le_of_dvd (by norm_num) ⟨b, hab.symm⟩
    have h2 : a ∣ 121 := ⟨b, hab.symm⟩
    interval_cases a <;> first
      | omega
      | exact (no x _ hx (by omega)).elim
  · obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (-2 : ℂ) two_pos
    obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq (-3 : ℂ) two_pos
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (-5 : ℂ) two_pos
    refine ⟨u, v, w, hu, hv, hw, ?_⟩
    intro t d
    have ht : t ^ 2 = 6 := by
      simp only [t]; rw [neg_sq, mul_pow, hu, hv]; norm_num
    have h11 : (t + w) * (t - w) = 11 := by linear_combination ht - hw
    refine ⟨?_, ?_, by rw [hu]; norm_num, by rw [hv]; norm_num, h11, ?_, ?_⟩
    · simp only [d]; rw [mul_pow, ht, hw]; norm_num
    · rw [mul_assoc (u^2 * v^2), h11, hu, hv]; norm_num
    · simp only [d]; linear_combination ht
    · simp only [d]; linear_combination ht
