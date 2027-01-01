import OMAStatements.S_mse_3506375_c2
import Mathlib

open OMA.S_mse_3506375_c2

namespace V4_mse3506375

theorem key (m : ℕ) (a b : ℤ → ℤ) (hm : 0 < m)
    (hc : ∀ k : ℤ, 0 ≤ k → k < m → Int.gcd (a k) m = 1) (ℓ : ℕ) :
    ∀ r : ℕ → ℤ, (∀ i, 0 ≤ r i ∧ r i < m) →
      ∃ c : ℤ, ∀ x : ℤ, (∀ i < ℓ, (g m a b)^[i] x % m = r i) ↔ (m : ℤ) ^ ℓ ∣ c - x := by
  induction ℓ with
  | zero => intro r _; exact ⟨0, fun x => by simp⟩
  | succ ℓ ih =>
    intro r hr
    obtain ⟨c', hc'⟩ := ih (fun i => r (i + 1)) (fun i => hr (i + 1))
    have hcop : IsCoprime (a (r 0)) ((m : ℤ) ^ ℓ) :=
      (Int.isCoprime_iff_gcd_eq_one.mpr (hc (r 0) (hr 0).1 (hr 0).2)).pow_right
    obtain ⟨u, v, huv⟩ := hcop
    have hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
    refine ⟨m * (u * (c' - b (r 0))) + r 0, fun x => ?_⟩
    have hx := Int.emod_add_mul_ediv x m
    have hs0 : 0 ≤ x % m := Int.emod_nonneg x hm0
    have hs1 : x % m < m := Int.emod_lt_of_pos x (by exact_mod_cast hm)
    set q := x / m
    set s := x % m
    have split : (∀ i < ℓ + 1, (g m a b)^[i] x % m = r i) ↔
        (s = r 0 ∧ ∀ i < ℓ, (g m a b)^[i] (g m a b x) % m = r (i + 1)) := by
      constructor
      · intro h
        refine ⟨h 0 (by omega), fun i hi => ?_⟩
        have := h (i + 1) (by omega)
        rwa [Function.iterate_succ_apply] at this
      · rintro ⟨h0, h⟩ i hi
        cases i with
        | zero => simpa using h0
        | succ i => rw [Function.iterate_succ_apply]; exact h i (by omega)
    rw [split, pow_succ']
    constructor
    · rintro ⟨h0, h⟩
      have hg : g m a b x = a (r 0) * q + b (r 0) := by
        simp only [g]; rw [← h0]
      have hd : (m : ℤ) ^ ℓ ∣ c' - (a (r 0) * q + b (r 0)) := by rw [← hg]; exact (hc' _).1 h
      have e : m * (u * (c' - b (r 0))) + r 0 - x =
          m * (u * (c' - (a (r 0) * q + b (r 0))) - v * (m : ℤ) ^ ℓ * q) := by
        linear_combination hx - h0 + (m : ℤ) * q * huv
      rw [e]
      exact mul_dvd_mul_left _ (dvd_sub (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_left
        (dvd_mul_left _ _) _))
    · intro h
      have hm1 : (m : ℤ) ∣ m * (u * (c' - b (r 0))) + r 0 - x := dvd_of_mul_right_dvd h
      have hd1 : (m : ℤ) ∣ r 0 - s := by
        have e : r 0 - s = m * (u * (c' - b (r 0))) + r 0 - x - m * (u * (c' - b (r 0)) - q) := by
          linear_combination -hx
        rw [e]; exact dvd_sub hm1 (dvd_mul_right _ _)
      have hab : |r 0 - s| < m := by
        have := hr 0; rw [abs_lt]; constructor <;> omega
      have hr0 : r 0 - s = 0 := Int.eq_zero_of_abs_lt_dvd hd1 hab
      have h0 : s = r 0 := by omega
      refine ⟨h0, (hc' _).2 ?_⟩
      have hg : g m a b x = a (r 0) * q + b (r 0) := by
        simp only [g]; rw [← h0]
      rw [hg]
      have e : m * (u * (c' - b (r 0))) + r 0 - x = m * (u * (c' - b (r 0)) - q) := by
        linear_combination hx - h0
      rw [e] at h
      have h2 : (m : ℤ) ^ ℓ ∣ u * (c' - b (r 0)) - q := (mul_dvd_mul_iff_left hm0).1 h
      have e2 : c' - (a (r 0) * q + b (r 0)) =
          a (r 0) * (u * (c' - b (r 0)) - q) + (m : ℤ) ^ ℓ * (v * (c' - b (r 0))) := by
        linear_combination -(c' - b (r 0)) * huv
      rw [e2]
      exact dvd_add (dvd_mul_of_dvd_right h2 _) (dvd_mul_right _ _)

end V4_mse3506375

theorem OMA.solution : type_of% @OMA.S_mse_3506375_c2.main := by
  intro m a b hm hc ℓ r hr
  obtain ⟨c, hc'⟩ := V4_mse3506375.key m a b hm hc ℓ r hr
  exact ⟨c, fun x => (hc' x).trans Int.modEq_iff_dvd.symm⟩
