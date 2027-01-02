import OMAStatements.S_mo_434419_c2
import Mathlib

namespace MO434419C2

open OMA.S_mo_434419_c2

lemma fixes (K : Type) [Field K] (m : ℤ) (u v : ℕ) (p : K × K) (ht : 1 - mono m u v p ≠ 0) :
    mono m u v (act m u v p) = mono m u v p := by
  obtain ⟨a, b⟩ := p
  simp only [act]
  generalize hT : 1 - mono m u v (a, b) = t at ht ⊢
  simp only [mono]
  rw [mul_pow, mul_pow, ← zpow_natCast (t ^ (-(m * (v : ℤ)))) u, ← zpow_natCast (t ^ (m * (u : ℤ))) v,
    ← zpow_mul, ← zpow_mul]
  have h0 : t ^ (-(m * (v : ℤ)) * (u : ℤ)) * t ^ (m * (u : ℤ) * (v : ℤ)) = 1 := by
    rw [← zpow_add₀ ht]
    have : -(m * (v : ℤ)) * (u : ℤ) + m * (u : ℤ) * (v : ℤ) = 0 := by ring
    rw [this, zpow_zero]
  calc (-1 : K) ^ (m * (u : ℤ) * (v : ℤ)) * (a ^ u * t ^ (-(m * (v : ℤ)) * (u : ℤ))) *
        (b ^ v * t ^ (m * (u : ℤ) * (v : ℤ)))
      = (-1 : K) ^ (m * (u : ℤ) * (v : ℤ)) * a ^ u * b ^ v *
        (t ^ (-(m * (v : ℤ)) * (u : ℤ)) * t ^ (m * (u : ℤ) * (v : ℤ))) := by ring
    _ = _ := by rw [h0, mul_one]

lemma act110 (K : Type) [Field K] (a b : K) : act 1 1 0 (a, b) = (a, b * (1 - a)) := by
  simp [act, mono]

lemma act101 (K : Type) [Field K] (a b : K) : act 1 0 1 (a, b) = (a * (1 - b)⁻¹, b) := by
  simp [act, mono]

lemma act111 (K : Type) [Field K] (a b : K) : act 1 1 1 (a, b) = (a * (1 + a * b)⁻¹, b * (1 + a * b)) := by
  simp [act, mono, sub_eq_add_neg]

lemma pentagon (K : Type) [Field K] (x y : K) (h1 : 1 - y ≠ 0) (h2 : 1 - y + x * y ≠ 0) :
    act 1 0 1 (act 1 1 0 (x, y)) = act 1 1 0 (act 1 1 1 (act 1 0 1 (x, y))) := by
  rw [act110, act101, act101, act111, act110]
  have h3 : 1 - y * (1 - x) ≠ 0 := by
    have : 1 - y * (1 - x) = 1 - y + x * y := by ring
    rw [this]; exact h2
  have h4 : 1 + x * (1 - y)⁻¹ * y ≠ 0 := by
    have : 1 + x * (1 - y)⁻¹ * y = (1 - y + x * y) * (1 - y)⁻¹ := by field_simp
    rw [this]; exact mul_ne_zero h2 (inv_ne_zero h1)
  have e : 1 + x * (1 - y)⁻¹ * y = (1 - y + x * y) / (1 - y) := by field_simp
  rw [e, inv_div]
  have h2' : 1 - y + y * x ≠ 0 := by rwa [mul_comm y x]
  ext
  · simp only
    field_simp
    ring
  · simp only
    field_simp
    ring

end MO434419C2

theorem OMA.solution : type_of% @OMA.S_mo_434419_c2.main :=
  ⟨MO434419C2.fixes, MO434419C2.pentagon⟩
