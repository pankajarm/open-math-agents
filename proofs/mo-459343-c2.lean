import OMAStatements.S_mo_459343_c2
import Mathlib

namespace W5_459343

lemma key (a b c N x y : ℕ) (hc : 0 < c) (hN : 0 < N) (hx : x ∣ N) (hy : y ∣ N)
    (h : (a : ℤ) * x - b * y = c) : x * y ≤ c * N := by
  have hg : Nat.gcd x y ∣ c := by
    have h1 : ((Nat.gcd x y : ℕ) : ℤ) ∣ (c : ℤ) := by
      rw [← h]
      exact dvd_sub (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left x y)) _)
        (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right x y)) _)
    exact Int.natCast_dvd_natCast.mp h1
  have hl : Nat.lcm x y ≤ N := Nat.le_of_dvd hN (Nat.lcm_dvd hx hy)
  rw [← Nat.gcd_mul_lcm x y]
  exact Nat.mul_le_mul (Nat.le_of_dvd hc hg) hl

end W5_459343

open W5_459343 OMA.S_mo_459343_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_459343_c2.main := by
  refine ⟨key, ?_⟩
  intro a b c hc θ C hθ hC
  set e : ℝ := 2 * θ - 1 with he
  have he0 : 0 < e := by rw [he]; linarith
  set M : ℝ := (c : ℝ) / (C * C) with hM
  have hM0 : 0 < M := by rw [hM]; have : (0:ℝ) < c := by exact_mod_cast hc
                         positivity
  set N0 : ℝ := M ^ e⁻¹ with hN0
  refine ⟨⌈N0⌉₊ * ⌈N0⌉₊, fun N hN => ?_⟩
  by_cases hE : (sols a b c N C θ).Nonempty
  · obtain ⟨⟨x, y⟩, hp⟩ := hE
    simp only [sols, Finset.mem_filter, Finset.mem_product, Nat.mem_divisors] at hp
    obtain ⟨⟨⟨hx, -⟩, ⟨hy, -⟩⟩, heq, hxC, hyC⟩ := hp
    have hxy := key a b c N x y hc hN hx hy heq
    have hNr : (0:ℝ) < N := by exact_mod_cast hN
    have hpow : (N : ℝ) ^ θ * (N : ℝ) ^ θ = N * (N : ℝ) ^ e := by
      rw [← Real.rpow_add hNr, show θ + θ = 1 + e by rw [he]; ring, Real.rpow_add hNr,
        Real.rpow_one]
    have h1 : C * (N : ℝ) ^ θ * (C * (N : ℝ) ^ θ) ≤ (x : ℝ) * y :=
      mul_le_mul hxC hyC (by positivity) (by positivity)
    have h2 : ((x * y : ℕ) : ℝ) ≤ ((c * N : ℕ) : ℝ) := by exact_mod_cast hxy
    push_cast at h2
    have h3 : C * C * (N * (N : ℝ) ^ e) ≤ c * N := by
      rw [← hpow]; nlinarith
    have h4 : (N : ℝ) ^ e ≤ M := by
      rw [hM, le_div_iff₀ (by positivity)]
      have := le_of_mul_le_mul_right (a := (N:ℝ)) (by nlinarith) hNr
      nlinarith
    have h5 : (N : ℝ) ≤ N0 := by
      rw [hN0]
      have := Real.rpow_le_rpow (by positivity) h4 (le_of_lt (inv_pos.mpr he0))
      rwa [← Real.rpow_mul hNr.le, mul_inv_cancel₀ he0.ne', Real.rpow_one] at this
    have h6 : N ≤ ⌈N0⌉₊ := by exact_mod_cast h5.trans (Nat.le_ceil N0)
    calc (sols a b c N C θ).card ≤ (N.divisors ×ˢ N.divisors).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ = N.divisors.card * N.divisors.card := Finset.card_product _ _
      _ ≤ N * N := Nat.mul_le_mul (Nat.card_divisors_le_self N) (Nat.card_divisors_le_self N)
      _ ≤ ⌈N0⌉₊ * ⌈N0⌉₊ := Nat.mul_le_mul h6 h6
  · rw [Finset.not_nonempty_iff_eq_empty.mp hE]; simp
