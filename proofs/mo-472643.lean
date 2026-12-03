import OMAStatements.S_mo_472643
import Mathlib

theorem OMA.W245.t5 :
    ∀ (a b c : ℤ) (p ℓ : ℕ),
      Nat.Prime p → 5 ≤ p → Nat.Prime ℓ → ℓ ≠ 2 →
      IsCoprime a b ∧ IsCoprime a c ∧ IsCoprime b c →
      a ^ p + b ^ p + c ^ p = 0 →
      (¬ (ℓ : ℤ) ∣ a * b * c → ¬ (ℓ : ℤ) ∣ (OMA.S_mo_472643.freyCurve a b p).Δ) ∧
      ((ℓ : ℤ) ∣ a * b * c → ¬ (ℓ : ℤ) ∣ (OMA.S_mo_472643.freyCurve a b p).c₄) := by
  intro a b c p ℓ _ _ hℓ h2 ⟨hab, hac, hbc⟩ hsum
  have hP : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ
  have h16 : ∀ x : ℤ, (ℓ : ℤ) ∣ 16 * x → (ℓ : ℤ) ∣ x := by
    intro x hx
    rcases hP.dvd_or_dvd hx with h | h
    · exfalso
      have h' : ℓ ∣ 2 ^ 4 := by exact_mod_cast h
      have := (Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp (hℓ.dvd_of_dvd_pow h')
      exact h2 this
    · exact h
  have hcop : ∀ x y : ℤ, IsCoprime x y → (ℓ : ℤ) ∣ x → (ℓ : ℤ) ∣ y → False := by
    intro x y hxy hx hy
    exact hP.not_isUnit (hxy.isUnit_of_dvd' hx hy)
  have hC : c ^ p = -(a ^ p + b ^ p) := by linear_combination hsum
  have hΔ : (OMA.S_mo_472643.freyCurve a b p).Δ = 16 * (a * b * c) ^ (2 * p) := by
    have : (a * b * c) ^ (2 * p) = (a ^ p) ^ 2 * (b ^ p) ^ 2 * (c ^ p) ^ 2 := by ring
    rw [this, hC]
    simp [OMA.S_mo_472643.freyCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  have hc4 : (OMA.S_mo_472643.freyCurve a b p).c₄
      = 16 * ((a ^ p) ^ 2 + a ^ p * b ^ p + (b ^ p) ^ 2) := by
    simp [OMA.S_mo_472643.freyCurve, WeierstrassCurve.c₄, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄]
    ring
  have hpos : 0 < p := by omega
  constructor
  · intro hn hd
    rw [hΔ] at hd
    exact hn (hP.dvd_of_dvd_pow (h16 _ hd))
  · intro hd hd4
    rw [hc4] at hd4
    have hd4 := h16 _ hd4
    rcases hP.dvd_or_dvd hd with hd | hc
    · rcases hP.dvd_or_dvd hd with ha | hb
      · have haP : (ℓ : ℤ) ∣ a ^ p := dvd_pow ha hpos.ne'
        have : (ℓ : ℤ) ∣ (b ^ p) ^ 2 := by
          have h3 : (b ^ p) ^ 2 = ((a ^ p) ^ 2 + a ^ p * b ^ p + (b ^ p) ^ 2)
              - a ^ p * (a ^ p + b ^ p) := by ring
          rw [h3]; exact dvd_sub hd4 (dvd_mul_of_dvd_left haP _)
        exact hcop a b hab ha (hP.dvd_of_dvd_pow (hP.dvd_of_dvd_pow this))
      · have hbP : (ℓ : ℤ) ∣ b ^ p := dvd_pow hb hpos.ne'
        have : (ℓ : ℤ) ∣ (a ^ p) ^ 2 := by
          have h3 : (a ^ p) ^ 2 = ((a ^ p) ^ 2 + a ^ p * b ^ p + (b ^ p) ^ 2)
              - b ^ p * (a ^ p + b ^ p) := by ring
          rw [h3]; exact dvd_sub hd4 (dvd_mul_of_dvd_left hbP _)
        exact hcop a b hab (hP.dvd_of_dvd_pow (hP.dvd_of_dvd_pow this)) hb
    · have hcP : (ℓ : ℤ) ∣ c ^ p := dvd_pow hc hpos.ne'
      have : (ℓ : ℤ) ∣ a ^ p * b ^ p := by
        have h3 : a ^ p * b ^ p = (c ^ p) ^ 2
            - ((a ^ p) ^ 2 + a ^ p * b ^ p + (b ^ p) ^ 2) := by rw [hC]; ring
        rw [h3]; exact dvd_sub (dvd_pow hcP two_ne_zero) hd4
      rcases hP.dvd_or_dvd this with ha | hb
      · exact hcop a c hac (hP.dvd_of_dvd_pow ha) hc
      · exact hcop b c hbc (hP.dvd_of_dvd_pow hb) hc

theorem OMA.solution : type_of% @OMA.S_mo_472643.main := OMA.W245.t5
