import OMAStatements.S_oeis_a360581_c2
import Mathlib

open OMA.S_oeis_a360581_c2 PowerSeries

namespace OMA_P_a360581

theorem pow_add_nil {R : Type} [CommRing R] (b d : R) (hd : d * d = 0) :
    ∀ k : ℕ, (b + d) ^ (k + 1) = b ^ (k + 1) + ((k + 1 : ℕ) : R) * b ^ k * d := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih]
    push_cast
    linear_combination ((k : R) + 1) * b ^ k * hd

theorem mul_pow_fix {R : Type} [CommRing R] (d x y : R) (hx : x * d = 0) :
    ∀ k : ℕ, (1 + x * y) ^ k * d = d := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    linear_combination ih + (1 + x * y) ^ k * y * hx

theorem X_dvd_sub_one (F : PowerSeries ℚ) (h : coeff 0 F = 1) : ∃ G, F = 1 + X * G := by
  have : X ∣ F - 1 := by
    rw [X_dvd_iff, map_sub, map_one, ← coeff_zero_eq_constantCoeff_apply, h, sub_self]
  obtain ⟨G, hG⟩ := this
  exact ⟨G, by rw [← hG]; ring⟩

theorem coeff_zero_inv_U (A : PowerSeries ℚ) (k : ℕ) :
    coeff 0 (((1 + X * A ^ k) ^ k)⁻¹ : PowerSeries ℚ) = 1 := by
  rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_inv]
  simp

theorem U_mul_inv (A : PowerSeries ℚ) (k : ℕ) :
    (1 + X * A ^ k) ^ k * ((1 + X * A ^ k) ^ k)⁻¹ = 1 := by
  apply PowerSeries.mul_inv_cancel
  simp

end OMA_P_a360581

open OMA_P_a360581 in
theorem OMA.solution : type_of% @OMA.S_oeis_a360581_c2.main := by
  intro A B hA hB
  by_contra hne
  have hex : ∃ m, coeff m A ≠ coeff m B := by
    by_contra h
    push Not at h
    exact hne (PowerSeries.ext h)
  classical
  set m := Nat.find hex with hm
  have hmA : coeff m A ≠ coeff m B := Nat.find_spec hex
  have hlow : ∀ j < m, coeff j A = coeff j B := fun j hj => by
    have := Nat.find_min hex hj
    push Not at this
    exact this
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exfalso; apply hmA; rw [h, hA.1, hB.1]
    · exact h
  set D := A - B with hD
  have hXD : X ^ m ∣ D := by
    rw [X_pow_dvd_iff]
    intro j hj
    simp [D, hlow j hj]
  obtain ⟨δ, hδ⟩ := hXD
  set I : Ideal (PowerSeries ℚ) := Ideal.span {X ^ (m + 1)}
  set π := Ideal.Quotient.mk I
  have hπX : π (X ^ (m + 1)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have hcoeff : ∀ F G : PowerSeries ℚ, π F = π G → coeff m F = coeff m G := by
    intro F G h
    have h1 : F - G ∈ I := Ideal.Quotient.eq.mp h
    rw [Ideal.mem_span_singleton, X_pow_dvd_iff] at h1
    have := h1 m (by omega)
    rw [map_sub] at this
    linarith
  have hDD : π D * π D = 0 := by
    have : D * D = X ^ (m + 1) * (X ^ (m - 1) * δ * δ) := by
      have e : (X : PowerSeries ℚ) ^ m * X ^ m = X ^ (m + 1) * X ^ (m - 1) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [hδ]; linear_combination δ * δ * e
    rw [← map_mul, this, map_mul, hπX, zero_mul]
  have hXD0 : π X * π D = 0 := by
    have : X * D = X ^ (m + 1) * δ := by rw [hδ]; ring
    rw [← map_mul, this, map_mul, hπX, zero_mul]
  have hAB : π A = π B + π D := by rw [hD, map_sub]; ring
  have hpow : π A ^ (m + 1) = π B ^ (m + 1) + ((m + 1 : ℕ) : _) * π B ^ m * π D := by
    rw [hAB]; exact pow_add_nil _ _ hDD m
  set UA := (1 + X * A ^ (m + 1)) ^ (m + 1)
  set UB := (1 + X * B ^ (m + 1)) ^ (m + 1)
  have hU : π UA = π UB := by
    have key : π X * π A ^ (m + 1) = π X * π B ^ (m + 1) := by
      rw [hpow]; linear_combination ((m + 1 : ℕ) : _) * π B ^ m * hXD0
    simp only [UA, UB, map_pow, map_add, map_mul, map_one]
    rw [key]
  have hinv : π UA⁻¹ = π UB⁻¹ := by
    have h1 : UA * UA⁻¹ = 1 := U_mul_inv A (m + 1)
    have h2 : UB * UB⁻¹ = 1 := U_mul_inv B (m + 1)
    have h1' : π UA * π UA⁻¹ = 1 := by rw [← map_mul, h1, map_one]
    have h2' : π UB * π UB⁻¹ = 1 := by rw [← map_mul, h2, map_one]
    rw [hU] at h1'
    linear_combination π UB⁻¹ * h1' - π UA⁻¹ * h2'
  obtain ⟨B', hB'⟩ := X_dvd_sub_one B hB.1
  obtain ⟨W', hW'⟩ := X_dvd_sub_one (UB⁻¹) (coeff_zero_inv_U B (m + 1))
  have hBD : π B ^ m * π D = π D := by
    rw [hB', map_add, map_one, map_mul]
    exact mul_pow_fix _ _ _ hXD0 m
  have hWD : π UB⁻¹ * π D = π D := by
    rw [hW', map_add, map_one, map_mul]
    simpa using mul_pow_fix _ _ (π W') hXD0 1
  have hE : π (A ^ (m + 1) * UA⁻¹) = π (B ^ (m + 1) * UB⁻¹ + ((m + 1 : ℕ) : _) * D) := by
    rw [map_mul, map_add, map_mul, map_mul, map_pow, map_pow, hpow, hinv, map_natCast]
    linear_combination ((m + 1 : ℕ) : _) * π UB⁻¹ * hBD + ((m + 1 : ℕ) : _) * hWD
  have hc := hcoeff _ _ hE
  rw [hA.2 m hm0, map_add, hB.2 m hm0, ← map_natCast (C (R := ℚ)), coeff_C_mul] at hc
  have hDm : coeff m D ≠ 0 := by
    simp only [D, map_sub]; exact sub_ne_zero.mpr hmA
  have : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  apply hDm
  have h2 : ((m + 1 : ℕ) : ℚ) * coeff m D = 0 := by linarith
  exact (mul_eq_zero.mp h2).resolve_left this
