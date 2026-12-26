import OMAStatements.S_mo_161736
import Mathlib

namespace OMA_H_O
open Polynomial

variable {p : ℕ} [Fact p.Prime]

lemma toZMod_zero_iff (u : ℤ_[p]) : PadicInt.toZMod u = 0 ↔ ‖u‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]

lemma norm_unit (x : ℚ_[p]) (hx : x ≠ 0) : ‖x * (p : ℚ_[p]) ^ (-x.valuation)‖ = 1 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [norm_mul, Padic.norm_eq_zpow_neg_valuation hx, Padic.norm_p_zpow, neg_neg,
    ← zpow_add₀ hp, neg_add_cancel, zpow_zero]

lemma sq_of_residue (hp : p ≠ 2) (u : ℤ_[p]) (hu : ‖u‖ = 1)
    (h : IsSquare (PadicInt.toZMod u)) : IsSquare u := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨a, rfl⟩ : ∃ a : ℤ_[p], PadicInt.toZMod a = r :=
    ⟨(r.val : ℤ_[p]), by rw [map_natCast, ZMod.natCast_zmod_val]⟩
  have hu0 : PadicInt.toZMod u ≠ 0 := by
    rw [Ne, toZMod_zero_iff, hu]; exact lt_irrefl _
  have ha0 : PadicInt.toZMod a ≠ 0 := by
    intro h; rw [h, mul_zero] at hr; exact hu0 hr
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h')
  have hd : ‖2 * a‖ = 1 := by
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.mp ?_)
    rw [← toZMod_zero_iff, map_mul, map_ofNat]
    exact mul_ne_zero h2 ha0
  have hn : ‖a ^ 2 - u‖ < 1 := by
    rw [← toZMod_zero_iff, map_sub, map_pow, hr]; ring
  obtain ⟨z, hz, -⟩ := hensels_lemma (p := p) (F := (X ^ 2 - C u : ℤ_[p][X])) (a := a) (by
    simpa [hd, one_add_one_eq_two] using hn)
  refine ⟨z, ?_⟩
  have hz' : z ^ 2 - u = 0 := by simpa using hz
  linear_combination -hz'

end OMA_H_O

open OMA_H_O in
theorem OMA.solution : type_of% @OMA.S_mo_161736.main := by
  intro p _ hp x hx
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  constructor
  · rintro ⟨y, rfl⟩
    have hy : y ≠ 0 := left_ne_zero_of_mul hx
    have hv : (y * y).valuation = y.valuation + y.valuation := Padic.valuation_mul hy hy
    let w : ℤ_[p] := ⟨y * (p : ℚ_[p]) ^ (-y.valuation), (norm_unit y hy).le⟩
    refine ⟨⟨_, hv⟩, w * w, ?_, PadicInt.toZMod w, map_mul _ _ _⟩
    rw [PadicInt.coe_mul, hv, neg_add, zpow_add₀ hp0]
    change (y * (p : ℚ_[p]) ^ (-y.valuation)) * (y * (p : ℚ_[p]) ^ (-y.valuation)) = _
    ring
  · rintro ⟨⟨k, hk⟩, u, hu, hs⟩
    have hn : ‖u‖ = 1 := by rw [PadicInt.norm_def, hu]; exact norm_unit x hx
    obtain ⟨z, hz⟩ := sq_of_residue hp u hn hs
    refine ⟨z * (p : ℚ_[p]) ^ k, ?_⟩
    have h1 : x = (u : ℚ_[p]) * (p : ℚ_[p]) ^ x.valuation := by
      rw [hu, mul_assoc, ← zpow_add₀ hp0, neg_add_cancel, zpow_zero, mul_one]
    rw [h1, hk, hz, PadicInt.coe_mul, zpow_add₀ hp0]
    ring
