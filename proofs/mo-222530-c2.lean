import OMAStatements.S_mo_222530_c2
import Mathlib

namespace W222530

open OMA.S_mo_222530_c2

/-- A `p`-adic unit raised to `φ(p ^ k)` is congruent to `1` modulo `p ^ k`. -/
lemma unit_pow_totient {p : ℕ} [Fact p.Prime] (x : ℚ_[p]) (hx : ‖x‖ = 1) (k : ℕ) :
    ‖x ^ (p ^ k).totient - 1‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
  set u : ℤ_[p]ˣ := PadicInt.mkUnits hx with hu
  have hux : (((u : ℤ_[p])) : ℚ_[p]) = x := rfl
  set t := (p ^ k).totient
  have h1 : PadicInt.toZModPow k (((u ^ t : ℤ_[p]ˣ)) : ℤ_[p]) = 1 := by
    have h := ZMod.pow_totient (Units.map (PadicInt.toZModPow (p := p) k).toMonoidHom u)
    rw [← map_pow] at h
    have h' := congrArg Units.val h
    rw [Units.coe_map, Units.val_one] at h'
    exact h'
  have hmem : (((u ^ t : ℤ_[p]ˣ)) : ℤ_[p]) - 1 ∈ RingHom.ker (PadicInt.toZModPow (p := p) k) := by
    rw [RingHom.mem_ker, map_sub, h1, map_one, sub_self]
  rw [PadicInt.ker_toZModPow] at hmem
  have hn := (PadicInt.norm_le_pow_iff_mem_span_pow _ k).2 hmem
  rw [PadicInt.norm_def] at hn
  have hcast : (((((u ^ t : ℤ_[p]ˣ)) : ℤ_[p]) - 1 : ℤ_[p]) : ℚ_[p]) = x ^ t - 1 := by
    rw [PadicInt.coe_sub, Units.val_pow_eq_pow_val, PadicInt.coe_pow, hux, PadicInt.coe_one]
  rw [hcast] at hn
  exact hn

lemma extends_of_norm_one {p : ℕ} [Fact p.Prime] (c : ℚ_[p]) (hc : ‖c‖ = 1) :
    ExtendsToZhat p c := by
  intro k
  refine ⟨(p ^ k).totient, Nat.totient_pos.2 (pow_pos (Fact.out : p.Prime).pos k), ?_⟩
  intro n
  have hcn : ‖c ^ n‖ = 1 := by rw [norm_zpow, hc, one_zpow]
  have h := unit_pow_totient (c ^ n) hcn k
  have he : c ^ (((p ^ k).totient : ℕ) * n : ℤ) = (c ^ n) ^ (p ^ k).totient := by
    rw [mul_comm, zpow_mul, zpow_natCast]
  rw [he]
  exact h

lemma norm_one_of_extends {p : ℕ} [Fact p.Prime] (c : ℚ_[p]) (hc0 : c ≠ 0)
    (h : ExtendsToZhat p c) : ‖c‖ = 1 := by
  by_contra hne
  obtain ⟨m, hm, hk⟩ := h 1
  have h1 := hk 1
  rw [mul_one, zpow_natCast] at h1
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hlt : (p : ℝ) ^ (-((1 : ℕ) : ℤ)) < 1 := by
    rw [Nat.cast_one, zpow_neg_one]
    exact inv_lt_one_of_one_lt₀ hp
  have hpos : 0 < ‖c‖ := norm_pos_iff.2 hc0
  have hcm : ‖c ^ m‖ ≠ ‖(-1 : ℚ_[p])‖ := by
    rw [norm_pow, norm_neg, norm_one]
    intro heq
    exact hne ((pow_eq_one_iff_of_nonneg hpos.le hm.ne').1 heq)
  have hmax := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hcm
  rw [← sub_eq_add_neg, norm_neg, norm_one] at hmax
  have : (1 : ℝ) ≤ ‖c ^ m - 1‖ := by rw [hmax]; exact le_max_right _ _
  linarith

lemma iff_norm_one {p : ℕ} [Fact p.Prime] (c : ℚ_[p]) (hc0 : c ≠ 0) :
    ExtendsToZhat p c ↔ ‖c‖ = 1 :=
  ⟨norm_one_of_extends c hc0, extends_of_norm_one c⟩

end W222530

theorem OMA.solution : type_of% @OMA.S_mo_222530_c2.main := by
  intro p _
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine ⟨fun c hc => W222530.iff_norm_one c hc, ?_, ?_⟩
  · intro h
    have h1 := W222530.norm_one_of_extends _ hp0 h
    rw [Padic.norm_p] at h1
    have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp
    linarith
  · intro c hc
    refine ⟨-c.valuation, W222530.extends_of_norm_one _ ?_⟩
    have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    rw [norm_mul, norm_zpow, Padic.norm_p, Padic.norm_eq_zpow_neg_valuation hc, inv_zpow',
      ← zpow_add₀ hpR]
    simp
