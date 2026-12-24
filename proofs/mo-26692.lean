import OMAStatements.S_mo_26692
import Mathlib

open OMA.S_mo_26692

theorem OMA.solution : type_of% @OMA.S_mo_26692.main := by
  have key : ∀ (p n : ℕ) (X : ℂ), 1 ≤ n →
      (X ^ (p ^ (n - 1)) - 1) * phiPow p n X = X ^ (p ^ n) - 1 := by
    intro p n X hn
    have e : phiPow p n X = ∑ j ∈ Finset.range p, (X ^ (p ^ (n - 1))) ^ j := by
      unfold phiPow
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← pow_mul, mul_comm]
    rw [e, mul_geom_sum, ← pow_mul, ← pow_succ, Nat.sub_add_cancel hn]
  have one : ∀ p n : ℕ, phiPow p n 1 = (p : ℂ) := by
    intro p n; simp [phiPow]
  refine ⟨?_, ?_, fun p n X hn => ⟨key p n X hn, one p n⟩, ?_, ?_⟩
  · intro r₁ r₂ hm G L c g hg h1 h2
    have h0 : Filter.Tendsto (fun s : ℂ => s ^ (r₁ + r₂ - 1)) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      have : Filter.Tendsto (fun s : ℂ => s ^ (r₁ + r₂ - 1)) (nhds 0) (nhds (0 ^ (r₁ + r₂ - 1))) :=
        (continuous_pow _).tendsto 0
      rw [zero_pow (by omega)] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h3 := (h1.mul h0).div h2 hg
    rw [mul_zero, zero_div] at h3
    have hL : Filter.Tendsto L (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      refine h3.congr' ?_
      filter_upwards [h2.eventually_ne hg, self_mem_nhdsWithin] with s hs hs0
      have e : s ^ (r₁ + r₂) = s * s ^ (r₁ + r₂ - 1) := by
        rw [← pow_succ']; congr 1; omega
      simp only [Pi.div_apply]
      rw [div_eq_iff hs, e]
      ring
    exact ⟨hL, fun hc => tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds) hL⟩
  · intro r₁ r₂ h
    omega
  · intro p N T hp
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    refine ⟨?_, ?_, ?_⟩
    · unfold pollackPlus
      exact Finset.prod_eq_one fun k _ => by rw [add_zero, one, div_self hp0]
    · unfold pollackMinus
      exact Finset.prod_eq_one fun k _ => by rw [add_zero, one, div_self hp0]
    · induction N with
      | zero => simp [pollackPlus, pollackMinus]
      | succ N ih =>
        have a := key p (2 * N + 1) (1 + T) (by omega)
        have b := key p (2 * (N + 1)) (1 + T) (by omega)
        rw [show 2 * N + 1 - 1 = 2 * N by omega] at a
        rw [show 2 * (N + 1) - 1 = 2 * N + 1 by omega] at b
        rw [← b, ← a, ← ih]
        unfold pollackPlus pollackMinus
        rw [Finset.prod_range_succ, Finset.prod_range_succ,
          show (p : ℂ) ^ (2 * (N + 1)) = (p : ℂ) ^ (2 * N) * (p : ℂ) * (p : ℂ) by
            rw [← pow_succ, ← pow_succ]; congr 1]
        field_simp
  · intro p N n ζ hp hn h1 h2
    have z : phiPow p n ζ = 0 := by
      have := key p n ζ hn
      rw [h1, sub_self] at this
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h2)
    have e : 1 + (ζ - 1) = ζ := by ring
    constructor
    · rintro ⟨k, hk⟩ hN
      unfold pollackPlus
      refine Finset.prod_eq_zero (i := k - 1) (Finset.mem_range.2 (by omega)) ?_
      rw [e, show 2 * (k - 1 + 1) = n by omega, z, zero_div]
    · rintro ⟨k, hk⟩ hN
      unfold pollackMinus
      refine Finset.prod_eq_zero (i := k) (Finset.mem_range.2 (by omega)) ?_
      rw [e, ← hk, z, zero_div]
