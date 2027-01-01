import OMAStatements.S_mo_394064_c2
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Field.Subfield.Basic

open scoped ComplexConjugate
open OMA.S_mo_394064_c2

theorem OMA.solution : type_of% @OMA.S_mo_394064_c2.main := by
  intro K σ x realK hx hn
  have signs (τ : ℂ →+* ℂ) (hτ : fixes K τ) :
      τ x = x ∨ τ x = -(x : ℂ) := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [← map_pow, hτ _ hx]
  refine ⟨?_, signs, ?_⟩
  · have invroot (z : ℂ) (n : ℕ) (nz : n ≠ 0) (h : z^n = 1) : conj z = z⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [Complex.conj_mul', Complex.norm_eq_one_of_pow_eq_one h nz]
      simp
    let c : ℂ →+* ℂ := (starRingEnd ℂ)
    have eq : Set.EqOn (c.comp σ) (σ.comp c) (cycl K) := by
      apply RingHom.eqOn_field_closure
      intro z hz
      change conj (σ z) = σ (conj z)
      rcases hz with hz | ⟨n,nz,h⟩
      · rw [(realK z hz).1, (realK z hz).2]
      · rw [invroot z n nz h, map_inv₀, invroot (σ z) n nz (by rw [← map_pow, h, map_one])]
    intro h
    have e : conj (σ x) = σ (conj (x : ℂ)) := eq h
    rw [Complex.conj_ofReal] at e
    obtain ⟨r,hr⟩ := Complex.conj_eq_iff_real.mp e
    rw [map_pow, hr, ← Complex.ofReal_pow, Complex.ofReal_re] at hn
    exact (sq_nonneg r).not_gt hn
  · intro τ υ hτ hυ
    have eq : Set.EqOn (τ.comp υ) (υ.comp τ)
        (Subfield.closure (insert (x : ℂ) (K : Set ℂ))) := by
      apply RingHom.eqOn_field_closure
      intro z hz
      change τ (υ z) = υ (τ z)
      rcases hz with rfl | hz
      · rcases signs τ hτ with t | t <;> rcases signs υ hυ with u | u <;> simp [t,u]
      · rw [hυ _ hz, hτ _ hz, hυ _ hz]
    exact fun z hz => eq hz
