import OMAStatements.S_mo_173668
import Mathlib

namespace OMA_H_O
open NumberField IsDedekindDomain Matrix.GeneralLinearGroup
open OMA.S_mo_173668 OMA.S_mo_173668.HilbertS

theorem comm {R : Type*} [CommRing R] (a : Rˣ) (g : Matrix.GeneralLinearGroup (Fin 2) R) :
    scalar (Fin 2) a * g = g * scalar (Fin 2) a := by
  apply Units.ext
  exact Matrix.scalar_commute (a : R) (fun r => Commute.all _ _) g.1

theorem modu (F : Type) [Field F] [NumberField F] (q : Place F) (a : (AF F)ˣ)
    (ha : AtPrime q a) : modulus a = (Ideal.absNorm q.asIdeal : ℂ)⁻¹ := by
  unfold modulus
  rw [finprod_eq_single _ q]
  · rw [ha.1, WithZero.log_exp, zpow_neg_one]
  · intro v hv
    rw [ha.2 v hv, map_one, WithZero.log_one, zpow_zero]

theorem nz (F : Type) [Field F] [NumberField F] (q : Place F) :
    (Ideal.absNorm q.asIdeal : ℂ) ≠ 0 := by
  rw [Nat.cast_ne_zero, Ne, Ideal.absNorm_eq_zero_iff]
  exact q.ne_bot
end OMA_H_O

open NumberField IsDedekindDomain Matrix.GeneralLinearGroup
open OMA.S_mo_173668 OMA.S_mo_173668.HilbertS in
theorem OMA.solution : type_of% @OMA.S_mo_173668.main := by
  intro F _ _ _ k hk k₀ hmax hpar d K ψ ω m hm finiteOrder compatible f hf level central q a ha
  have hc := OMA_H_O.comm a
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro y
    constructor
    · rintro ⟨u, hu, v, hv, rfl⟩
      exact ⟨_, Finset.mem_singleton_self _, u * v, K.mul_mem hu hv, by
        rw [mul_assoc, hc v, mul_assoc]⟩
    · rintro ⟨r, hr, u, hu, rfl⟩
      rw [Finset.mem_singleton] at hr
      subst hr
      exact ⟨u, hu, 1, K.one_mem, by rw [mul_one]⟩
  · intro r hr s hs u _ _
    rw [Finset.mem_singleton] at hr hs
    rw [hr, hs]
  · intro D hD θ
    have hform : ∀ r ∈ D, ∃ w ∈ K, r = w * scalar (Fin 2) a := by
      intro r hr
      obtain ⟨u, hu, v, hv, h⟩ := (hD.1 r).2 ⟨r, hr, 1, K.one_mem, (one_mul r).symm⟩
      exact ⟨u * v, K.mul_mem hu hv, by rw [h, mul_assoc, hc v, mul_assoc]⟩
    obtain ⟨r, hr, _⟩ := (hD.1 (scalar (Fin 2) a)).1
      ⟨1, K.one_mem, 1, K.one_mem, by rw [one_mul, mul_one]⟩
    obtain ⟨w, hw, hrw⟩ := hform r hr
    have hDs : D = {r} := by
      apply Finset.eq_singleton_iff_unique_mem.2 ⟨hr, ?_⟩
      intro s hs
      obtain ⟨w', hw', hsw⟩ := hform s hs
      refine hD.2 s hs r hr (w' * w⁻¹) (K.mul_mem hw' (K.inv_mem hw)) ?_
      rw [hsw, hrw]; group
    have hT : ∀ g, hecke D f g = (ψ a : ℂ) * f g := by
      intro g
      unfold hecke
      rw [hDs, Finset.sum_singleton, hrw, mul_inv_rev, ← mul_assoc,
        level _ _ (K.inv_mem hw), ← map_inv, ← OMA_H_O.comm, central, map_inv, inv_inv]
    have hN := OMA_H_O.nz F q
    have hNw := zpow_ne_zero (k₀ + 2*d - 2) hN
    have hψ : (ψ a : ℂ) = (ω a : ℂ) * (Ideal.absNorm q.asIdeal : ℂ) ^ (k₀ + 2*d - 2) := by
      rw [← compatible a, OMA_H_O.modu F q a ha, inv_zpow, mul_assoc, inv_mul_cancel₀ hNw, mul_one]
    constructor
    · intro h
      obtain ⟨g, hg⟩ := Function.ne_iff.1 hf
      have h1 : θ = (ψ a : ℂ) := mul_right_cancel₀ hg ((h g).symm.trans (hT g))
      rw [hψ] at h1
      refine ⟨h1, ?_⟩
      rw [h1, mul_div_cancel_right₀ _ hNw]
      exact finiteOrder a
    · rintro ⟨h, _⟩ g
      rw [hT, h, hψ]
