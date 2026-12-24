import OMAStatements.S_mo_344214

namespace OMA.S_mo_344214.Sol6

theorem wit_mem (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p]
    (x : WittVector p k) (hx : x.coeff 0 = 0) : ∃ y : WittVector p k, x = y * p := by
  have h := WittVector.eq_iterate_verschiebung (n := 1) (x := x) (by
    intro i hi; interval_cases i; exact hx)
  obtain ⟨z, hz⟩ := (WittVector.frobenius_bijective p k).2 (x.shift 1)
  refine ⟨z, ?_⟩
  rw [← WittVector.verschiebung_frobenius, hz]
  simpa using h

end OMA.S_mo_344214.Sol6

open OMA.S_mo_344214.Sol6 in
theorem OMA.solution : type_of% @OMA.S_mo_344214.main := by
  intro p _ k _ _ _
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  refine ⟨?_, ?_⟩
  · intro f g hfg
    simp only [OMA.S_mo_344214.phi, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe] at hfg
    refine PowerSeries.ext fun m => ?_
    have := congrArg (PowerSeries.coeff (p * m)) hfg
    rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul,
      PowerSeries.coeff_map, PowerSeries.coeff_map] at this
    exact (WittVector.frobenius_bijective p k).1 this
  · intro f
    set ρ : PowerSeries (WittVector p k) →+* PowerSeries k := PowerSeries.map WittVector.constantCoeff
    have hF : ρ (PowerSeries.map WittVector.frobenius f) = PowerSeries.map (frobenius k p) (ρ f) := by
      refine PowerSeries.ext fun m => ?_
      simp [ρ, PowerSeries.coeff_map, WittVector.coeff_frobenius_charP, frobenius_def]
    have hρ : ρ (f ^ p - OMA.S_mo_344214.phi p k f) = 0 := by
      rw [map_sub, map_pow, sub_eq_zero]
      simp only [OMA.S_mo_344214.phi, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, ρ]
      rw [PowerSeries.map_expand, hF, ← PowerSeries.map_expand]
      exact (MvPowerSeries.map_frobenius_expand (p := p) (hp := hp)).symm
    set g := f ^ p - OMA.S_mo_344214.phi p k f
    have hc : ∀ n, ∃ y : WittVector p k, PowerSeries.coeff n g = y * p := by
      intro n
      apply wit_mem
      have := congrArg (PowerSeries.coeff n) hρ
      simpa [ρ] using this
    choose y hy using hc
    rw [Ideal.mem_span_singleton']
    refine ⟨PowerSeries.mk y, ?_⟩
    ext n
    rw [hy n, ← map_natCast (PowerSeries.C) p, PowerSeries.coeff_mul_C, PowerSeries.coeff_mk]
