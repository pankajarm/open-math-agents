import OMAStatements.S_mo_430794
import Mathlib
-- Credit: @pankajarm

open scoped Pointwise
open PrimeSpectrum

namespace OMA.X430794

theorem minPrimes_eq_orbit (A B G : Type) [CommRing A] [CommRing B] [Algebra A B]
    [IsDomain B] [Group G] [Finite G] [MulSemiringAction G B] [SMulCommClass G A B]
    [Algebra.IsInvariant A B G]
    (p : Ideal A) [p.IsPrime] (P : Ideal B) [hP : P.IsPrime] [hPo : P.LiesOver p] :
    (p.map (algebraMap A B)).minimalPrimes = MulAction.orbit G P := by
  have hint : Algebra.IsIntegral A B := Algebra.IsInvariant.isIntegral A B G
  rw [Algebra.IsInvariant.orbit_eq_primesOver A B G p P]
  ext Q
  constructor
  · intro hQ
    have hQp : Q.IsPrime := hQ.1.1
    have hle : p ≤ Q.under A := Ideal.map_le_iff_le_comap.mp hQ.1.2
    have hPu : P.under A = p := hPo.over.symm
    obtain ⟨Q', hPQ', hQ'p, hQ'u⟩ := Ideal.exists_ideal_over_prime_of_isIntegral
      (Q.under A) P (by
        show P.under A ≤ Q.under A
        rw [hPu]; exact hle)
    obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq A B G Q' Q hQ'u
    have hgP : g • P ∈ p.primesOver B := by
      rw [← Algebra.IsInvariant.orbit_eq_primesOver A B G p P]
      exact ⟨g, rfl⟩
    have hgPle : g • P ≤ Q := by
      rw [hg]; exact Ideal.map_mono hPQ'
    have hgPp : (g • P).IsPrime := hgP.1
    have hmap : p.map (algebraMap A B) ≤ g • P := by
      rw [Ideal.map_le_iff_le_comap]
      have : (g • P).under A = p := hgP.2.over.symm
      exact this.ge
    have hQle : Q ≤ g • P := hQ.2 ⟨hgPp, hmap⟩ hgPle
    have : Q = g • P := le_antisymm hQle hgPle
    rw [this]; exact hgP
  · intro hQ
    have hQp : Q.IsPrime := hQ.1
    have hu : Q.under A = p := hQ.2.over.symm
    have := Ideal.IsIntegral.mem_minimalPrimes_map_under (R := A) Q
    rw [hu] at this
    exact this

end OMA.X430794

theorem OMA.solution : type_of% @OMA.S_mo_430794.main := by
  intro A B G _ _ _ _ _ _ _ _ _ _ _ p _ P _ _
  have hmin := OMA.X430794.minPrimes_eq_orbit A B G p P
  refine ⟨hmin, ?_, ?_⟩
  · have e := Nat.card_congr
      (Ideal.minimalPrimes.equivIrreducibleComponents (p.map (algebraMap A B))).toEquiv
    rw [MulAction.index_stabilizer]
    refine e.symm.trans ?_
    rw [hmin]
    exact Nat.card_coe_set_eq _
  · intro Q _ R _
    refine ⟨(zeroLocus_sup Q R).symm, ?_⟩
    rw [← zeroLocus_sup, zeroLocus_empty_iff_eq_top]
