import OMAStatements.S_mo_322164
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_322164.main := by
  intro K _ x
  have := x.isPrime
  constructor
  · intro hmax
    let L := LocalSubring.ofPrime x.R x.p
    have hxL : x.R ≤ L.toSubring := LocalSubring.le_ofPrime x.R x.p
    have hmem : ∀ r : x.R, (⟨r, hxL r.2⟩ : L.toSubring) ∈ IsLocalRing.maximalIdeal L.toSubring ↔
        r ∈ x.p := fun r =>
      IsLocalization.AtPrime.to_map_mem_maximal_iff (S := L.toSubring) x.p r
    obtain ⟨B, hsub, hloc⟩ := L.exists_le_valuationSubring
    have hmemB : ∀ s : L.toSubring, (⟨s, hsub s.2⟩ : B.toLocalSubring.toSubring) ∈
        IsLocalRing.maximalIdeal B.toLocalSubring.toSubring ↔
        s ∈ IsLocalRing.maximalIdeal L.toSubring := by
      intro s
      rw [← IsLocalRing.maximalIdeal_comap (Subring.inclusion hsub)]
      rfl
    let y : OMA.S_mo_322164.Pair K :=
      ⟨B.toLocalSubring.toSubring, IsLocalRing.maximalIdeal _, inferInstance⟩
    have hxR : x.R ≤ y.R := fun r hr => hsub (hxL hr)
    have hxy : x.le y := by
      refine ⟨hxR, Ideal.ext fun r => ?_⟩
      rw [Ideal.mem_comap]
      exact (hmemB ⟨r, hxL r.2⟩).trans (hmem r)
    obtain ⟨h2, _⟩ := hmax y hxy
    refine ⟨B, le_antisymm h2 hxR, fun r => ?_⟩
    rw [← hmem r, ← hmemB ⟨r, hxL r.2⟩]
    exact (ValuationSubring.coe_mem_nonunits_iff (A := B) (a := ⟨r, hxR r.2⟩)).symm
  · rintro ⟨A, hA, hp⟩ y ⟨h, hy⟩
    have hyx : y.R ≤ x.R := by
      intro s hs
      by_contra hsx
      have hsA : s ∉ A := by
        intro hs'; apply hsx; rw [← hA]; exact hs'
      have hs0 : s ≠ 0 := by rintro rfl; exact hsx (zero_mem _)
      have hinv : s⁻¹ ∈ A := (A.mem_or_inv_mem s).resolve_left hsA
      have hinvx : s⁻¹ ∈ x.R := by rw [← hA]; exact hinv
      have hnu : s⁻¹ ∈ A.nonunits := by
        rw [ValuationSubring.mem_nonunits_iff]
        refine lt_of_le_of_ne ((A.valuation_le_one_iff _).2 hinv) ?_
        intro he
        apply hsA
        rw [← A.valuation_le_one_iff, ← inv_inv s, map_inv₀, he, inv_one]
      have hpx : (⟨s⁻¹, hinvx⟩ : x.R) ∈ x.p := (hp _).2 hnu
      rw [← hy, Ideal.mem_comap] at hpx
      have h1 : (⟨s, hs⟩ : y.R) * Subring.inclusion h ⟨s⁻¹, hinvx⟩ ∈ y.p :=
        y.p.mul_mem_left _ hpx
      have h2 : (⟨s, hs⟩ : y.R) * Subring.inclusion h ⟨s⁻¹, hinvx⟩ = 1 := by
        apply Subtype.ext
        simp [hs0]
      rw [h2] at h1
      exact y.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
    refine ⟨hyx, Ideal.ext fun t => ?_⟩
    rw [Ideal.mem_comap, ← hy, Ideal.mem_comap]
    rfl

