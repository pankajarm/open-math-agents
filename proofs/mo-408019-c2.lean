import OMAStatements.S_mo_408019_c2
import Mathlib

namespace DZ4

theorem sol : type_of% @OMA.S_mo_408019_c2.main := by
  intro G X Y K _ _ _ _ _ β φ ι hι hr t ht hact c hc
  have hcoc : groupCohomology.IsMulCocycle₂ c := by
    intro g h j
    apply hι
    rw [mul_comm, map_mul, map_mul, hc, hc, hact, hc, hc, mul_assoc g h j]
    group
  have htk : ∀ u k, t u * ι k = ι (u • k) * t u := by
    intro u k; rw [hact]; group
  have htt : ∀ u v, t u * t v = ι (c (u, v)) * t (u * v) := by
    intro u v; rw [hc]; group
  have key : groupCohomology.IsMulCoboundary₂ c ↔ ∃ s : G →* X, β.comp s = φ := by
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨MonoidHom.mk' (fun u => (ι (x u))⁻¹ * t u) ?_, ?_⟩
      · intro u v
        have hK : (x (u * v))⁻¹ = (x u)⁻¹ * u • (x v)⁻¹ * c (u, v) := by
          rw [← hx, smul_inv']
          simp only [div_eq_mul_inv, mul_assoc]
          rw [inv_mul_cancel_left, mul_comm _ (x u), inv_mul_cancel_left]
        show (ι (x (u * v)))⁻¹ * t (u * v) = (ι (x u))⁻¹ * t u * ((ι (x v))⁻¹ * t v)
        calc (ι (x (u * v)))⁻¹ * t (u * v) = ι ((x u)⁻¹ * u • (x v)⁻¹ * c (u, v)) * t (u * v) := by
              rw [← hK, map_inv]
          _ = ι (x u)⁻¹ * ι (u • (x v)⁻¹) * (ι (c (u, v)) * t (u * v)) := by
              rw [map_mul, map_mul]; group
          _ = ι (x u)⁻¹ * (t u * ι (x v)⁻¹) * t v := by
              rw [← htt, htk]; group
          _ = (ι (x u))⁻¹ * t u * ((ι (x v))⁻¹ * t v) := by
              rw [map_inv, map_inv]; group
      · ext u
        have hk : β (ι (x u)) = 1 := by
          rw [← MonoidHom.mem_ker, ← hr]; exact ⟨x u, rfl⟩
        show β ((ι (x u))⁻¹ * t u) = φ u
        rw [map_mul, map_inv, hk, ht]; group
    · rintro ⟨s, hs⟩
      have hsk : ∀ u, s u * (t u)⁻¹ ∈ ι.range := by
        intro u
        rw [hr, MonoidHom.mem_ker, map_mul, map_inv, ht]
        have := DFunLike.congr_fun hs u
        simp only [MonoidHom.comp_apply] at this
        rw [this, mul_inv_cancel]
      choose y hy using hsk
      refine ⟨fun u => (y u)⁻¹, fun u v => ?_⟩
      have hK : u • (y v)⁻¹ / (y (u * v))⁻¹ * (y u)⁻¹ = (u • y v)⁻¹ * (y u)⁻¹ * y (u * v) := by
        rw [smul_inv']
        simp only [div_eq_mul_inv, inv_inv]
        simp only [mul_comm, mul_left_comm]
      show u • (y v)⁻¹ / (y (u * v))⁻¹ * (y u)⁻¹ = c (u, v)
      rw [hK]
      apply hι
      rw [map_mul, map_mul, map_inv, map_inv, hact, hy, hy, hy, hc, map_mul s]
      group
  refine ⟨hcoc, ?_⟩
  rw [groupCohomology.H2π_eq_zero_iff, ← key]
  constructor
  · intro h
    exact (groupCohomology.coboundariesOfIsMulCoboundary₂ h).2
  · intro h
    exact groupCohomology.isMulCoboundary₂_of_mem_coboundaries₂ _ h

end DZ4

theorem OMA.solution : type_of% @OMA.S_mo_408019_c2.main := DZ4.sol
