import OMAStatements.S_mo_510557
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_510557

theorem OMA.solution : type_of% @OMA.S_mo_510557.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro V _ g K hsymm hnd hKK hKg
    have hskew : ∀ u v, g (K u) v = -g (K v) u := by
      intro u v
      calc g (K u) v = g (K u) (K (K v)) := by rw [hKK]
        _ = -g u (K v) := hKg u (K v)
        _ = -g (K v) u := by rw [hsymm]
    refine ⟨hskew, fun u hu => ?_⟩
    have h1 : K u = 0 := hnd (K u) hu
    rw [← hKK u, h1, map_zero]
  · refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [kunnethBetti, bettiS3, Finset.sum_range_succ, Finset.sum_range_zero] <;> norm_num
  · intro Ω _ isForm d int6 hform hleib hstokes hexact ω hω hdω
    obtain ⟨α, hα, hdα⟩ := hexact ω hω hdω
    have hω2 : d (ω * ω) = 0 := by
      rw [hleib (p := 2) hω]
      simp [hdω]
    have h5 : isForm 5 (α * (ω * ω)) := hform (p := 1) (q := 4) hα (hform hω hω)
    have hd5 : d (α * (ω * ω)) = ω * ω * ω := by
      rw [hleib (p := 1) hα]
      simp [hω2, hdα, mul_assoc]
    have h0 : int6 (ω * ω * ω) = 0 := by
      rw [← hd5]
      exact hstokes _ h5
    exact ⟨h0, by rw [h0]; exact lt_irrefl 0⟩
