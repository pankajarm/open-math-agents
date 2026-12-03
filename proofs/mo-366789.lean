import OMAStatements.S_mo_366789
import Mathlib

open Topology Filter in
theorem OMA.solution : type_of% @OMA.S_mo_366789.main := by
  intro hL
  let J : OMA.S_mo_366789.Jet := ⟨(0, 0), ⟨0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0⟩⟩
  have hV : J ∈ {J : OMA.S_mo_366789.Jet | OMA.S_mo_366789.InV J} := by
    show (0:ℝ) = 0 ∧ (0:ℝ) = 0
    exact ⟨rfl, rfl⟩
  rw [hL] at hV
  obtain ⟨_, U, W, _, _, hev, hU, hW⟩ := hV
  have h1 : (fun p => OMA.S_mo_366789.Dt U p) =ᶠ[𝓝 J.base] W := hev.mono fun p hp => hp.1
  have h2 : OMA.S_mo_366789.Dt (OMA.S_mo_366789.Dt U) J.base = OMA.S_mo_366789.Dt W J.base := by
    show fderiv ℝ (fun p => OMA.S_mo_366789.Dt U p) J.base (1, 0) = fderiv ℝ W J.base (1, 0)
    rw [h1.fderiv_eq]
  have a1 : OMA.S_mo_366789.Dt (OMA.S_mo_366789.Dt U) J.base = 0 := by
    have := congrArg OMA.S_mo_366789.Coords.tt hU
    exact this
  have a2 : OMA.S_mo_366789.Dt W J.base = 1 := by
    have := congrArg OMA.S_mo_366789.Coords.t hW
    exact this
  rw [a1, a2] at h2
  exact zero_ne_one h2

