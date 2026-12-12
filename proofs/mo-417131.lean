import OMAStatements.S_mo_417131
import Mathlib

-- Credit: @pankajarm
theorem OMA.solution : type_of% @OMA.S_mo_417131.main := by
  rintro ⟨V, hV, hdeck, h1, hn⟩
  have hsq : ∀ p, (V p).2 ^ 2 = 1 := fun p => by have := hn p; rw [h1 p] at this; simpa using this
  set c := (V 0).2 with hc
  have hc2 : c * c = 1 := by rw [← sq]; exact hsq 0
  let g : OMA.S_mo_417131.Plane → ℝ := fun p => c * (V p).2
  have hg : Continuous g := continuous_const.mul (continuous_snd.comp hV)
  have g0 : g 0 = 1 := hc2
  have gd : g (OMA.S_mo_417131.deck 0) = -1 := by
    show c * (V (OMA.S_mo_417131.deck 0)).2 = -1
    rw [hdeck]; simp [OMA.S_mo_417131.linearPart, ← hc, hc2]
  have : (0:ℝ) ∈ Set.Icc (g (OMA.S_mo_417131.deck 0)) (g 0) := by rw [g0, gd]; constructor <;> norm_num
  obtain ⟨p, hp⟩ := intermediate_value_univ _ _ hg this
  have h2 := hsq p
  have : c * c * ((V p).2 ^ 2) = 0 := by
    have : g p * g p = 0 := by rw [hp]; ring
    simp only [g] at this; nlinarith [this]
  rw [hc2, h2] at this; norm_num at this
