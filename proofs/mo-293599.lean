import OMAStatements.S_mo_293599
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_293599.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G K CA VA CB VB _ _ _ _ _ _ _ _ _ _ _ _ clA clB
    constructor
    · intro h
      constructor
      · intro v hv
        obtain ⟨c, hc⟩ := h (v, 0) (fun g => by simp [Prod.smul_mk, hv g])
        exact ⟨c.1, by simpa using congrArg Prod.fst hc⟩
      · intro v hv
        obtain ⟨c, hc⟩ := h (0, v) (fun g => by simp [Prod.smul_mk, hv g])
        exact ⟨c.2, by simpa using congrArg Prod.snd hc⟩
    · rintro ⟨hA, hB⟩ v hv
      obtain ⟨a, ha⟩ := hA v.1 (fun g => by simpa using congrArg Prod.fst (hv g))
      obtain ⟨b, hb⟩ := hB v.2 (fun g => by simpa using congrArg Prod.snd (hv g))
      exact ⟨(a, b), by simp [ha, hb]⟩
  · intro G K CX VX CY VY _ _ _ _ _ _ _ _ _ _ _ _ clX clY pull push cpush d hd hpull hc hpp hY v hv
    obtain ⟨c, hc'⟩ := hY (pull v) (fun g => by rw [← hpull, hv g])
    refine ⟨d⁻¹ • cpush c, ?_⟩
    rw [map_smul, hc, hc', hpp, smul_smul, inv_mul_cancel₀ hd, one_smul]
  · intro G K CX VX CE VE _ _ _ _ _ _ _ _ _ _ _ _ clX clE hE
    constructor
    · intro h v hv
      obtain ⟨c, hc⟩ := h (v, 0) (fun g => by simp [Prod.smul_mk, hv g])
      exact ⟨c.1, by simpa using congrArg Prod.fst hc⟩
    · intro hX v hv
      obtain ⟨a, ha⟩ := hX v.1 (fun g => by simpa using congrArg Prod.fst (hv g))
      obtain ⟨b, hb⟩ := hE v.2 (fun g => by simpa using congrArg Prod.snd (hv g))
      exact ⟨(a, b), by simp [ha, hb]⟩
  · intro α P x y h
    induction h with
    | rel _ _ h => exact h
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
