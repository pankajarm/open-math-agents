import OMAStatements.S_mo_231202_c2

open OMA.S_mo_231202_c2

theorem OMA.solution : type_of% @OMA.S_mo_231202_c2.main := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro V W U Z _ _ _ _ _ _ _ _ D F H O lift kill onto
    constructor
    · intro h z
      obtain ⟨v,hv⟩ := h (0,z)
      exact ⟨v,congrArg Prod.snd hv⟩
    · intro h
      rintro ⟨u,z⟩
      obtain ⟨v,hv⟩ := h z
      change H (D v) = z at hv
      obtain ⟨w,hw,he⟩ := onto (u - F (D v))
      have hz : H w = 0 := kill hw
      obtain ⟨a,ha⟩ := lift hw
      exact ⟨a+v,by simp [map_add,ha,he,hz,hv]⟩
  · intro v
    exact ⟨fun h => by simpa [omega] using h 1,fun h t => by simp [omega,h]⟩
  · intro x v
    have h : HasFDerivAt (@Prod.snd ℝ ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) x := hasFDerivAt_snd
    rw [h.fderiv]
    simp [omega]
  · rintro ⟨a,b⟩ ⟨c,d⟩
    constructor
    · intro h
      have hb : b = d := (show Odd 3 by decide).pow_inj.mp h
      exact ⟨c-a,by simp [translate,hb]⟩
    · rintro ⟨t,he⟩
      simpa [translate] using congrArg (fun x : Plane => x.2^3) he
  · intro q
    have h : HasFDerivAt (@Prod.snd ℝ ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) (q,0) := hasFDerivAt_snd
    simpa using h.pow 3
