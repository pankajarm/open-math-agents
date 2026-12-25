import OMAStatements.S_mo_408749
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_408749.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n V _ _ hn
    let f : V →ₗ[ℚ] OMA.S_mo_408749.symInvSub n V :=
      { toFun := fun v => ⟨fun _ => v, fun σ => rfl⟩
        map_add' := fun a b => rfl
        map_smul' := fun a b => rfl }
    have hinj : Function.Injective f := by
      intro a b h
      have := congrArg (fun w : OMA.S_mo_408749.symInvSub n V => w.1 ⟨0, hn⟩) h
      simpa [f] using this
    have hsurj : Function.Surjective f := by
      rintro ⟨w, hw⟩
      refine ⟨w ⟨0, hn⟩, ?_⟩
      apply Subtype.ext
      funext i
      have h := congrFun (hw (Equiv.swap ⟨0, hn⟩ i)) ⟨0, hn⟩
      simp at h
      simp [f]
      exact h.symm
    exact ⟨LinearEquiv.ofBijective f ⟨hinj, hsurj⟩⟩
  · intro V _ _ _
    have h : Module.finrank ℚ (V × ℚ) = Module.finrank ℚ V + 1 := by
      rw [Module.finrank_prod, Module.finrank_self]
    exact ⟨h, fun h22 => by rw [h, h22]⟩
  · intro n V _ _ q hn h0
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro v; simp [OMA.S_mo_408749.bbfExt]
    · simp [OMA.S_mo_408749.bbfExt, h0]
    · have : (2 : ℚ) ≤ n := by exact_mod_cast hn
      simp [OMA.S_mo_408749.bbfExt, h0]
      linarith
    · intro v t; simp [OMA.S_mo_408749.bbfExt]
  · intro L _ B c d g h
    simp only [OMA.S_mo_408749.mukaiPair]
    constructor <;> simp [h] <;> ring
  · intro V _ _ _ φ hφ
    obtain ⟨v, hv⟩ : ∃ v, φ v ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact hφ (LinearMap.ext hc)
    have hs : Function.Surjective φ := by
      intro y
      exact ⟨(y / φ v) • v, by simp [div_mul_cancel₀ _ hv]⟩
    have := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_self] at this
    omega
