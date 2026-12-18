import OMAStatements.S_mo_429624
import Mathlib.Tactic

theorem OMA.solution : type_of% @OMA.S_mo_429624.main := by
  intro C P D a b hab d₁ d₂ m hd lies cl hcl regular hreg
  have hset : (fun x => ∃ d, OMA.S_mo_429624.incident a b lies d x ∧
      OMA.S_mo_429624.degree d₁ d₂ m d ≤ 0) = OMA.S_mo_429624.exc (P := P) a b := by
    funext x
    apply propext
    constructor
    · rintro ⟨d, h1, h2⟩
      cases d with
      | none => exact h1
      | some d =>
        exfalso
        have := hd d
        simp only [OMA.S_mo_429624.degree] at h2
        omega
    · intro hx
      exact ⟨none, hx, by simp [OMA.S_mo_429624.degree]⟩
  have hba : ((b, a) : C × C) ≠ (a, b) := by
    intro h
    exact hab (Prod.ext_iff.mp h).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · show cl _ = _
    rw [hset, hcl]
  · refine ⟨Sum.inl ⟨(b, a), hba⟩, ?_⟩
    show ¬ cl _ _
    rw [hset, hcl]
    simp [OMA.S_mo_429624.exc]
  · intro z h1 h2
    refine ⟨?_, ?_, Prod.swap_swap z⟩
    · intro h
      apply h2
      rw [← Prod.swap_swap z, h]
      rfl
    · intro h
      apply h1
      rw [← Prod.swap_swap z, h]
      rfl
  · rintro ⟨f, hf, hne, hsw⟩
    have := hreg f hf hsw (b, a) hba
    exact hne (b, a) hba (by rw [this]; rfl)
