import OMAStatements.S_mo_377119

theorem OMA.solution : type_of% @OMA.S_mo_377119.main := by
  intro A X _ _ _ x G
  constructor
  · rintro ⟨hinj, hsurj⟩ y
    obtain ⟨a, ha⟩ := MulAction.exists_smul_eq A x y
    obtain ⟨⟨g, h⟩, hgh⟩ := hsurj a
    have hh : (h : A) • x = x := MulAction.mem_stabilizer_iff.mp h.2
    have hg1 : (g : A) • x = y := by
      rw [← ha, ← hgh]
      show (g : A) • x = ((g : A) * (h : A)) • x
      rw [mul_smul, hh]
    refine ⟨g, hg1, ?_⟩
    intro g' hg'
    have hst : ((g : A)⁻¹ * (g' : A)) ∈ MulAction.stabilizer A x := by
      rw [MulAction.mem_stabilizer_iff, mul_smul, hg', ← hg1, inv_smul_smul]
    have key := @hinj (g', 1) (g, ⟨(g : A)⁻¹ * (g' : A), hst⟩) (by simp)
    exact (Prod.ext_iff.mp key).1
  · intro hU
    constructor
    · rintro ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ heq
      simp only at heq
      have e1 : (g₁ : A) • x = ((g₁ : A) * (h₁ : A)) • x := by
        rw [mul_smul, MulAction.mem_stabilizer_iff.mp h₁.2]
      have e2 : (g₂ : A) • x = ((g₂ : A) * (h₂ : A)) • x := by
        rw [mul_smul, MulAction.mem_stabilizer_iff.mp h₂.2]
      have hx : (g₁ : A) • x = (g₂ : A) • x := by rw [e1, e2, heq]
      obtain ⟨g, _, hgu⟩ := hU ((g₂ : A) • x)
      have hg1 : g₁ = g := hgu g₁ hx
      have hg2 : g₂ = g := hgu g₂ rfl
      have hg : g₁ = g₂ := hg1.trans hg2.symm
      subst hg
      have : (h₁ : A) = (h₂ : A) := mul_left_cancel heq
      exact Prod.ext rfl (Subtype.ext this)
    · intro a
      obtain ⟨g, hg, _⟩ := hU (a • x)
      have hst : ((g : A)⁻¹ * a) ∈ MulAction.stabilizer A x := by
        rw [MulAction.mem_stabilizer_iff, mul_smul, ← hg, inv_smul_smul]
      exact ⟨⟨g, ⟨(g : A)⁻¹ * a, hst⟩⟩, by simp⟩
