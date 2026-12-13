import OMAStatements.S_mo_439956
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_439956.main := by
  intro cross conjVec dot cliff
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro v ⟨⟨a0, a2⟩, ⟨a1, a3⟩⟩
    simp only [cliff, cross, conjVec, dot]
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    · simp; ring
    · funext i; fin_cases i <;> simp <;> ring
    · funext i; fin_cases i <;> simp <;> ring
    · simp; ring
  · rintro v ⟨a0, a2⟩ ⟨a1, a3⟩
    simp only [cliff, cross, conjVec, dot]
    constructor
    · refine Prod.ext ?_ ?_
      · simp
      · funext i; fin_cases i <;> simp
    · refine Prod.ext ?_ ?_
      · funext i; fin_cases i <;> simp
      · simp
  · intro A
    exact ((Matrix.mem_specialUnitaryGroup_iff).1 A.2).2
  · rintro D lam ⟨⟨a0, a2⟩, ⟨a1, a3⟩⟩ hlam hψ hD1 hD2 hD
    constructor
    · intro h1
      apply hψ
      simp only [Prod.mk_eq_zero] at h1
      obtain ⟨rfl, rfl⟩ := h1
      have h : (D ![1, 0, 0] ((0, 0), a1, a3)).1 = 0 := hD2 _ (a1, a3)
      rw [hD] at h
      simp only [Prod.smul_fst, smul_eq_zero, hlam, false_or] at h
      simp only [cliff, cross, conjVec, dot] at h
      have h0 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      have hx0 := congrFun h2 0
      have hx1 := congrFun h2 1
      have hx2 := congrFun h2 2
      simp at h0 hx0 hx1 hx2
      have ha1 : a1 = 0 := by
        funext i; fin_cases i <;> simp [h0, hx1, hx2]
      rw [ha1, hx0]; rfl
    · intro h1
      apply hψ
      simp only [Prod.mk_eq_zero] at h1
      obtain ⟨rfl, rfl⟩ := h1
      have h : (D ![1, 0, 0] ((a0, a2), 0, 0)).2 = 0 := hD1 _ (a0, a2)
      rw [hD] at h
      simp only [Prod.smul_snd, smul_eq_zero, hlam, false_or] at h
      simp only [cliff, cross, conjVec, dot] at h
      have h0 := congrArg Prod.snd h
      have h2 := congrArg Prod.fst h
      have hx0 := congrFun h2 0
      have hx1 := congrFun h2 1
      have hx2 := congrFun h2 2
      simp at h0 hx0 hx1 hx2
      have ha2 : a2 = 0 := by
        funext i; fin_cases i <;> simp [h0, hx1, hx2]
      rw [ha2, hx0]; rfl
