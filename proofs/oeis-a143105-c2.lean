import OMAStatements.S_oeis_a143105_c2
import Mathlib.Tactic.Ring

open OMA.S_oeis_a143105_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a143105_c2.main := by
  intro R inst x y
  have h₁ : original x y = x^7 + 7*x*y^3 + y^7 + 7*x^3*y*(x^2+2*y) := by
    unfold original
    ring
  have h₂ : first x y = x^7 + 7*x*y^3 + y^7 + 7*x^3*y*(1+y^2) := by
    unfold first
    ring
  have h₃ : 2*original x y =
      2*x^7 + 7*x^5*y + 2*y^7 + 7*x*y*(x^4+4*x^2*y+2*y^2) := by
    unfold original
    ring
  have h₄ : twiceSecond x y = 2*x^7 + 7*x^5*y + 2*y^7 + 7*x*y*(1+y^4) := by
    unfold twiceSecond
    ring
  refine ⟨h₁,h₂,h₃,h₄,?_⟩
  intro h
  have hy : y = 1-x := by rw [← h]; ring
  have hone : original x y = 1 := by
    unfold original
    rw [hy]
    ring
  have he : x^2 + 2*y = 1 + y^2 := by rw [hy]; ring
  have hf : x^4 + 4*x^2*y + 2*y^2 = 1 + y^4 := by rw [hy]; ring
  rw [he,hone] at h₁
  rw [hf,hone,mul_one] at h₃
  exact ⟨hone,h₂.trans h₁.symm,h₄.trans h₃.symm⟩
