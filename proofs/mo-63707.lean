import OMAStatements.S_mo_63707
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_63707.main := by
  intro d g P H f h hg hP hPb hH hf hh
  refine ⟨⟨hP, fun j hj => ?_⟩, fun j hj => ?_, fun m hm => ?_⟩
  · have := hPb j hj
    by_contra hlt
    push Not at hlt
    rcases Nat.lt_or_ge j 2 with h2 | h2
    · interval_cases j <;> simp at this <;> nlinarith
    · obtain ⟨a, rfl⟩ : ∃ a, j = a + 2 := ⟨j - 2, by omega⟩
      have e1 : a + 2 - 1 = a + 1 := by omega
      have e2 : a + 2 - 2 = a := by omega
      rw [e1, e2] at this
      have ha : a ≤ d + 1 := by omega
      have : (a+1)*a ≤ (d+2)*(d+1) := Nat.mul_le_mul (by omega) ha
      nlinarith
  · obtain ⟨k, hk, hk2⟩ := hH j hj
    nlinarith
  · have h1 := hf m hm
    have h2 := hh m hm
    have h3 := hf (m+1) (by omega)
    have hg1 : 1 ≤ g := by nlinarith
    refine ⟨by omega, ?_⟩
    have : (m+1)*(2*g-2) = m*(2*g-2) + (2*g-2) := by ring
    omega
