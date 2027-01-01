import OMAStatements.S_arxiv_2206_04235_c2
import Mathlib

namespace WF04A

open OMA.S_arxiv_2206_04235_c2

/-- Nearest choices from strictly ordered positions are weakly ordered. -/
theorem step_lt (ω : ℤ × ℤ → Bool) (t x x' y y' : ℤ) (hx : x < x')
    (hy : IsNearest ω t x y) (hy' : IsNearest ω t x' y') : y ≤ y' := by
  by_contra h
  push_neg at h
  have h1 := hy.2 y' hy'.1
  have h2 := hy'.2 y hy.1
  rcases abs_cases (y - x) with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
  rcases abs_cases (y' - x) with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
  rcases abs_cases (y' - x') with ⟨e3, _⟩ | ⟨e3, _⟩ <;>
  rcases abs_cases (y - x') with ⟨e4, _⟩ | ⟨e4, _⟩ <;>
  omega

theorem step_left (ω : ℤ × ℤ → Bool) (t x x' y y' : ℤ) (hx : x ≤ x')
    (hy : IsLeftNearest ω t x y) (hy' : IsNearest ω t x' y') : y ≤ y' := by
  rcases lt_or_eq_of_le hx with h | h
  · exact step_lt ω t x x' y y' h hy.1 hy'
  · subst h
    exact hy.2 y' hy'

theorem step_right (ω : ℤ × ℤ → Bool) (t x x' y y' : ℤ) (hx : x ≤ x')
    (hy : IsNearest ω t x y) (hy' : IsRightNearest ω t x' y') : y ≤ y' := by
  rcases lt_or_eq_of_le hx with h | h
  · exact step_lt ω t x x' y y' h hy hy'.1
  · subst h
    exact hy'.2 y hy

end WF04A

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_04235_c2.main := by
  intro ω t₀ l r γ hl hr hγ h0 h0' n
  induction n with
  | zero => exact ⟨h0, h0'⟩
  | succ n ih =>
    refine ⟨?_, ?_⟩
    · exact WF04A.step_left ω _ _ _ _ _ ih.1 (hl n) (hγ n)
    · exact WF04A.step_right ω _ _ _ _ _ ih.2 (hγ n) (hr n)
