import OMAStatements.S_mo_126852_c2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_126852_c2

theorem OMA.solution : type_of% @OMA.S_mo_126852_c2.main := by
  intro R inst ord strict a b c d h
  have hd : d = -(a+b+c) := by linarith
  have factor : 2*(a^5+b^5+c^5+d^5) =
      5*(a+b)*(a+c)*(a+d)*(a^2+b^2+c^2+d^2) := by
    rw [hd]
    ring
  have quad : a^2+b^2+c^2+d^2 = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
    constructor
    · intro he
      have ha := sq_nonneg a
      have hb := sq_nonneg b
      have hc := sq_nonneg c
      have hd' := sq_nonneg d
      have zero (x : R) (hx : x^2 = 0) : x = 0 := by
        rw [pow_two] at hx
        exact (mul_eq_zero.mp hx).elim id id
      exact ⟨zero a (by linarith),zero b (by linarith),
        zero c (by linarith),zero d (by linarith)⟩
    · rintro ⟨rfl,rfl,rfl,rfl⟩
      ring
  refine ⟨factor,quad,?_⟩
  constructor
  · intro he
    rw [he,mul_zero,eq_comm] at factor
    simp only [mul_eq_zero] at factor
    rcases factor with (((hf|hab)|hac)|had)|hq
    · norm_num at hf
    · exact .inl ⟨by linarith,by linarith⟩
    · exact .inr (.inl ⟨by linarith,by linarith⟩)
    · exact .inr (.inr ⟨by linarith,by linarith⟩)
    · obtain ⟨ha,hb,hc,hd'⟩ := quad.mp hq
      exact .inl ⟨by linarith,by linarith⟩
  · rintro (⟨ha,hc⟩|⟨ha,hb⟩|⟨ha,hb⟩)
    · rw [ha,hc]
      ring
    · rw [ha,hb]
      ring
    · rw [ha,hb]
      ring
