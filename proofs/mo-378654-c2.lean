import OMAStatements.S_mo_378654_c2
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

open OMA.S_mo_378654_c2

theorem OMA.solution : type_of% @OMA.S_mo_378654_c2.main := by
  intro K U _ x y
  refine ⟨fun u => ⟨(0, u), rfl⟩, ?_, ?_, ?_⟩
  · intro h k t u
    simp only [tangent]
    ring
  · constructor
    · intro h
      obtain ⟨⟨⟨a,b⟩,u⟩, he⟩ := h (1, fun _ => 0)
      have hn : y*a + x*b = 1 := congrArg Prod.fst he
      by_cases hx : x = 0
      · right
        intro hy
        simp [hx, hy] at hn
      · exact Or.inl hx
    · rintro (hx|hy) ⟨a,u⟩
      · exact ⟨((0,a / x),u), by simp [tangent, mul_div_cancel₀ _ hx]⟩
      · exact ⟨((a / y,0),u), by simp [tangent, mul_div_cancel₀ _ hy]⟩
  · intro hxy h k
    constructor
    · intro he
      rcases hxy with hx | hy
      · refine ⟨h/x, (mul_div_cancel₀ _ hx).symm, ?_⟩
        apply mul_left_cancel₀ hx
        calc
          x*k = -(y*h) := eq_neg_of_add_eq_zero_right he
          _ = -y * (x * (h/x)) := by rw [mul_div_cancel₀ _ hx, neg_mul]
          _ = x * (-y * (h/x)) := by ring
      · refine ⟨-(k/y), ?_, ?_⟩
        · apply mul_left_cancel₀ hy
          calc
            y*h = -(x*k) := eq_neg_of_add_eq_zero_left he
            _ = -(x * (y * (k/y))) := by rw [mul_div_cancel₀ _ hy]
            _ = y * (x * -(k/y)) := by ring
        · rw [neg_mul_neg, mul_div_cancel₀ _ hy]
    · rintro ⟨t,rfl,rfl⟩
      ring
