import OMAStatements.S_mo_432722_c2
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

open OMA.S_mo_432722_c2

private theorem slope {K : Type} [Field K] (a b c : K)
    (e : a*c = b^2) (ha : a ≠ 0) :
    ∃! t : K, a*t = b ∧ a*t^2 = c := by
  have eq : a*(b/a) = b := mul_div_cancel₀ _ ha
  refine ⟨b/a, ⟨eq, ?_⟩, ?_⟩
  · apply mul_left_cancel₀ ha
    calc
      a * (a * (b/a)^2) = (a*(b/a))^2 := by ring
      _ = a*c := by rw [eq, e]
  · intro t h
    exact mul_left_cancel₀ ha (h.1.trans eq.symm)

theorem OMA.solution : type_of% @OMA.S_mo_432722_c2.main := by
  intro K _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v
    constructor
    · simp
    · ring
  · intro a b c e
    have left : a ≠ 0 → ∃! t, chart a t = (a,b,c) := by
      intro ha
      simpa [chart] using slope a b c e ha
    have right : c ≠ 0 → ∃! q, second c q = (a,b,c) := by
      intro hc
      simpa [second, and_comm] using slope c b a (by rwa [mul_comm]) hc
    refine ⟨?_, left, right⟩
    by_cases ha : a = 0
    · by_cases hc : c = 0
      · subst a
        subst c
        have hb : b = 0 := by simpa using e.symm
        exact Or.inl ⟨0, by simp [chart, hb]⟩
      · exact Or.inr (right hc).exists
    · exact Or.inl (left ha).exists
  · intro s t ht
    have idt : t * t⁻¹ = 1 := mul_inv_cancel₀ ht
    have h₁ : s*t^2*(t⁻¹)^2 = s := by
      rw [mul_assoc, ← mul_pow, idt]
      simp
    have h₂ : s*t^2*t⁻¹ = s*t := by
      rw [pow_two, ← mul_assoc, mul_assoc (s*t), idt, mul_one]
    simp only [chart, second, h₁, h₂]
  · intro s t
    by_cases hs : s = 0
    · simp [chart, second, hs]
    · simp [chart, second, hs]
