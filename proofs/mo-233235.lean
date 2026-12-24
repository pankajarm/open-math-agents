import OMAStatements.S_mo_233235
import Mathlib

namespace OMA_H_S
open OMA.S_mo_233235 Complex

lemma key (u v : ℂ) (ε : ℝ) (x : ℂ × ℂ) (h : ∀ y, form u v ε x y = 0) :
    x.1 + (starRingEnd ℂ) v * (v * x.1 + u * x.2) = 0 ∧
    (starRingEnd ℂ) u * (v * x.1 + u * x.2) + ((ε / (1 + normSq v)^2 : ℝ) : ℂ) * x.2 = 0 := by
  have h1 := h (1, 0)
  have h2 := h (I, 0)
  have h3 := h (0, 1)
  have h4 := h (0, I)
  simp [form, area] at h1 h2 h3 h4
  refine ⟨?_, ?_⟩ <;> apply Complex.ext <;> simp [-Complex.ofReal_div, -Complex.ofReal_pow] <;> linarith

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_233235.main := by
  open OMA.S_mo_233235 Complex in
  refine ⟨?_, ?_⟩
  · intro v x
    constructor
    · intro h
      have k := (OMA_H_S.key 0 v 0 x h).1
      simp at k
      have : x.1 * (1 + (normSq v : ℂ)) = 0 := by
        rw [normSq_eq_conj_mul_self]; linear_combination k
      rcases mul_eq_zero.1 this with h0 | h0
      · exact h0
      · have := congrArg Complex.re h0
        simp at this
        linarith [normSq_nonneg v]
    · intro h y
      simp [form, area, h]
  · intro u v ε hε
    constructor
    · intro h
      by_contra hc
      push Not at hc
      obtain ⟨hu, he⟩ := hc
      have e0 : ε = 0 := le_antisymm he hε
      have := h (0, 1) (by intro y; simp [form, area, hu, e0])
      simp at this
    · intro hor x hx
      obtain ⟨k1, k2⟩ := OMA_H_S.key u v ε x hx
      set c : ℝ := ε / (1 + normSq v)^2 with hc
      have hpos : (0:ℝ) < 1 + normSq v := by linarith [normSq_nonneg v]
      have hc0 : 0 ≤ c := by positivity
      set w := v * x.1 + u * x.2 with hw
      -- pair with conj x
      have E : (normSq x.1 : ℂ) + (normSq w : ℂ) + (c:ℂ) * (normSq x.2 : ℂ) = 0 := by
        rw [normSq_eq_conj_mul_self, normSq_eq_conj_mul_self, normSq_eq_conj_mul_self]
        have hcw : (starRingEnd ℂ) w = (starRingEnd ℂ) v * (starRingEnd ℂ) x.1 + (starRingEnd ℂ) u * (starRingEnd ℂ) x.2 := by
          rw [hw]; simp
        rw [hcw]
        linear_combination (starRingEnd ℂ) x.1 * k1 + (starRingEnd ℂ) x.2 * k2 + ((starRingEnd ℂ) v * (starRingEnd ℂ) x.1 + (starRingEnd ℂ) u * (starRingEnd ℂ) x.2) * hw - (starRingEnd ℂ) v * (starRingEnd ℂ) x.1 * hw
      have E' : normSq x.1 + normSq w + c * normSq x.2 = 0 := by exact_mod_cast E
      have a := normSq_nonneg x.1
      have b := normSq_nonneg w
      have d := mul_nonneg hc0 (normSq_nonneg x.2)
      have x1 : x.1 = 0 := normSq_eq_zero.1 (by linarith)
      have w0 : w = 0 := normSq_eq_zero.1 (by linarith)
      have x2 : x.2 = 0 := by
        rcases hor with hu | he
        · rw [hw, x1] at w0
          simpa [hu] using w0
        · have cpos : 0 < c := by positivity
          have : c * normSq x.2 = 0 := by linarith
          rcases mul_eq_zero.1 this with h0 | h0
          · linarith
          · exact normSq_eq_zero.1 h0
      exact Prod.ext x1 x2
