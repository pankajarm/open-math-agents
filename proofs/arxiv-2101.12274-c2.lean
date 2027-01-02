import OMAStatements.S_arxiv_2101_12274_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2101_12274_c2

open Complex

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_12274_c2.main := by
  intro χ unit law
  have loop (k : ℤ) (a : ℂ) (t x h : ℝ) :
      delta χ k a t x h = normSq a * normSq (χ ((k:ℝ)*h) - 1) := by
    have inc : wave χ k a t (x+h) = wave χ k a t x * χ ((k:ℝ)*h) := by
      unfold wave
      rw [show (k:ℝ)*(x+h)-freq k a*t = ((k:ℝ)*x-freq k a*t)+(k:ℝ)*h by ring,
        law, mul_assoc]
    unfold delta
    rw [inc, ← mul_sub_one, normSq_mul]
    simp [wave, unit]
  refine ⟨?_, ?_⟩
  · intro k a t x h
    constructor
    · rw [wave, normSq_mul, unit, mul_one, freq]
      ring
    · rw [loop, loop]
  · intro J n A
    constructor
    · intro init ε hp
      obtain ⟨d,hd,h⟩ := init ε hp
      refine ⟨d,hd,?_⟩
      intro j t x z hz
      rw [loop, ← loop (n j) (A j) 0 0 z]
      exact h j z hz
    · intro flow ε hp
      obtain ⟨d,hd,h⟩ := flow ε hp
      exact ⟨d,hd,fun j z hz => h j 0 0 z hz⟩
