import OMAStatements.S_arxiv_2004_12259_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2004_12259_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2004_12259_c2.main := by
  constructor
  · intro k
    constructor
    · intro h
      have e := h 3 0 1 0
      unfold grad at e
      linarith
    · intro hk a b c d
      have h := mul_nonneg (sub_nonneg.mpr hk)
        (add_nonneg (sq_nonneg (a+c)) (sq_nonneg (b+d)))
      unfold grad
      linarith [sq_nonneg (a-3*c),sq_nonneg (d-3*b)]
  intro t ht
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith [sq_pos_of_ne_zero ht]
  · intro h
    apply ht
    linarith
  · unfold Q
    ring
  · ring
  · ring
  · have e : grad (5/6) (6*t^2) 0 (2*t^2) 0 +
        reaction (5/6) (5*t^2/3) (7*t/3) (-t/3) = 224*t^4/81 := by
      unfold grad reaction
      ring
    rw [e]
    linarith [show 0 < t^4 by
      rw [show 4 = 2*2 from rfl, pow_mul]
      exact sq_pos_of_ne_zero (pow_ne_zero _ ht)]
