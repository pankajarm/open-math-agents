import OMAStatements.S_mo_229930
import Mathlib
-- Credit: @pankajarm

namespace OMA.X198D

theorem solve : type_of% @OMA.S_mo_229930.main := by
  intro V _ _ T h1 h3 h4 hS1 hS2 hS3 hB1 hB2 hX
  have pol : ∀ x1 x2 x3 y w : V,
      T x1 y x2 x3 w + T x1 y x3 x2 w + T x2 y x1 x3 w + T x2 y x3 x1 w +
        T x3 y x1 x2 w + T x3 y x2 x1 w = 0 := by
    intro x1 x2 x3 y w
    have e0 := hX (x1 + x2 + x3) y w
    have e1 := hX (x1 + x2) y w
    have e2 := hX (x1 + x3) y w
    have e3 := hX (x2 + x3) y w
    have e4 := hX x1 y w
    have e5 := hX x2 y w
    have e6 := hX x3 y w
    simp only [h1, h3, h4] at e0 e1 e2 e3
    linear_combination e0 - e1 - e2 - e3 + e4 + e5 + e6
  intro a b c d e
  linear_combination ((1:ℝ)/12) * hS1 a b c d e +
    ((1:ℝ)/6) * hS2 a b c d e +
    ((-1:ℝ)/6) * hS3 a b c d e +
    ((1:ℝ)/3) * hB1 a b c d e +
    ((1:ℝ)/6) * hB2 a b c d e +
    ((-1:ℝ)/12) * hS1 a b c e d +
    ((-1:ℝ)/3) * hS1 a b d c e +
    ((-1:ℝ)/6) * hS3 a b d c e +
    ((1:ℝ)/12) * hB2 a b d c e +
    ((-1:ℝ)/12) * pol a b d c e +
    ((-1:ℝ)/6) * hS3 a b e c d +
    ((-1:ℝ)/12) * hB2 a b e c d +
    ((1:ℝ)/12) * pol a b e c d +
    ((-1:ℝ)/12) * hB2 a c d b e +
    ((1:ℝ)/12) * pol a c d b e +
    ((1:ℝ)/12) * hB2 a c e b d +
    ((-1:ℝ)/12) * pol a c e b d +
    ((1:ℝ)/6) * hB2 a d e b c +
    ((-1:ℝ)/12) * hS1 b a c d e +
    ((1:ℝ)/12) * hS2 b a c d e +
    ((-1:ℝ)/12) * hS1 b a c e d +
    ((-1:ℝ)/12) * hS1 b a d c e +
    ((-1:ℝ)/12) * hS3 b a d c e +
    ((1:ℝ)/12) * hS1 b a e c d +
    ((1:ℝ)/12) * hS3 b a e c d +
    ((-1:ℝ)/12) * hS1 c a b d e +
    ((-1:ℝ)/12) * hS2 c a b d e +
    ((1:ℝ)/12) * hS1 c a b e d +
    ((1:ℝ)/12) * hS1 c a d b e +
    ((1:ℝ)/12) * hS3 c a d b e +
    ((-1:ℝ)/12) * hS1 c a e b d +
    ((-1:ℝ)/12) * hS3 c a e b d +
    ((-1:ℝ)/12) * hS1 d a b c e +
    ((1:ℝ)/12) * hS1 d a c b e +
    ((-1:ℝ)/6) * hS1 d a e b c +
    ((1:ℝ)/12) * hS2 d a e b c +
    ((-1:ℝ)/12) * hS3 d a e b c +
    ((1:ℝ)/12) * hS3 d a e c b +
    ((1:ℝ)/12) * hS1 e a b c d +
    ((-1:ℝ)/12) * hS1 e a c b d +
    ((-1:ℝ)/12) * hS2 e a d b c +
    ((1:ℝ)/12) * hS3 e a d b c +
    ((-1:ℝ)/12) * hS3 e a d c b

end OMA.X198D

theorem OMA.solution : type_of% @OMA.S_mo_229930.main := OMA.X198D.solve
