import OMAStatements.S_mo_489671
import Mathlib

namespace OMA.W2689

theorem part1 (A : Type) [CommRing A] [Algebra ℚ A] (br : A → A → A)
    (hs : ∀ a b, br a b = br b a)
    (hd : ∀ a b c, br a (b * c) = b * br a c + c * br a b) :
      (∀ x y z : A,
        br x y * z =
          (-(1 / 2 : ℚ)) • br (x * y) z + (1 / 2 : ℚ) • br (x * z) y + (1 / 2 : ℚ) • br (y * z) x) ∧
      (∀ x₁ x₂ x₃ x₄ : A,
        br (x₁ * x₂ * x₃) x₄ + br (x₁ * x₂ * x₄) x₃ + br (x₁ * x₃ * x₄) x₂ + br (x₂ * x₃ * x₄) x₁ -
          br (x₁ * x₂) (x₃ * x₄) - br (x₁ * x₃) (x₂ * x₄) - br (x₁ * x₄) (x₂ * x₃) = 0) := by
  have hl : ∀ a b c, br (b * c) a = b * br c a + c * br b a := by
    intro a b c
    rw [hs, hd, hs a c, hs a b]
  constructor
  · intro x y z
    have h2 : (2 : A) * algebraMap ℚ A (1 / 2) = 1 := by
      rw [show (2 : A) = algebraMap ℚ A 2 from (map_ofNat (algebraMap ℚ A) 2).symm, ← map_mul]; norm_num
    simp only [Algebra.smul_def, map_neg, hl, hs z y, hs z x, hs y x]
    linear_combination (-(z * br x y)) * h2
  · intro x₁ x₂ x₃ x₄
    simp only [hl, hd, hs x₂ x₁, hs x₃ x₁, hs x₄ x₁, hs x₃ x₂, hs x₄ x₂, hs x₄ x₃]
    ring

open MvPolynomial in
theorem pcomm (i j : Fin 2) (f : MvPolynomial (Fin 2) ℚ) :
    pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp =>
    simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, hp]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> (try simp) <;> (try ring)

open MvPolynomial in
noncomputable def pb (f g : MvPolynomial (Fin 2) ℚ) : MvPolynomial (Fin 2) ℚ :=
  pderiv 0 f * pderiv 1 g - pderiv 1 f * pderiv 0 g

open MvPolynomial in
theorem part2 :
    (∃ (A : Type) (_ : CommRing A) (_ : Algebra ℚ A) (br : A → A → A),
      (∀ a b, br a b = -br b a) ∧
      (∀ a b c, br a (b * c) = b * br a c + c * br a b) ∧
      (∀ a b c, br a (br b c) + br b (br c a) + br c (br a b) = 0) ∧
      ∃ x y z : A, ∀ (c₁ c₂ c₃ : ℚ),
        br x y * z ≠ c₁ • br (x * y) z + c₂ • br (x * z) y + c₃ • br (y * z) x) := by
  refine ⟨MvPolynomial (Fin 2) ℚ, inferInstance, inferInstance, pb, ?_, ?_, ?_, ?_⟩
  · intro a b; simp only [pb]; ring
  · intro a b c; simp only [pb, Derivation.leibniz, smul_eq_mul]; ring
  · intro a b c
    simp only [pb, map_sub, Derivation.leibniz, smul_eq_mul, pcomm 1 0]
    ring
  · refine ⟨X 0, X 1, X 0 + X 1 + X 0 * X 1, ?_⟩
    intro c₁ c₂ c₃ h
    have e1 := congrArg (eval ![1, 0]) h
    have e2 := congrArg (eval ![0, 1]) h
    have e3 := congrArg (eval ![1, 1]) h
    simp [pb, Derivation.leibniz, pderiv_X, smul_eval] at e1 e2 e3
    norm_num at e1 e2 e3
    linarith

theorem aux :
    (∀ (A : Type) [CommRing A] [Algebra ℚ A] (br : A → A → A),
      (∀ a b, br a b = br b a) →
      (∀ a b c, br a (b * c) = b * br a c + c * br a b) →
      (∀ x y z : A,
        br x y * z =
          (-(1 / 2 : ℚ)) • br (x * y) z + (1 / 2 : ℚ) • br (x * z) y + (1 / 2 : ℚ) • br (y * z) x) ∧
      (∀ x₁ x₂ x₃ x₄ : A,
        br (x₁ * x₂ * x₃) x₄ + br (x₁ * x₂ * x₄) x₃ + br (x₁ * x₃ * x₄) x₂ + br (x₂ * x₃ * x₄) x₁ -
          br (x₁ * x₂) (x₃ * x₄) - br (x₁ * x₃) (x₂ * x₄) - br (x₁ * x₄) (x₂ * x₃) = 0)) ∧
    (∃ (A : Type) (_ : CommRing A) (_ : Algebra ℚ A) (br : A → A → A),
      (∀ a b, br a b = -br b a) ∧
      (∀ a b c, br a (b * c) = b * br a c + c * br a b) ∧
      (∀ a b c, br a (br b c) + br b (br c a) + br c (br a b) = 0) ∧
      ∃ x y z : A, ∀ (c₁ c₂ c₃ : ℚ),
        br x y * z ≠ c₁ • br (x * y) z + c₂ • br (x * z) y + c₃ • br (y * z) x) :=
  ⟨fun A _ _ br hs hd => part1 A br hs hd, part2⟩

end OMA.W2689

theorem OMA.solution : type_of% @OMA.S_mo_489671.main := OMA.W2689.aux
