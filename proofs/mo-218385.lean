import OMAStatements.S_mo_218385
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_218385 in
theorem l2_ident_x2 {A B C : Type} [Ring A] [StarRing A] [Ring B] [StarRing B] [Ring C]
    [StarRing C] (τA : A → ℂ) (τB : B → ℂ) (τC : C → ℂ) (ιA : A →+* C) (ιB : B →+* C)
    (hsA : ∀ a, ιA (star a) = star (ιA a)) (hsB : ∀ b, ιB (star b) = star (ιB b))
    (hcomm : ∀ a b, ιA a * ιB b = ιB b * ιA a)
    (hτ : ∀ a b, τC (ιA a * ιB b) = τA a * τB b)
    (hA : ∀ a, 0 ≤ (τA (star a * a)).re ∧ (τA (star a * a)).im = 0)
    (hB : ∀ b, 0 ≤ (τB (star b * b)).re ∧ (τB (star b * b)).im = 0)
    (a : A) (b y : B) :
    l2Norm τC ((ιA a * ιB b) * ιB y - ιB y * (ιA a * ιB b)) =
      l2Norm τA a * l2Norm τB (b * y - y * b) := by
  set c := b * y - y * b with hc
  have hX : (ιA a * ιB b) * ιB y - ιB y * (ιA a * ιB b) = ιA a * ιB c := by
    rw [hc, map_sub, map_mul, map_mul, mul_sub, ← mul_assoc, ← mul_assoc, ← mul_assoc,
      ← hcomm a y]
  have hS : star (ιA a * ιB c) * (ιA a * ιB c) = ιA (star a * a) * ιB (star c * c) := by
    rw [star_mul, ← hsA, ← hsB]
    calc ιB (star c) * ιA (star a) * (ιA a * ιB c)
        = ιB (star c) * (ιA (star a) * ιA a) * ιB c := by simp only [mul_assoc]
      _ = ιB (star c) * ιA (star a * a) * ιB c := by rw [map_mul]
      _ = ιA (star a * a) * ιB (star c) * ιB c := by rw [← hcomm]
      _ = ιA (star a * a) * ιB (star c * c) := by rw [mul_assoc, ← map_mul ιB]
  unfold l2Norm
  rw [hX, hS, hτ, Complex.mul_re, (hA a).2, (hB c).2, mul_zero, sub_zero]
  exact Real.sqrt_mul (hA a).1 _

theorem l2_nonneg_x2 {M : Type} [Mul M] [Star M] (τ : M → ℂ) (a : M) :
    0 ≤ OMA.S_mo_218385.l2Norm τ a := Real.sqrt_nonneg _

open OMA.S_mo_218385 in
theorem OMA.solution : type_of% @OMA.S_mo_218385.main := by
  intro A B C _ _ _ _ _ _ τA τB τC ιA ιB hsA hsB hcomm hτ1 hτ hA hB
  have unit : ∀ y, IsTraceZeroUnitary τB y → IsTraceZeroUnitary τC (ιB y) := by
    rintro y ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [← hsB, ← map_mul, h1, map_one]
    · rw [← hsB, ← map_mul, h2, map_one]
    · have := hτ 1 y
      rw [map_one, one_mul, hτ1, one_mul, h3] at this
      exact this
  refine ⟨fun y hy => ⟨unit y hy, fun a => hcomm a y,
    fun a b => l2_ident_x2 τA τB τC ιA ιB hsA hsB hcomm hτ hA hB a b y⟩, ?_⟩
  intro hG n a b ε hε
  set S := ∑ i : Fin n, l2Norm τA (a i) with hSdef
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun i _ => l2_nonneg_x2 τA (a i))
  have hε' : 0 < ε / (1 + S) := div_pos hε (by linarith)
  obtain ⟨y, hy, hsum⟩ := hG n b (ε / (1 + S)) hε'
  refine ⟨ιB y, unit y hy, ?_⟩
  simp only [l2_ident_x2 τA τB τC ιA ιB hsA hsB hcomm hτ hA hB]
  calc ∑ i : Fin n, l2Norm τA (a i) * l2Norm τB (b i * y - y * b i)
      ≤ ∑ i : Fin n, S * l2Norm τB (b i * y - y * b i) := by
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_right _ (l2_nonneg_x2 _ _)
        exact Finset.single_le_sum (f := fun j => l2Norm τA (a j))
          (fun j _ => l2_nonneg_x2 τA (a j)) (Finset.mem_univ i)
    _ = S * ∑ i : Fin n, l2Norm τB (b i * y - y * b i) := by rw [Finset.mul_sum]
    _ ≤ S * (ε / (1 + S)) := mul_le_mul_of_nonneg_left hsum.le hS0
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
        nlinarith
