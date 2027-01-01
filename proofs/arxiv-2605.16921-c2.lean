import OMAStatements.S_arxiv_2605_16921_c2
import Mathlib

namespace Ke2AslPoly

open OMA.S_arxiv_2605_16921_c2

/-- Pulling `P` back along `s ↦ B (s - b)` gives again a degree-one polynomial. -/
lemma poly_change {d : ℕ} (ξ : Fin (d + 1) → ℝ) (B : Matrix (Fin d) (Fin d) ℤ)
    (b s : Fin d → ℤ) :
    poly ξ (B.mulVec (s - b)) =
      poly (Fin.cons (poly ξ (B.mulVec (-b))) (fun j => ∑ i, (B i j : ℝ) * ξ i.succ)) s := by
  have h1 : B.mulVec (s - b) = B.mulVec s + B.mulVec (-b) := by
    rw [sub_eq_add_neg, Matrix.mulVec_add]
  have h2 : ∑ i, ((B.mulVec s) i : ℝ) * ξ i.succ =
      ∑ j, (s j : ℝ) * ∑ i, (B i j : ℝ) * ξ i.succ := by
    simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [h1]
  simp only [poly, Fin.cons_zero, Fin.cons_succ, Pi.add_apply, Int.cast_add, add_mul,
    Finset.sum_add_distrib]
  rw [h2]
  ring

lemma fract_le_of_mem {y : ℝ} {δ : ℝ} (z : ℤ) (h0 : 0 ≤ (z : ℝ) + y) (h1 : (z : ℝ) + y ≤ δ) :
    Int.fract y ≤ δ := by
  rw [← Int.fract_intCast_add z y, ← Int.self_sub_floor]
  have h := Int.floor_nonneg.mpr h0
  have h' : (0 : ℝ) ≤ (⌊(z : ℝ) + y⌋ : ℝ) := by exact_mod_cast h
  linarith

end Ke2AslPoly

open OMA.S_arxiv_2605_16921_c2 Ke2AslPoly in
theorem OMA.solution : type_of% @OMA.S_arxiv_2605_16921_c2.main := by
  intro d δ ξ
  constructor
  · ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨(fun i => (t i : ℝ), ((-⌊poly ξ t⌋ : ℤ) : ℝ) + poly ξ t),
        ⟨⟨t, -⌊poly ξ t⌋, rfl⟩, ?_⟩, rfl⟩
      have h : ((-⌊poly ξ t⌋ : ℤ) : ℝ) + poly ξ t = Int.fract (poly ξ t) := by
        rw [← Int.self_sub_floor]
        push_cast
        ring
      show ((-⌊poly ξ t⌋ : ℤ) : ℝ) + poly ξ t ∈ Set.Icc 0 δ
      rw [h]
      exact ⟨Int.fract_nonneg _, ht⟩
    · rintro ⟨y, ⟨⟨t, z, rfl⟩, hy⟩, rfl⟩
      refine ⟨t, ?_, rfl⟩
      have hy' : (z : ℝ) + poly ξ t ∈ Set.Icc 0 δ := hy
      exact fract_le_of_mem z hy'.1 hy'.2
  · intro A b hA
    have hu : IsUnit A.det := by
      rw [hA]
      exact isUnit_one
    have hBA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hu
    have hAB : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hu
    refine ⟨Fin.cons (poly ξ ((A⁻¹).mulVec (-b))) (fun j => ∑ i, ((A⁻¹) i j : ℝ) * ξ i.succ), ?_⟩
    ext s
    constructor
    · rintro ⟨t, ht, rfl⟩
      show Int.fract (poly _ _) ≤ δ
      rw [← poly_change]
      have h : (A⁻¹).mulVec (A.mulVec t + b - b) = t := by
        rw [add_sub_cancel_right, Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec]
      rw [h]
      exact ht
    · intro hs
      refine ⟨(A⁻¹).mulVec (s - b), ?_, ?_⟩
      · show Int.fract (poly ξ ((A⁻¹).mulVec (s - b))) ≤ δ
        rw [poly_change]
        exact hs
      · show A.mulVec ((A⁻¹).mulVec (s - b)) + b = s
        rw [Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec, sub_add_cancel]
