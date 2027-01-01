import OMAStatements.S_oeis_a235459_c2
import Mathlib

namespace L6A235459

open Finset OMA.S_oeis_a235459_c2

/-- The region cut out by the symmetry equation and the four inequalities of the entry. -/
def corrH : Set (Matrix (Fin 2) (Fin 2) ℝ) :=
  {P | P 1 0 = P 0 1 ∧ 0 ≤ P 0 1 ∧ P 0 1 ≤ P 0 0 ∧ P 0 1 ≤ P 1 1 ∧ P 0 0 + P 1 1 - P 0 1 ≤ 1}

private lemma corrH_convex : Convex ℝ corrH := by
  rintro x ⟨hx0, hx1, hx2, hx3, hx4⟩ y ⟨hy0, hy1, hy2, hy3, hy4⟩ a b ha hb hab
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] <;> nlinarith [hx0, hy0]

private lemma vert_mem (b : Fin 2 → Bool) : corrVert b ∈ corrH := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [corrVert] <;>
    cases hb0 : b 0 <;> cases hb1 : b 1 <;> norm_num

private lemma poly_le : corrPoly2 ⊆ corrH := by
  apply convexHull_min ?_ corrH_convex
  rintro P ⟨b, rfl⟩
  exact vert_mem b

/-- The four generators, listed. -/
private def zs : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![corrVert (fun _ => false), corrVert ![true, false], corrVert ![false, true],
    corrVert (fun _ => true)]

private lemma zs_mem (i : Fin 4) : zs i ∈ Set.range corrVert := by
  fin_cases i <;> exact ⟨_, rfl⟩

private lemma h_le : corrH ⊆ corrPoly2 := by
  rintro P ⟨hs, h0, h1, h2, h3⟩
  set w : Fin 4 → ℝ := ![1 - P 0 0 - P 1 1 + P 0 1, P 0 0 - P 0 1, P 1 1 - P 0 1, P 0 1] with hw
  have hw0 : ∀ i ∈ (univ : Finset (Fin 4)), 0 ≤ w i := by
    intro i _; fin_cases i <;> simp [hw] <;> linarith
  have hsum : ∑ i ∈ (univ : Finset (Fin 4)), w i = 1 := by
    simp [hw, Fin.sum_univ_four]
    ring
  have hmem : (univ : Finset (Fin 4)).centerMass w zs ∈ convexHull ℝ (Set.range corrVert) :=
    Finset.centerMass_mem_convexHull _ hw0 (by rw [hsum]; norm_num) (fun i _ => zs_mem i)
  have hcm : (univ : Finset (Fin 4)).centerMass w zs = ∑ i ∈ (univ : Finset (Fin 4)), w i • zs i :=
    Finset.centerMass_eq_of_sum_1 _ _ hsum
  rw [hcm] at hmem
  have hP : P = ∑ i ∈ (univ : Finset (Fin 4)), w i • zs i := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_four, zs, corrVert, hw, Matrix.add_apply, Matrix.smul_apply] <;>
      linarith
  rw [hP]
  exact hmem

private lemma descr : corrPoly2 = corrH := Set.Subset.antisymm poly_le h_le

private lemma not_mem_of {P : Matrix (Fin 2) (Fin 2) ℝ}
    (h : ¬ (P 1 0 = P 0 1 ∧ 0 ≤ P 0 1 ∧ P 0 1 ≤ P 0 0 ∧ P 0 1 ≤ P 1 1 ∧
      P 0 0 + P 1 1 - P 0 1 ≤ 1)) : P ∉ corrPoly2 := by
  rw [descr]; exact h

private lemma drop1 : ∃ P : Matrix (Fin 2) (Fin 2) ℝ, P ∉ corrPoly2 ∧ P 1 0 = P 0 1 ∧
    P 0 1 ≤ P 0 0 ∧ P 0 1 ≤ P 1 1 ∧ P 0 0 + P 1 1 - P 0 1 ≤ 1 := by
  refine ⟨!![0, -1; -1, 0], not_mem_of ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

private lemma drop2 : ∃ P : Matrix (Fin 2) (Fin 2) ℝ, P ∉ corrPoly2 ∧ P 1 0 = P 0 1 ∧
    0 ≤ P 0 1 ∧ P 0 1 ≤ P 1 1 ∧ P 0 0 + P 1 1 - P 0 1 ≤ 1 := by
  refine ⟨!![0, 1/2; 1/2, 1], not_mem_of ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

private lemma drop3 : ∃ P : Matrix (Fin 2) (Fin 2) ℝ, P ∉ corrPoly2 ∧ P 1 0 = P 0 1 ∧
    0 ≤ P 0 1 ∧ P 0 1 ≤ P 0 0 ∧ P 0 0 + P 1 1 - P 0 1 ≤ 1 := by
  refine ⟨!![1, 1/2; 1/2, 0], not_mem_of ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

private lemma drop4 : ∃ P : Matrix (Fin 2) (Fin 2) ℝ, P ∉ corrPoly2 ∧ P 1 0 = P 0 1 ∧
    0 ≤ P 0 1 ∧ P 0 1 ≤ P 0 0 ∧ P 0 1 ≤ P 1 1 := by
  refine ⟨!![1, 0; 0, 1], not_mem_of ?_, ?_, ?_, ?_⟩ <;> norm_num

end L6A235459

theorem OMA.solution : type_of% @OMA.S_oeis_a235459_c2.main :=
  ⟨L6A235459.descr, L6A235459.drop1, L6A235459.drop2, L6A235459.drop3, L6A235459.drop4⟩
