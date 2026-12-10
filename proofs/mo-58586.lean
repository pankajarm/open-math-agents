import OMAStatements.S_mo_58586
import Mathlib

namespace OMA.W239_58586

noncomputable def ext {n : ℕ} (S : Finset (Fin n)) (x : S → ℝ) (i : Fin n) : ℝ :=
  if h : i ∈ S then x ⟨i, h⟩ else 0

lemma resid_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (hM : ∀ i j, j ∉ OMA.S_mo_58586.neighbors i → M i j = 0)
    (S : Finset (Fin n)) (x : S → ℝ) (i : Fin n) :
    OMA.S_mo_58586.rowResidual M q S x i = (Matrix.mulVec M (ext S x)) i + q i := by
  unfold OMA.S_mo_58586.rowResidual Matrix.mulVec dotProduct
  rw [add_comm]
  congr 1
  have h1 : (∑ j : S, if j.val ∈ OMA.S_mo_58586.neighbors i then M i j.val * x j else 0)
      = ∑ j : S, M i j.val * ext S x j.val := by
    apply Finset.sum_congr rfl
    intro j _
    have hx : ext S x j.val = x j := by simp [ext, j.2]
    rw [hx]
    split_ifs with hj
    · rfl
    · rw [hM i j.val hj, zero_mul]
  rw [h1, Finset.sum_coe_sort S (fun j => M i j * ext S x j)]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ hj
  simp [ext, hj]

end OMA.W239_58586

open OMA.W239_58586 in
theorem OMA.solution : type_of% @OMA.S_mo_58586.main := by
  intro n M q hM
  constructor
  · rintro ⟨z, hz, hw, hdot⟩
    have hterm : ∀ i, z i * ((Matrix.mulVec M z) i + q i) = 0 := by
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
        (f := fun i => z i * ((Matrix.mulVec M z) i + q i))
        (fun i _ => mul_nonneg (hz i) (hw i))).mp hdot
      exact fun i => h0 i (Finset.mem_univ i)
    let S : Finset (Fin n) := Finset.univ.filter (fun i => 0 < z i)
    refine ⟨S, fun j => z j.val, fun j => hz j.val, ?_, ?_⟩
    all_goals
      have hext : ext S (fun j => z j.val) = z := by
        funext i
        by_cases hi : i ∈ S
        · simp [ext, hi]
        · have : ¬ 0 < z i := by simpa [S] using hi
          simp only [ext, hi, dif_neg, not_false_eq_true]
          exact (le_antisymm (not_lt.mp this) (hz i)).symm
    · intro i hi
      rw [resid_eq M q hM, hext]
      have hpos : 0 < z i := by simpa [S] using hi
      rcases mul_eq_zero.mp (hterm i) with h | h
      · exact absurd h hpos.ne'
      · exact h
    · intro i _
      rw [resid_eq M q hM, hext]
      exact hw i
  · rintro ⟨S, x, hx, hin, hout⟩
    have hw : ∀ i, 0 ≤ (Matrix.mulVec M (ext S x)) i + q i := by
      intro i
      rw [← resid_eq M q hM]
      by_cases hi : i ∈ S
      · rw [hin i hi]
      · exact hout i hi
    refine ⟨ext S x, ?_, hw, ?_⟩
    · intro i
      unfold ext
      split_ifs
      · exact hx _
      · exact le_refl _
    · unfold dotProduct
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : i ∈ S
      · show ext S x i * ((Matrix.mulVec M (ext S x)) i + q i) = 0
        rw [← resid_eq M q hM, hin i hi, mul_zero]
      · simp [ext, hi]
