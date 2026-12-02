import OMAStatements.S_mo_402809
import Mathlib

namespace OMA.W222
open OMA.S_mo_402809
open scoped Matrix ComplexOrder

theorem rev_rev {L : ℕ} (i : HarmonicIndex L) : reverseOrder (reverseOrder i) = i := by
  obtain ⟨l, m⟩ := i
  simp [reverseOrder]

theorem sign_rev {L : ℕ} (i : HarmonicIndex L) : orderSign (reverseOrder i) = orderSign i := by
  obtain ⟨l, m⟩ := i
  unfold orderSign reverseOrder
  congr 1
  simp only [Fin.val_rev]
  omega

theorem sign_sq {L : ℕ} (i : HarmonicIndex L) : orderSign i * orderSign i = 1 := by
  unfold orderSign
  rw [← pow_add, ← two_mul, pow_mul]
  simp

theorem star_sign {L : ℕ} (i : HarmonicIndex L) : star (orderSign i) = orderSign i := by
  unfold orderSign
  simp

def revEquiv (L : ℕ) : HarmonicIndex L ≃ HarmonicIndex L where
  toFun := reverseOrder
  invFun := reverseOrder
  left_inv := rev_rev
  right_inv := rev_rev

theorem aux : ∀ (L : ℕ) (D : HarmonicMatrix L),
    PreservesConjugation D → (D * Dᴴ).PosDef →
    ∃ B : HarmonicMatrix L, B * (D * Dᴴ) * Bᴴ = 1 ∧ PreservesConjugation B := by
  intro L D hD hpos
  have hdet : IsUnit (D * Dᴴ).det := hpos.isUnit.map Matrix.detMonoidHom |> fun h => by
    simpa using h
  have hDu : IsUnit D.det := by
    rw [Matrix.det_mul] at hdet
    exact isUnit_of_mul_isUnit_left hdet
  have hinv : D⁻¹ * D = 1 := Matrix.nonsing_inv_mul D hDu
  refine ⟨D⁻¹, ?_, ?_⟩
  · rw [← Matrix.mul_assoc, hinv, Matrix.one_mul, ← Matrix.conjTranspose_mul, hinv,
      Matrix.conjTranspose_one]
  · let E : HarmonicMatrix L := fun i j =>
      orderSign i * orderSign j * star (D⁻¹ (reverseOrder i) (reverseOrder j))
    have hE : E * D = 1 := by
      ext i k
      rw [Matrix.mul_apply]
      have h1 : ∀ j, E i j * D j k = orderSign i * orderSign k *
          star (D⁻¹ (reverseOrder i) (reverseOrder j) * D (reverseOrder j) (reverseOrder k)) := by
        intro j
        have := hD j k
        rw [this]
        simp only [E, star_mul', star_sign, star_star]
        have := sign_sq k
        linear_combination (-orderSign i * orderSign j *
          star (D⁻¹ (reverseOrder i) (reverseOrder j)) * D j k) * this
      rw [Finset.sum_congr rfl (fun j _ => h1 j), ← Finset.mul_sum, ← star_sum]
      have h2 : ∑ j, D⁻¹ (reverseOrder i) (reverseOrder j) * D (reverseOrder j) (reverseOrder k)
          = (D⁻¹ * D) (reverseOrder i) (reverseOrder k) := by
        rw [Matrix.mul_apply]
        exact Equiv.sum_comp (revEquiv L)
          (fun j => D⁻¹ (reverseOrder i) j * D j (reverseOrder k))
      rw [h2, hinv]
      by_cases hik : i = k
      · subst hik
        simp [sign_sq]
      · have : reverseOrder i ≠ reverseOrder k := fun h => hik (by
          have := congrArg reverseOrder h
          rwa [rev_rev, rev_rev] at this)
        simp [hik, this]
    have hEq : E = D⁻¹ := by
      have := Matrix.inv_eq_left_inv hE
      exact this.symm
    intro i j
    have := congrFun (congrFun hEq (reverseOrder i)) (reverseOrder j)
    rw [← this]
    simp only [E, rev_rev, sign_rev]

end OMA.W222

theorem OMA.solution : type_of% @OMA.S_mo_402809.main := OMA.W222.aux
