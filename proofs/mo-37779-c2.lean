import OMAStatements.S_mo_37779_c2
import Mathlib

namespace SepC2

open Matrix

theorem part1 (n : ℕ) (hn : 0 < n) (f : ℝ → ℝ) :
    ∃ M : Matrix (Fin n) (Fin n) ℝ, M.det = 1 ∧
      OMA.S_mo_37779_c2.IsSeparable (fun w => f (∑ i, (M.mulVec w) i)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  let M : Matrix (Fin (k+1)) (Fin (k+1)) ℝ :=
    Matrix.of fun i j => if i = j then 1 else if i = 0 then -1 else 0
  have hM : M.BlockTriangular id := by
    intro i j hij
    simp only [M, Matrix.of_apply, id]
    have hne : i ≠ j := fun h => by subst h; exact lt_irrefl _ hij
    have hi : i ≠ 0 := by
      intro h; subst h; exact absurd hij (Fin.not_lt_zero _)
    simp [hne, hi]
  refine ⟨M, ?_, ?_⟩
  · rw [Matrix.det_of_isUpperTriangular hM]
    apply Finset.prod_eq_one
    intro i _
    simp [M]
  · refine ⟨fun i => if i = 0 then f else fun _ => 1, fun w => ?_⟩
    have hsum : ∑ i, (M.mulVec w) i = w 0 := by
      have hrow : ∀ i, (M.mulVec w) i = if i = 0 then w 0 - ∑ j ∈ Finset.univ.erase 0, w j else w i := by
        intro i
        simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply]
        by_cases hi : i = 0
        · subst hi
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
          simp only [if_true, one_mul]
          rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
          congr 1
          apply Finset.sum_congr rfl
          intro j hj
          have : (0 : Fin (k+1)) ≠ j := fun h => (Finset.mem_erase.mp hj).1 h.symm
          simp [this]
        · rw [Finset.sum_eq_single i]
          · simp [hi]
          · intro j _ hj
            simp [Ne.symm hj, hi]
          · simp
      simp only [hrow]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
      simp only [if_pos rfl]
      have : ∑ x ∈ Finset.univ.erase (0 : Fin (k+1)), (if x = 0 then w 0 - ∑ j ∈ Finset.univ.erase 0, w j else w x)
          = ∑ x ∈ Finset.univ.erase (0 : Fin (k+1)), w x := by
        apply Finset.sum_congr rfl
        intro j hj
        simp [(Finset.mem_erase.mp hj).1]
      rw [this]; simp
    simp only [hsum]
    rw [Finset.prod_eq_single (0 : Fin (k+1))]
    · simp
    · intro j _ hj; simp [hj]
    · simp

theorem part2 (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.det ≠ 0) (c : ℝ) (hc : c ≠ 0) :
    ¬ OMA.S_mo_37779_c2.IsSeparable
      (fun w => c * (1 + (M.mulVec w) 0 ^ 2 + (M.mulVec w) 1 ^ 2)⁻¹) := by
  rintro ⟨f, hf⟩
  set a := M 0 0 ^ 2 + M 1 0 ^ 2 with ha
  set d := M 0 1 ^ 2 + M 1 1 ^ 2 with hd
  set b := M 0 0 * M 0 1 + M 1 0 * M 1 1 with hb
  have hq : ∀ x y : ℝ, (M.mulVec ![x, y]) 0 ^ 2 + (M.mulVec ![x, y]) 1 ^ 2
      = a * x ^ 2 + 2 * b * x * y + d * y ^ 2 := by
    intro x y
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, a, b, d]
    ring
  have e : ∀ x y : ℝ, c * (1 + (a * x ^ 2 + 2 * b * x * y + d * y ^ 2))⁻¹ = f 0 x * f 1 y := by
    intro x y
    have h := hf ![x, y]
    simp only at h
    rw [add_assoc, hq] at h
    simpa [Fin.prod_univ_two] using h
  have key : ∀ x y : ℝ, (1 + a * x ^ 2 + 2 * b * x * y + d * y ^ 2) =
      (1 + a * x ^ 2) * (1 + d * y ^ 2) := by
    intro x y
    have h1 : c * (1 + (a * x ^ 2 + 2 * b * x * y + d * y ^ 2))⁻¹ * (c * (1 + (a * 0 ^ 2 + 2 * b * 0 * 0 + d * 0 ^ 2))⁻¹)
        = c * (1 + (a * x ^ 2 + 2 * b * x * 0 + d * 0 ^ 2))⁻¹ * (c * (1 + (a * 0 ^ 2 + 2 * b * 0 * y + d * y ^ 2))⁻¹) := by
      rw [e, e, e, e]; ring
    have pa : 0 ≤ a := by positivity
    have pd : 0 ≤ d := by positivity
    have p1 : 0 < 1 + (a * x ^ 2 + 2 * b * x * y + d * y ^ 2) := by
      have := hq x y; nlinarith [sq_nonneg ((M.mulVec ![x, y]) 0), sq_nonneg ((M.mulVec ![x, y]) 1)]
    have p3 : 0 < 1 + a * x ^ 2 := by positivity
    have p4 : 0 < 1 + d * y ^ 2 := by positivity
    simp only [mul_zero, zero_mul, add_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, inv_one, mul_one] at h1
    field_simp at h1
    rw [div_eq_one_iff_eq (by nlinarith)] at h1
    linear_combination -h1
  have k11 := key 1 1
  have k21 := key 2 1
  have hb0 : b = 0 := by nlinarith
  have had : a * d = 0 := by nlinarith
  have hdet : M.det ^ 2 = a * d - b ^ 2 := by
    rw [Matrix.det_fin_two]; simp only [a, b, d]; ring
  apply hM
  have : M.det ^ 2 = 0 := by rw [hdet, had, hb0]; ring
  exact pow_eq_zero_iff (by norm_num) |>.mp this

end SepC2

theorem OMA.solution : type_of% @OMA.S_mo_37779_c2.main :=
  ⟨SepC2.part1, SepC2.part2⟩
