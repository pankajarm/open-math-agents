import OMAStatements.S_oeis_a167199_c2
import Mathlib

/-! Proof of oeis-a167199-c2. Part (i) is the proof on upstream main (taken to be from PR #291782 by
@dreadloop), copied with renamed namespaces. Part (ii): the matrix is lower unitriangular, so its inverse
applied to the first unit vector is the solution v of v(n) + 2n v(n-1) + C(n,2) v(n-2) = [n = 0], whose
e.g.f. times 1 + 2x + x^2/2 is 1. Part (iii) cancels 2 + 4x + x^2 between (i) and (ii). -/

namespace A167199C2

open PowerSeries OMA.S_oeis_a167199_c2

@[simp] lemma cc2 : constantCoeff (2 : ℚ⟦X⟧) = 2 := map_ofNat _ 2

lemma vanish (u : ℚ⟦X⟧) (hu : IsUnit u) (D : ℕ → ℚ⟦X⟧)
    (h : ∀ k, u * D k = X ^ 2 * D (k + 1)) : ∀ k, D k = 0 := by
  have key : ∀ m k, (X : ℚ⟦X⟧) ^ m ∣ D k := by
    intro m
    induction m with
    | zero => intro k; simp
    | succ m ih =>
      intro k
      have h2 : (X : ℚ⟦X⟧) ^ (m + 2) ∣ u * D k := by
        rw [h k, pow_add, mul_comm (X ^ m)]; exact mul_dvd_mul_left _ (ih (k + 1))
      exact (pow_dvd_pow _ (by omega : m + 1 ≤ m + 2)).trans (hu.dvd_mul_left.1 h2)
  intro k
  ext n
  simpa using X_pow_dvd_iff.1 (key (n + 1) k) n (by omega)


theorem part1 :
    (∀ G : ℕ → PowerSeries ℚ,
      (∀ k, PowerSeries.coeff 0 (G k) = 1) →
      (∀ k,
        ((1 + PowerSeries.X) * (PowerSeries.X * G (k + 1) - PowerSeries.C (2 : ℚ) * (1 + PowerSeries.X)) -
          PowerSeries.X * (1 + PowerSeries.X) * G (k + 1)) * (1 - G k) =
        PowerSeries.X * (PowerSeries.X * G (k + 1) - PowerSeries.C (2 : ℚ) * (1 + PowerSeries.X))) →
      (PowerSeries.C (2 : ℚ) + PowerSeries.C (4 : ℚ) * PowerSeries.X + PowerSeries.X ^ 2) * G 0 =
        PowerSeries.C (2 : ℚ) * (1 + PowerSeries.X)) := by
  intro G h0 h
  have hc : constantCoeff (2 + 4 * X + X ^ 2 : ℚ⟦X⟧) ≠ 0 := by simp
  set H : ℚ⟦X⟧ := 2 * (1 + X) * (2 + 4 * X + X ^ 2)⁻¹ with hHdef
  have hH : (2 + 4 * X + X ^ 2 : ℚ⟦X⟧) * H = 2 * (1 + X) := by
    rw [hHdef]
    linear_combination (2 * (1 + X)) * PowerSeries.mul_inv_cancel _ hc
  have hE : ∀ k, (2 * (1 + X) ^ 2 : ℚ⟦X⟧) * (G k - H) = X ^ 2 * (G (k + 1) - H) := by
    intro k
    have hk := h k
    rw [map_ofNat C 2] at hk
    linear_combination hk - hH
  have hu : IsUnit (2 * (1 + X) ^ 2 : ℚ⟦X⟧) := PowerSeries.isUnit_iff_constantCoeff.2 (by simp)
  have hz := A167199C2.vanish _ hu (fun k => G k - H) hE 0
  rw [map_ofNat C 2, map_ofNat C 4, sub_eq_zero.1 hz]
  linear_combination hH

def v : ℕ → ℚ
  | 0 => 1
  | 1 => -2
  | n + 2 => -(2 * ((n : ℚ) + 2) * v (n + 1) + ((n : ℚ) + 2) * ((n : ℚ) + 1) / 2 * v n)

lemma row (i : ℕ) : ∑ j ∈ Finset.range (i + 1),
    (((i.choose j * (2 : ℕ).choose (i - j) : ℕ) : ℚ)) * v j = if i = 0 then 1 else 0 := by
  rcases i with _ | _ | m
  · simp [v]
  · simp [Finset.sum_range_succ, v]
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    rw [Finset.sum_eq_zero (fun j hj => by
      have : 2 < m + 2 - j := by simp at hj; omega
      simp [Nat.choose_eq_zero_of_lt this])]
    have e1 : m + 2 - (m + 1) = 1 := by omega
    have e2 : m + 2 - m = 2 := by omega
    simp only [e1, e2, Nat.sub_self, v]
    have e3 : (m + 2).choose m = (m + 2).choose 2 := Nat.choose_symm_add
    simp [Nat.choose_succ_self_right, e3, Nat.cast_choose_two]
    ring

lemma lower (N : ℕ) : (M N).BlockTriangular OrderDual.toDual := by
  intro i j h
  simp only [M]
  have : (i : ℕ) < j := by simpa using h
  simp [Nat.choose_eq_zero_of_lt this]

lemma detM (N : ℕ) : (M N).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ (lower N)]
  simp [M]

lemma mulVec_v (N : ℕ) : (M (N + 1)).mulVec (fun j => v j) = Pi.single 0 1 := by
  funext i
  simp only [Matrix.mulVec, dotProduct, M]
  rw [Fin.sum_univ_eq_sum_range (fun j => (((i : ℕ).choose j * (2 : ℕ).choose ((i : ℕ) - j) : ℕ) : ℚ) * v j)]
  rw [← Finset.sum_subset (Finset.range_subset_range.2 (show (i : ℕ) + 1 ≤ N + 1 by omega)) (fun j _ hj => by
    have : (i : ℕ) < j := by simp at hj; omega
    simp [Nat.choose_eq_zero_of_lt this]), row]
  by_cases h : i = 0
  · subst h; simp
  · have : (i : ℕ) ≠ 0 := fun h' => h (Fin.ext h')
    simp [h, this]

lemma a_eq (n : ℕ) : a n = v n := by
  have hu : IsUnit (M (n + 1)).det := by rw [detM]; exact isUnit_one
  have h := congrArg (fun w => ((M (n + 1))⁻¹.mulVec w) (Fin.last n)) (mulVec_v n)
  simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec] at h
  rw [Matrix.mulVec_single_one] at h
  simpa [a] using h.symm

lemma egf : (C (2 : ℚ) + C (4 : ℚ) * X + X ^ 2) * mk (fun n => a n / (n.factorial : ℚ)) = C (2 : ℚ) := by
  have hv : ∀ n, a n = v n := a_eq
  simp only [hv]
  ext n
  rw [add_mul, add_mul, mul_assoc, pow_two, mul_assoc]
  rcases n with _ | _ | m
  · simp [v]
  · simp [v, coeff_succ_X_mul]; norm_num
  · simp only [map_add, coeff_C_mul, coeff_succ_X_mul, coeff_mk, coeff_C]
    simp only [v, Nat.factorial_succ]
    push_cast
    have : (m.factorial : ℚ) ≠ 0 := by positivity
    field_simp
    ring

end A167199C2

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a167199_c2.main := by
  refine ⟨A167199C2.part1, A167199C2.egf, ?_⟩
  intro G h0 h
  have h1 := A167199C2.part1 G h0 h
  have h2 := A167199C2.egf
  have hne : (C (2 : ℚ) + C (4 : ℚ) * X + X ^ 2) ≠ 0 := by
    intro h3
    have := congrArg (coeff 0) h3
    simp at this
  apply mul_left_cancel₀ hne
  rw [h1, ← mul_assoc, mul_comm _ (1 + X), mul_assoc, h2, mul_comm]
