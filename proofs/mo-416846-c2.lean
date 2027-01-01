import OMAStatements.S_mo_416846_c2
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_416846_c2.main := by
  intro ε A v hε _ hR hM hv hAv
  set R := A.trace with hRdef
  set S := ∑ i, ∑ j, A i j ^ 2 with hS
  set l := ε * R with hl
  have hl0 : 0 ≤ l := by positivity
  -- quadratic-form facts
  have h2 : v ⬝ᵥ (A *ᵥ v) = l := by
    rw [hAv, dotProduct_smul, hv, smul_eq_mul, mul_one]
  have h3 : v ⬝ᵥ ((A * A) *ᵥ v) = l ^ 2 := by
    rw [← mulVec_mulVec, hAv, mulVec_smul, hAv, smul_smul, dotProduct_smul, hv, smul_eq_mul]
    ring
  have h4 : v ⬝ᵥ (OMA.S_mo_416846_c2.reaction ε A *ᵥ v) =
      (3 * R + 2 * ε * R) * l - 6 * l ^ 2 + (2 * S - R ^ 2 - 2 * ε * S) := by
    simp only [OMA.S_mo_416846_c2.reaction, add_mulVec, sub_mulVec, smul_mulVec, one_mulVec,
      dotProduct_add, dotProduct_sub, dotProduct_smul, h2, h3, hv, smul_eq_mul, ← hRdef, ← hS]
    ring
  -- components
  have hR3 : R = A 0 0 + A 1 1 + A 2 2 := by
    rw [hRdef]; simp [Matrix.trace, Fin.sum_univ_three]
  have hS3 : S = A 0 0 ^ 2 + A 0 1 ^ 2 + A 0 2 ^ 2 + A 1 0 ^ 2 + A 1 1 ^ 2 + A 1 2 ^ 2 +
      A 2 0 ^ 2 + A 2 1 ^ 2 + A 2 2 ^ 2 := by
    rw [hS]; simp [Fin.sum_univ_three]; ring
  have hv3 : v 0 * v 0 + v 1 * v 1 + v 2 * v 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three] using hv
  have c0 := congrFun hAv 0
  have c1 := congrFun hAv 1
  have c2 := congrFun hAv 2
  simp only [mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul] at c0 c1 c2
  have d : ∀ i : Fin 3, l ≤ A i i := by
    intro i
    have := hM (Pi.single i 1)
    simpa [dotProduct_single, mulVec_single] using this
  have ht : 0 ≤ R - 3 * l := by
    have := d 0; have := d 1; have := d 2
    rw [hR3]; linarith
  refine ⟨ht, ?_⟩
  rw [h4]
  -- Cauchy-Schwarz against the projection `δ - v vᵀ`
  set t := R - 3 * l with htdef
  set c := t / 2 with hc
  let P : Fin 3 → Fin 3 → ℝ := fun i j => (if i = j then 1 else 0) - v i * v j
  let B : Fin 3 → Fin 3 → ℝ := fun i j => A i j - (if i = j then l else 0)
  have hsq : 0 ≤ ∑ i, ∑ j, (B i j - c * P i j) ^ 2 := by positivity
  have hexp : ∑ i, ∑ j, (B i j - c * P i j) ^ 2 =
      (S - 2 * l * R + 3 * l ^ 2) - 2 * c * t + c ^ 2 * 2 := by
    simp only [Fin.sum_univ_three, B, P]
    simp only [Fin.isValue, Fin.reduceEq, if_true, if_false]
    rw [hS3, htdef, hR3]
    linear_combination (2 * c * v 0) * c0 + (2 * c * v 1) * c1 + (2 * c * v 2) * c2 +
      (c ^ 2 * (v 0 * v 0 + v 1 * v 1 + v 2 * v 2 - 1) - 2 * c * l + l * R - 3 * l ^ 2) * hv3
  rw [hexp] at hsq
  have hcs : t ^ 2 ≤ 2 * (S - 2 * l * R + 3 * l ^ 2) := by
    rw [hc] at hsq; nlinarith
  have key : R * ((3 * R + 2 * ε * R) * l - 6 * l ^ 2 + (2 * S - R ^ 2 - 2 * ε * S)) =
      (t + 2 * l) * (2 * (S - 2 * l * R + 3 * l ^ 2) - t ^ 2) + l ^ 2 * t := by
    rw [htdef, hl]; ring
  have hpos : 0 ≤ R * ((3 * R + 2 * ε * R) * l - 6 * l ^ 2 + (2 * S - R ^ 2 - 2 * ε * S)) := by
    rw [key]
    have : 0 ≤ 2 * (S - 2 * l * R + 3 * l ^ 2) - t ^ 2 := by linarith
    positivity
  exact (mul_nonneg_iff_of_pos_left hR).mp hpos
