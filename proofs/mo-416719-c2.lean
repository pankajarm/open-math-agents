import OMAStatements.S_mo_416719_c2
import Mathlib

namespace QTable
open OMA.S_mo_416719_c2

section
variable {K : Type} [Field K] {q : K}

/-- The weights b with the division by [2]_q carried out. -/
lemma b_eq (h1 : 1 + q ≠ 0) : b q = ![(q ^ 2)⁻¹ * ((1 + q + q ^ 2) * (1 + q ^ 2)),
    q⁻¹ * (1 + q + q ^ 2), q⁻¹ * ((1 + q) ^ 2 * (1 + q ^ 2)),
    q⁻¹ * ((1 + q + q ^ 2) * (1 + q ^ 2)), 1] := by
  have e2 : qInt q 2 = 1 + q := by simp [qInt, Finset.sum_range_succ]
  have e3 : qInt q 3 = 1 + q + q ^ 2 := by simp [qInt, Finset.sum_range_succ]
  have e4 : qInt q 4 = (1 + q) * (1 + q ^ 2) := by
    simp [qInt, Finset.sum_range_succ]; ring
  have e : qInt q 3 * qInt q 4 / qInt q 2 = (1 + q + q ^ 2) * (1 + q ^ 2) := by
    rw [e2, e3, e4]; field_simp
  unfold b
  rw [e, e2, e3, e4]
  congr 4; ring

lemma G_eq : G q = (1 + q) ^ 2 * (1 + q ^ 2) * (1 + q + q ^ 2) := by
  simp [G, qInt, Finset.sum_range_succ]; ring

lemma rows (i j : Fin 5) (h : i ≠ j) : ∑ k, a q k * T q i k * T q j k = 0 := by
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl h
    | (simp [Fin.sum_univ_five, a, T]; try ring)

lemma cols (h0 : q ≠ 0) (h1 : 1 + q ≠ 0) (i j : Fin 5) (h : i ≠ j) :
    ∑ k, b q k * T q k i * T q k j = 0 := by
  rw [b_eq h1]
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl h
    | (simp [Fin.sum_univ_five, T]; field_simp; try ring)

lemma rows_sq (h0 : q ≠ 0) (h1 : 1 + q ≠ 0) (i : Fin 5) :
    b q i * ∑ k, a q k * T q i k ^ 2 = G q := by
  rw [b_eq h1, G_eq]
  fin_cases i <;> (simp [Fin.sum_univ_five, a, T]; field_simp; try ring)

lemma cols_sq (h0 : q ≠ 0) (h1 : 1 + q ≠ 0) (i : Fin 5) :
    a q i * ∑ k, b q k * T q k i ^ 2 = G q := by
  rw [b_eq h1, G_eq]
  fin_cases i <;> (simp [Fin.sum_univ_five, a, T]; field_simp; try ring)

lemma rows_unique (h0 : q ≠ 0) (h1 : 1 + q ≠ 0) (w : Fin 5 → K)
    (h : ∀ i j, i ≠ j → ∑ k, w k * T q i k * T q j k = 0) : w = w 4 • a q := by
  have e02 := h 0 2 (by decide)
  have e03 := h 0 3 (by decide)
  have e01 := h 0 1 (by decide)
  have e12 := h 1 2 (by decide)
  simp [Fin.sum_univ_five, T] at e02 e03 e01 e12
  have w3 : w 3 = q * w 4 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 h0); linear_combination -e02
  have w1 : w 1 = q * w 4 := by
    apply mul_left_cancel₀ (mul_ne_zero h0 h1); rw [w3] at e01 e03
    linear_combination e01 - e03
  have w0 : w 0 = q ^ 2 * w 4 := by
    rw [w3, w1] at e01; linear_combination -e01
  have w2 : w 2 = q * w 4 := by
    apply mul_left_cancel₀ (mul_ne_zero h0 h1); rw [w3] at e12
    linear_combination -e12
  funext i
  fin_cases i <;> simp [a, w0, w1, w2, w3, mul_comm]

lemma cols_unique (h0 : q ≠ 0) (h1 : 1 + q ≠ 0) (w : Fin 5 → K)
    (h : ∀ i j, i ≠ j → ∑ k, w k * T q k i * T q k j = 0) : w = w 4 • b q := by
  have e02 := h 0 2 (by decide)
  have e13 := h 1 3 (by decide)
  have e01 := h 0 1 (by decide)
  have e23 := h 2 3 (by decide)
  simp [Fin.sum_univ_five, T] at e02 e13 e01 e23
  have w1 : q * w 1 = (1 + q + q ^ 2) * w 4 := by
    apply mul_left_cancel₀ h1; linear_combination -e02
  have w3 : w 3 = q * w 0 := by
    apply mul_left_cancel₀ h0; linear_combination -e13 - w1
  have w0 : q ^ 2 * w 0 = (1 + q + q ^ 2) * (1 + q ^ 2) * w 4 := by
    apply mul_left_cancel₀ h1; rw [w3] at e01
    linear_combination -q * e01 + w1
  have w2 : q * w 2 = (1 + q) ^ 2 * (1 + q ^ 2) * w 4 := by
    linear_combination -e23 + q * (1 + q) * w1
  rw [b_eq h1]
  funext i
  fin_cases i <;> simp <;> field_simp
  · linear_combination w0
  · linear_combination w1
  · linear_combination w2
  · rw [w3]; linear_combination w0

lemma smul_orth {u v w : Fin 5 → K} (c : K) (h : ∑ k, w k * u k * v k = 0) :
    ∑ k, (c • w) k * u k * v k = 0 := by
  rw [← mul_zero c, ← h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by simp [mul_assoc]

end

lemma label_fails (i j : Fin 5) (h : i ≠ j) :
    ∑ k, bByLabel (1 : ℚ) k * T (1 : ℚ) k i * T (1 : ℚ) k j ≠ 0 := by
  unfold bByLabel
  rw [b_eq (by norm_num)]
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl h
    | (simp [Fin.sum_univ_five, T]; try norm_num)

/-- The integer table at `q = 1`. -/
def M : Fin 5 → Fin 5 → ℤ :=
  ![![1, -1, 0, -1, 1], ![-1, -1, 2, 1, 1], ![0, 0, -1, 1, 1], ![-1, 1, 0, -1, 1], ![3, 3, 2, 1, 1]]

lemma chi_eq : ∀ (i : Fin 5) (g : Equiv.Perm (Fin 4)) (j : Fin 5), chi (g * rep i * g⁻¹) j = M i j := by
  decide +kernel

lemma at_one (i : Fin 5) (σ : Equiv.Perm (Fin 4)) (h : IsConj (rep i) σ) (j : Fin 5) :
    T (1 : ℚ) i j = chi σ j := by
  obtain ⟨g, rfl⟩ := isConj_iff.1 h
  rw [chi_eq]
  fin_cases i <;> fin_cases j <;> norm_num [T, M]

lemma not_hecke {K : Type} [Field K] (q : K) (h0 : q ≠ 0) (h1 : q ^ 2 ≠ 1) :
    ¬ ∃ (c : Fin 5 → K) (x y : K), ((x = q ∧ y = -1) ∨ (x = -1 ∧ y = q)) ∧
        ∀ i, T q i 4 = c i * x ^ len i ∧ T q i 3 = c i * y ^ len i := by
  rintro ⟨c, x, y, hxy, h⟩
  have h2 := h 1
  simp [T, len] at h2
  obtain ⟨e1, e2⟩ := h2
  apply h1
  rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have : c 1 = x := by linear_combination -e2
    rw [this] at e1
    exact mul_left_cancel₀ h0 (by linear_combination -e1)
  · have : c 1 = y := by linear_combination -e1
    rw [this] at e2
    exact mul_left_cancel₀ h0 (by linear_combination -e2)

end QTable

theorem OMA.solution : type_of% @OMA.S_mo_416719_c2.main := by
  refine ⟨fun K _ q h0 h1 => ⟨QTable.rows, QTable.cols h0 h1, QTable.rows_sq h0 h1,
    QTable.cols_sq h0 h1, fun w => ⟨fun h => ⟨w 4, QTable.rows_unique h0 h1 w h⟩, ?_⟩,
    fun w => ⟨fun h => ⟨w 4, QTable.cols_unique h0 h1 w h⟩, ?_⟩⟩, QTable.label_fails,
    QTable.at_one, fun _ _ => QTable.not_hecke⟩
  · rintro ⟨c, rfl⟩ i j hij
    exact QTable.smul_orth c (QTable.rows i j hij)
  · rintro ⟨c, rfl⟩ i j hij
    exact QTable.smul_orth (u := fun k => OMA.S_mo_416719_c2.T q k i)
      (v := fun k => OMA.S_mo_416719_c2.T q k j) c (QTable.cols h0 h1 i j hij)
