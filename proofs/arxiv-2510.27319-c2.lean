import OMAStatements.S_arxiv_2510_27319_c2
import Mathlib

/-
Route (following the paper's computation in Section 4). `λ_η - λ_ν = ν^α - η^α`. For `ν ≥ 2η`,
`η^α ≤ (ν/2)^α = ν^α 2^(-α)`, so the gap is at least `ν^α (1 - 2^(-α))`, and `ν / ν^(2α) = ν^(1-2α)`.
For `α ≥ 1/2` and `2η ≤ a ≤ b`: `√b a^α ≤ √a b^α` (as `a^(α-1/2) ≤ b^(α-1/2)`) and `η^α √a ≤ η^α √b`, so
`√b (a^α - η^α) ≤ √a (b^α - η^α)`; squaring gives `b / (b^α-η^α)² ≤ a / (a^α-η^α)²`.
-/

namespace K2_arxiv_2510_27319

open OMA.S_arxiv_2510_27319_c2

theorem gap_eq (α η ν : ℝ) : betaQuantile α η - betaQuantile α ν = ν ^ α - η ^ α := by
  unfold betaQuantile; ring

theorem sq_rpow {x : ℝ} (hx : 0 ≤ x) (α : ℝ) : (x ^ α) ^ 2 = x ^ (2 * α) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num; ring_nf

theorem part1 (α ζ η : ℝ) (hα : 0 < α) (hη : 0 < η) (ν : ℝ) (hν : 2 * η ≤ ν) :
    gapFn (betaQuantile α) ζ η ν ≤
      max (ζ ^ 2 * ν ^ (1 - 2 * α) / (η * (1 - (2 : ℝ) ^ (-α)) ^ 2)) (1 / η) := by
  unfold gapFn
  refine max_le_max ?_ le_rfl
  rw [gap_eq]
  have hν0 : 0 < ν := by linarith
  have h2a : (1 : ℝ) < 2 ^ α := Real.one_lt_rpow (by norm_num) hα
  have hneg : (2 : ℝ) ^ (-α) = 1 / 2 ^ α := by rw [Real.rpow_neg (by norm_num)]; ring
  have hc : 0 < 1 - (2 : ℝ) ^ (-α) := by
    rw [hneg, sub_pos, div_lt_one (by linarith)]; exact h2a
  have hle : η ^ α ≤ ν ^ α * 2 ^ (-α) := by
    have : η ^ α ≤ (ν / 2) ^ α := Real.rpow_le_rpow hη.le (by linarith) hα.le
    rw [Real.div_rpow hν0.le (by norm_num)] at this
    rw [hneg]; calc η ^ α ≤ ν ^ α / 2 ^ α := this
      _ = ν ^ α * (1 / 2 ^ α) := by ring
  have hνa : 0 < ν ^ α := Real.rpow_pos_of_pos hν0 α
  have hD : ν ^ α * (1 - 2 ^ (-α)) ≤ ν ^ α - η ^ α := by nlinarith
  have hDpos : 0 < ν ^ α * (1 - 2 ^ (-α)) := mul_pos hνa hc
  have hrw : ζ ^ 2 * ν ^ (1 - 2 * α) / (η * (1 - (2 : ℝ) ^ (-α)) ^ 2) =
      ζ ^ 2 * ν / (η * (ν ^ α * (1 - 2 ^ (-α))) ^ 2) := by
    have h1 : ν ^ (1 - 2 * α) = ν / (ν ^ α) ^ 2 := by
      rw [sq_rpow hν0.le, Real.rpow_sub hν0, Real.rpow_one]
    rw [h1]; field_simp
  rw [hrw]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  apply mul_le_mul_of_nonneg_left _ hη.le
  exact pow_le_pow_left₀ hDpos.le hD 2

theorem key (α c a b : ℝ) (hα : 1 / 2 ≤ α) (ha : 0 < a) (hab : a ≤ b) (hc : 0 ≤ c)
    (hac : c < a ^ α) :
    b / (b ^ α - c) ^ 2 ≤ a / (a ^ α - c) ^ 2 := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hsa : a ^ α = a ^ (1 / 2 : ℝ) * a ^ (α - 1 / 2) := by
    rw [← Real.rpow_add ha]; ring_nf
  have hsb : b ^ α = b ^ (1 / 2 : ℝ) * b ^ (α - 1 / 2) := by
    rw [← Real.rpow_add hb]; ring_nf
  have hmono : a ^ (α - 1 / 2) ≤ b ^ (α - 1 / 2) :=
    Real.rpow_le_rpow ha.le hab (by linarith)
  have hsq : a ^ (1 / 2 : ℝ) ≤ b ^ (1 / 2 : ℝ) := Real.rpow_le_rpow ha.le hab (by norm_num)
  have hA : 0 < a ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos ha _
  have hB : 0 < b ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hb _
  have hbα : a ^ α ≤ b ^ α := Real.rpow_le_rpow ha.le hab (by linarith)
  -- √b (a^α - c) ≤ √a (b^α - c)
  have hlin : b ^ (1 / 2 : ℝ) * (a ^ α - c) ≤ a ^ (1 / 2 : ℝ) * (b ^ α - c) := by
    rw [hsa, hsb]
    have h1 : b ^ (1 / 2 : ℝ) * (a ^ (1 / 2 : ℝ) * a ^ (α - 1 / 2)) ≤
        a ^ (1 / 2 : ℝ) * (b ^ (1 / 2 : ℝ) * b ^ (α - 1 / 2)) := by
      have := mul_le_mul_of_nonneg_left hmono (mul_pos hA hB).le
      nlinarith [this]
    nlinarith [mul_le_mul_of_nonneg_left hsq hc]
  have hX : 0 < a ^ α - c := by linarith
  have hY : 0 < b ^ α - c := by linarith
  have hsq2 : (b ^ (1 / 2 : ℝ) * (a ^ α - c)) ^ 2 ≤ (a ^ (1 / 2 : ℝ) * (b ^ α - c)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hlin 2
  have ea : (a ^ (1 / 2 : ℝ)) ^ 2 = a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]; norm_num
  have eb : (b ^ (1 / 2 : ℝ)) ^ 2 = b := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le]; norm_num
  rw [mul_pow, mul_pow, ea, eb] at hsq2
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem part2 (α ζ η : ℝ) (hα : 1 / 2 ≤ α) (hη : 0 < η) (ν : ℝ) (hν : 2 * η ≤ ν) :
    gapFn (betaQuantile α) ζ η ν ≤ gapFn (betaQuantile α) ζ η (2 * η) := by
  unfold gapFn
  refine max_le_max ?_ le_rfl
  rw [gap_eq, gap_eq]
  have hα0 : 0 < α := by linarith
  have hlt : η ^ α < (2 * η) ^ α := Real.rpow_lt_rpow hη.le (by linarith) hα0
  have hk := key α (η ^ α) (2 * η) ν hα (by linarith) hν (Real.rpow_nonneg hη.le _) hlt
  have e1 : ζ ^ 2 * ν / (η * (ν ^ α - η ^ α) ^ 2) = ζ ^ 2 / η * (ν / (ν ^ α - η ^ α) ^ 2) := by
    rw [mul_div_assoc, div_mul_div_comm]; ring_nf
  have e2 : ζ ^ 2 * (2 * η) / (η * ((2 * η) ^ α - η ^ α) ^ 2) =
      ζ ^ 2 / η * ((2 * η) / ((2 * η) ^ α - η ^ α) ^ 2) := by
    rw [mul_div_assoc, div_mul_div_comm]; ring_nf
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_left hk (by positivity)

theorem part3 (α ζ η : ℝ) (hα : 0 < α) (hη : 0 < η) :
    gapFn (betaQuantile α) ζ η (2 * η) =
      max (2 * ζ ^ 2 / (((2 : ℝ) ^ α - 1) ^ 2 * η ^ (2 * α))) (1 / η) := by
  unfold gapFn
  congr 1
  rw [gap_eq, Real.mul_rpow (by norm_num) hη.le, ← sq_rpow hη.le]
  have h2a : (1 : ℝ) < 2 ^ α := Real.one_lt_rpow (by norm_num) hα
  have hηa : 0 < η ^ α := Real.rpow_pos_of_pos hη α
  have : (2 : ℝ) ^ α * η ^ α - η ^ α = η ^ α * (2 ^ α - 1) := by ring
  rw [this]
  have h3 : (2 : ℝ) ^ α - 1 ≠ 0 := by linarith
  field_simp

end K2_arxiv_2510_27319

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_27319_c2.main := by
  intro α ζ η hα hη _
  exact ⟨K2_arxiv_2510_27319.part1 α ζ η hα hη,
    fun h => K2_arxiv_2510_27319.part2 α ζ η h hη,
    K2_arxiv_2510_27319.part3 α ζ η hα hη⟩
