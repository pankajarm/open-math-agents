import OMAStatements.S_mo_66796
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_66796.main := by
  intro α β γ θ₁ θ₂ A Q u v p q _ hβ _ hu hQ h1 h2 hq1 hqQ h3 h4
  by_contra hcon
  rw [ge_iff_le, not_le] at hcon
  have hQ2 : 0 < Q ^ 2 := by positivity
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq1
  have hq2 : (q : ℝ) ^ 2 ≤ Q ^ 2 := pow_le_pow_left₀ hqpos.le hqQ 2
  have hβa : 0 < |β| := abs_pos.mpr hβ
  set δ := ((u : ℝ) * α + (v : ℝ) * β + γ) / β with hδ
  have hδb : |δ| < 1 / Q ^ 2 := by
    rw [hδ, abs_div, div_lt_iff₀ hβa]
    calc _ < |β| / Q ^ 2 := hcon
      _ = _ := by ring
  set e1 := θ₁ - α / β
  set e2 := θ₂ - γ / β
  set e3 := θ₁ - (p : ℝ) / q
  have key : (q : ℝ) * θ₂ - ((-(u * p + v * q) : ℤ) : ℝ) =
      q * e2 + q * δ - u * (-(q * e1) + q * e3) := by
    simp only [e1, e2, e3, hδ]
    push_cast
    field_simp
    ring
  have hr := round_le ((q : ℝ) * θ₂) (-(u * p + v * q))
  rw [key] at hr
  -- bound
  have b2 : (q : ℝ) * |q * e2| < 1 := by
    rw [abs_mul, abs_of_pos hqpos, ← mul_assoc, ← sq]
    calc _ ≤ Q ^ 2 * |e2| := by gcongr
      _ < Q ^ 2 * (1 / Q ^ 2) := by gcongr
      _ = 1 := by field_simp
  have bδ : (q : ℝ) * |q * δ| < 1 := by
    rw [abs_mul, abs_of_pos hqpos, ← mul_assoc, ← sq]
    calc _ ≤ Q ^ 2 * |δ| := by gcongr
      _ < Q ^ 2 * (1 / Q ^ 2) := by gcongr
      _ = 1 := by field_simp
  have b1 : (q : ℝ) * |q * e1| ≤ 1 / 100 := by
    rw [abs_mul, abs_of_pos hqpos, ← mul_assoc, ← sq]
    calc _ ≤ Q ^ 2 * |e1| := by gcongr
      _ ≤ Q ^ 2 * (1 / (100 * Q ^ 2)) := by gcongr
      _ = 1 / 100 := by field_simp
  have b3 : (q : ℝ) * |q * e3| ≤ 1 := by
    rw [abs_mul, abs_of_pos hqpos, ← mul_assoc, ← sq]
    have hq2' : (0:ℝ) < (q:ℝ) ^ 2 := by positivity
    calc _ ≤ (q:ℝ) ^ 2 * (1 / (q:ℝ) ^ 2) := by gcongr
      _ = 1 := by field_simp
  have tri : |(q : ℝ) * e2 + q * δ - u * (-(q * e1) + q * e3)| ≤
      |(q : ℝ) * e2| + |(q:ℝ) * δ| + |(u:ℝ)| * (|(q:ℝ) * e1| + |(q:ℝ) * e3|) := by
    calc _ ≤ |(q : ℝ) * e2 + q * δ| + |(u:ℝ) * (-(q * e1) + q * e3)| := abs_sub _ _
      _ ≤ |(q : ℝ) * e2| + |(q:ℝ) * δ| + |(u:ℝ)| * (|-((q:ℝ) * e1)| + |(q:ℝ) * e3|) := by
          rw [abs_mul]
          gcongr
          · exact abs_add_le _ _
          · exact abs_add_le _ _
      _ = _ := by rw [abs_neg]
  have hA : 0 ≤ A := le_trans (abs_nonneg _) hu
  have : (q : ℝ) * |(q : ℝ) * θ₂ - round ((q : ℝ) * θ₂)| < 1.01 * A + 2 := by
    calc _ ≤ (q:ℝ) * (|(q : ℝ) * e2| + |(q:ℝ) * δ| + |(u:ℝ)| * (|(q:ℝ) * e1| + |(q:ℝ) * e3|)) := by
          gcongr; exact hr.trans tri
      _ = (q : ℝ) * |q * e2| + (q : ℝ) * |q * δ| + |(u:ℝ)| * ((q : ℝ) * |q * e1| + (q : ℝ) * |q * e3|) := by ring
      _ < 1 + 1 + |(u:ℝ)| * (1/100 + 1) := by
          have : |(u:ℝ)| * ((q : ℝ) * |q * e1| + (q : ℝ) * |q * e3|) ≤ |(u:ℝ)| * (1/100 + 1) := by
            gcongr
          linarith
      _ ≤ 1.01 * A + 2 := by nlinarith [abs_nonneg (u:ℝ)]
  linarith
