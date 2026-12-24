import OMAStatements.S_mo_133172
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_133172.main := by
  intro d v hv h
  have hd : 0 < d := by
    have h0 := h 0
    by_contra hc
    have : d * v (0+1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) (hv _).le
    linarith [hv (0+2), hv 0]
  have h2 : 2 ≤ d := by
    by_contra hc
    have he : 0 < 2 - d := by linarith [not_le.1 hc]
    let r : ℕ → ℝ := fun n => v (n+1) / v n
    have rpos : ∀ n, 0 < r n := fun n => div_pos (hv _) (hv _)
    have step : ∀ n, r (n+1) ≤ r n - (2 - d) := by
      intro n
      have e : r (n+1) = d - 1 / r n := by
        have a := (hv n).ne'
        have b := (hv (n+1)).ne'
        have : v (n+2) = d * v (n+1) - v n := by linarith [h n]
        simp only [r]
        rw [show n+1+1 = n+2 from rfl, this]
        field_simp
      have k : 2 ≤ r n + 1 / r n := by
        have p := rpos n
        have : r n + 1 / r n - 2 = (r n - 1)^2 / r n := by
          field_simp
          ring
        have : 0 ≤ (r n - 1)^2 / r n := div_nonneg (sq_nonneg _) p.le
        linarith
      rw [e]; linarith
    have all : ∀ n : ℕ, r n ≤ r 0 - n * (2 - d) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have := step n
        push_cast
        linarith
    obtain ⟨n, hn⟩ := exists_nat_gt (r 0 / (2 - d))
    rw [div_lt_iff₀ he] at hn
    linarith [all n, rpos n]
  nlinarith
