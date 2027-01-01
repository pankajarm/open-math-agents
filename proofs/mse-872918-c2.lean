import OMAStatements.S_mse_872918_c2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mse_872918_c2

private lemma gapBound {n : ℕ} {p q : ℝ} {L : ℝ → ℝ}
    (h : LogLaws L) (hp : 0 < p) (hqp : p < q) (hl : 0 < L p)
    (hub : p < (n:ℝ) * L p) (ok : (q/p)^n ≤ p) :
    p * (q-p) < q * (L p)^2 := by
  have hq := hp.trans hqp
  have hr := div_pos hq hp
  have logUpper := h.1 _ _ (pow_pos hr n) ok
  rw [h.2.1 _ hr n] at logUpper
  have logLower := mul_le_mul_of_nonneg_left (h.2.2 _ hr) hp.le
  rw [mul_sub, ← mul_assoc p, mul_div_cancel₀ _ hp.ne',mul_one] at logLower
  have mid : (n:ℝ)*(q-p) ≤ q * L p := by
    linarith only [mul_le_mul_of_nonneg_left logLower (Nat.cast_nonneg (α := ℝ) n),
      mul_le_mul_of_nonneg_left logUpper hq.le]
  linarith only [mul_lt_mul_of_pos_right hub (sub_pos.mpr hqp),
    mul_le_mul_of_nonneg_right mid hl.le]

private lemma forced {p q t c : ℝ} (hc : 1 < c) (hp : 0 < p) (hqp : p < q)
    (ht : c*t ≤ (c-1)*p) (hg : c*t ≤ q-p) :
    q*t ≤ p*(q-p) := by
  apply le_of_mul_le_mul_left _ (show 0 < c by linarith)
  linarith only [mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hqp.le),
    mul_le_mul_of_nonneg_left hg hp.le]

theorem OMA.solution : type_of% @OMA.S_mse_872918_c2.main := by
  intro L P c hL hP hc hg B
  obtain ⟨n,hn,ht,hg'⟩ := hg (B+4)
  have hn4 : 4 < n := by omega
  obtain ⟨hp,hqp,hnl,hl,hlo,hub⟩ := hP n hn4
  have failure : P n < (P (n+1) / P n)^n := by
    by_contra! ok
    exact (gapBound hL hp hqp hl hub ok).not_ge (forced hc hp hqp ht hg')
  have hnich := hlo.trans failure
  refine ⟨n,by omega,hn4,hnich,?_,failure⟩
  apply lt_trans _ hnich
  rw [div_lt_iff₀ hl]
  linarith only [mul_lt_mul_of_pos_right hub hnl]
