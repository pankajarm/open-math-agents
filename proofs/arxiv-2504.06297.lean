import OMAStatements.S_arxiv_2504_06297
import Mathlib

open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_06297.main := by
  intro ι l _ ε α N d m c hd hm hc hε hN hα φ mfp
  have hpos : ∀ᶠ i in l, 0 < ε i := hε.eventually self_mem_nhdsWithin
  have h0 : Tendsto ε l (𝓝 0) := hε.mono_right nhdsWithin_le_nhds
  have h1 : ∀ᶠ i in l, φ i = α i * ε i := by
    filter_upwards [hN] with i hi
    show (N i : ℝ) * ε i ^ d = α i * ε i
    rw [← hi, mul_assoc, ← pow_succ, Nat.sub_add_cancel hd]
  have h2 : Tendsto (fun i => φ i / ε i ^ (1 - m)) l (𝓝 c) := by
    refine hα.congr' ?_
    filter_upwards [h1, hpos] with i hi hp
    have : ε i ^ (1 - m) = ε i * ε i ^ (-m) := by
      rw [sub_eq_add_neg, Real.rpow_add hp, Real.rpow_one]
    rw [hi, this, mul_comm (α i), mul_div_mul_left _ _ hp.ne']
  have h3 : Tendsto (fun i => mfp i / ε i ^ m) l (𝓝 c⁻¹) := by
    refine (hα.inv₀ hc.ne').congr' ?_
    filter_upwards [hpos] with i hp
    show (α i / ε i ^ (-m))⁻¹ = (α i)⁻¹ / ε i ^ m
    rw [Real.rpow_neg hp.le, div_inv_eq_mul, mul_inv, div_eq_mul_inv]
  have hz : ∀ e : ℝ, 0 < e → Tendsto (fun i => ε i ^ e) l (𝓝 0) := by
    intro e he
    have := h0.rpow_const (p := e) (Or.inr he.le)
    rwa [Real.zero_rpow he.ne'] at this
  have hrec : ∀ e : ℝ, ∀ᶠ i in l, φ i / ε i ^ e * ε i ^ e = φ i := by
    intro e
    filter_upwards [hpos] with i hp
    exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos hp _).ne'
  refine ⟨h1, h2, h3, ?_, ?_, ?_, ?_, ?_⟩
  · have := h3.mul (hz m hm)
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [hpos] with i hp
    exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos hp _).ne'
  · intro h
    have := h2.mul (hz (1 - m) (by linarith))
    rw [mul_zero] at this
    exact this.congr' (hrec _)
  · intro h
    have a : Tendsto (fun i => ε i ^ (m - 1)) l (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hz _ (by linarith), ?_⟩
      filter_upwards [hpos] with i hp
      exact Real.rpow_pos_of_pos hp _
    have b := h2.pos_mul_atTop hc a.inv_tendsto_nhdsGT_zero
    refine b.congr' ?_
    filter_upwards [hpos, hrec (1 - m)] with i hp hi
    simp only [Pi.inv_apply]
    rw [← Real.rpow_neg hp.le, neg_sub]
    exact hi
  · intro h
    refine h2.congr' ?_
    filter_upwards with i
    rw [h, sub_self, Real.rpow_zero, div_one]
  · intro h
    filter_upwards [h, h1, hpos] with i hi hj hp
    rw [hj, hi, inv_mul_cancel_right₀ hp.ne']
