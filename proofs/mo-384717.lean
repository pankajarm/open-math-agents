import OMAStatements.S_mo_384717
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_384717.main := by
  intro n f p d c hd hc hf hsum hlead hpos

  have hcont : Continuous f := continuousOn_univ.mp hf.continuousOn
  set A : ℝ := ∑ k ∈ Finset.range d, ‖p k‖ with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg (fun k _ => norm_nonneg _)
  have key : ∀ x : OMA.S_mo_384717.Domain n, 1 ≤ ‖x‖ → c * ‖x‖ ^ d - A * ‖x‖ ^ (d - 1) ≤ f x := by
    intro x hx
    have h1 := (hasSum_nat_add_iff' (d + 1)).mpr (hsum x)
    have h2 : 0 ≤ f x - ∑ i ∈ Finset.range (d + 1), p i (fun _ => x) :=
      h1.nonneg (fun k => hpos (k + (d + 1)) (by omega) x)
    rw [Finset.sum_range_succ] at h2
    have h3 : -(A * ‖x‖ ^ (d - 1)) ≤ ∑ i ∈ Finset.range d, p i (fun _ => x) := by
      rw [hA, Finset.sum_mul, ← Finset.sum_neg_distrib]
      apply Finset.sum_le_sum
      intro k hk
      have hk' : k ≤ d - 1 := by rw [Finset.mem_range] at hk; omega
      have b1 := (p k).le_opNorm (fun _ => x)
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at b1
      have b2 : ‖x‖ ^ k ≤ ‖x‖ ^ (d - 1) := pow_le_pow_right₀ hx hk'
      have b3 : ‖p k‖ * ‖x‖ ^ k ≤ ‖p k‖ * ‖x‖ ^ (d - 1) :=
        mul_le_mul_of_nonneg_left b2 (norm_nonneg _)
      have b4 := neg_abs_le (p k (fun _ => x))
      rw [Real.norm_eq_abs] at b1
      linarith
    have := hlead x
    linarith
  have key2 : ∀ x : OMA.S_mo_384717.Domain n, max 1 (A / c) ≤ ‖x‖ → c * ‖x‖ - A ≤ f x := by
    intro x hx
    have hx1 : 1 ≤ ‖x‖ := le_trans (le_max_left _ _) hx
    have hx2 : A ≤ c * ‖x‖ := by
      have := le_trans (le_max_right _ _) hx
      rw [div_le_iff₀ hc] at this; linarith
    have k1 := key x hx1
    have e : c * ‖x‖ ^ d - A * ‖x‖ ^ (d - 1) = ‖x‖ ^ (d - 1) * (c * ‖x‖ - A) := by
      have : ‖x‖ ^ d = ‖x‖ ^ (d - 1) * ‖x‖ := by
        rw [← pow_succ]; congr 1; omega
      rw [this]; ring
    have hp : 1 ≤ ‖x‖ ^ (d - 1) := one_le_pow₀ hx1
    have : (c * ‖x‖ - A) ≤ ‖x‖ ^ (d - 1) * (c * ‖x‖ - A) := by
      have h0 : 0 ≤ c * ‖x‖ - A := by linarith
      nlinarith
    linarith
  rw [isProperMap_iff_tendsto_cocompact]
  refine ⟨hcont, ?_⟩
  have ht : Tendsto f (cocompact (OMA.S_mo_384717.Domain n)) atTop := by
    have hn : Tendsto (fun x : OMA.S_mo_384717.Domain n => ‖x‖) (cocompact (OMA.S_mo_384717.Domain n)) atTop := tendsto_norm_cocompact_atTop
    have hl : Tendsto (fun x : OMA.S_mo_384717.Domain n => c * ‖x‖ - A) (cocompact (OMA.S_mo_384717.Domain n)) atTop :=
      tendsto_atTop_add_const_right _ (-A) (hn.const_mul_atTop hc)
    refine tendsto_atTop_mono' _ ?_ hl
    filter_upwards [hn.eventually_ge_atTop (max 1 (A / c))] with x hx
    exact key2 x hx
  rw [cocompact_eq_atBot_atTop (α := ℝ)]
  exact ht.mono_right le_sup_right
