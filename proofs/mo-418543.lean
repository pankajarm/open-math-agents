import OMAStatements.S_mo_418543
import Mathlib
-- Credit: @pankajarm

namespace OMA.P418543
open OMA.S_mo_418543

theorem dot_smul {N : ℕ} (ξ v : Fin N → ℝ) (t : ℝ) : dot ξ (t • v) = t * dot ξ v := by
  unfold dot; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem dot_sub {N : ℕ} (ξ y x : Fin N → ℝ) : dot ξ (y - x) = dot ξ y - dot ξ x := by
  unfold dot; rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring

theorem dot_add {N : ℕ} (ξ y x : Fin N → ℝ) : dot ξ (y + x) = dot ξ y + dot ξ x := by
  unfold dot; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring

theorem dot_neg {N : ℕ} (ξ w : Fin N → ℝ) : dot (-ξ) w = -dot ξ w := by
  unfold dot; rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.neg_apply]; ring

theorem dot_self_pos {N : ℕ} (ξ : Fin N → ℝ) (h : ξ ≠ 0) : 0 < dot ξ ξ := by
  unfold dot
  obtain ⟨i, hi⟩ : ∃ i, ξ i ≠ 0 := by
    by_contra hc; push Not at hc; exact h (funext hc)
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨i, Finset.mem_univ _, mul_self_pos.mpr hi⟩

section
variable {N : ℕ} {φ : (Fin N → ℝ) → ℝ}

theorem phi0 (hhom : ∀ (t : ℝ) (v : Fin N → ℝ), 0 ≤ t → φ (t • v) = t * φ v) : φ 0 = 0 := by
  have := hhom 0 0 le_rfl
  simpa using this

theorem phi_nn (hpos : ∀ v, v ≠ 0 → 0 < φ v)
    (hhom : ∀ (t : ℝ) (v : Fin N → ℝ), 0 ≤ t → φ (t • v) = t * φ v) (w : Fin N → ℝ) :
    0 ≤ φ w := by
  by_cases h : w = 0
  · rw [h, phi0 hhom]
  · exact (hpos w h).le

theorem bdd (c : ℝ) (hc : 0 < c) (hcb : ∀ v, c * ‖v‖ ≤ φ v) (ξ : Fin N → ℝ) :
    BddAbove {r : ℝ | ∃ v : Fin N → ℝ, φ v = 1 ∧ r = dot ξ v} := by
  refine ⟨∑ i : Fin N, |ξ i| * (1 / c), ?_⟩
  rintro r ⟨v, hv, rfl⟩
  have hn : ‖v‖ ≤ 1 / c := by
    rw [le_div_iff₀ hc]; have := hcb v; rw [hv] at this; linarith
  unfold dot
  refine Finset.sum_le_sum fun i _ => ?_
  calc ξ i * v i ≤ |ξ i * v i| := le_abs_self _
    _ = |ξ i| * |v i| := abs_mul _ _
    _ ≤ |ξ i| * (1 / c) := by
      gcongr
      exact (norm_le_pi_norm v i).trans hn

theorem dual_ge (hpos : ∀ v, v ≠ 0 → 0 < φ v)
    (hhom : ∀ (t : ℝ) (v : Fin N → ℝ), 0 ≤ t → φ (t • v) = t * φ v)
    (c : ℝ) (hc : 0 < c) (hcb : ∀ v, c * ‖v‖ ≤ φ v) (ξ w : Fin N → ℝ) :
    dot ξ w ≤ dualNorm φ ξ * φ w := by
  by_cases hw : w = 0
  · subst hw
    have : dot ξ 0 = 0 := by simp [dot]
    rw [this, phi0 hhom, mul_zero]
  have hp := hpos w hw
  have h1 : φ ((φ w)⁻¹ • w) = 1 := by
    rw [hhom _ _ (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']
  have h2 : dot ξ ((φ w)⁻¹ • w) ≤ dualNorm φ ξ :=
    le_csSup (bdd c hc hcb ξ) ⟨_, h1, rfl⟩
  rw [dot_smul, inv_mul_le_iff₀ hp] at h2
  linarith

theorem dual_pos (hpos : ∀ v, v ≠ 0 → 0 < φ v)
    (hhom : ∀ (t : ℝ) (v : Fin N → ℝ), 0 ≤ t → φ (t • v) = t * φ v)
    (c : ℝ) (hc : 0 < c) (hcb : ∀ v, c * ‖v‖ ≤ φ v) (ξ : Fin N → ℝ) (hξ : ξ ≠ 0) :
    0 < dualNorm φ ξ := by
  have hp := hpos ξ hξ
  have h1 : φ ((φ ξ)⁻¹ • ξ) = 1 := by
    rw [hhom _ _ (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']
  have h2 : dot ξ ((φ ξ)⁻¹ • ξ) ≤ dualNorm φ ξ :=
    le_csSup (bdd c hc hcb ξ) ⟨_, h1, rfl⟩
  rw [dot_smul] at h2
  have := dot_self_pos ξ hξ
  have : 0 < (φ ξ)⁻¹ * dot ξ ξ := mul_pos (inv_pos.mpr hp) this
  linarith

theorem approx (hpos : ∀ v, v ≠ 0 → 0 < φ v)
    (hhom : ∀ (t : ℝ) (v : Fin N → ℝ), 0 ≤ t → φ (t • v) = t * φ v)
    (c : ℝ) (hc : 0 < c) (hcb : ∀ v, c * ‖v‖ ≤ φ v) (ξ : Fin N → ℝ) (hξ : ξ ≠ 0)
    (q : ℝ) (hq : q < dualNorm φ ξ) : ∃ v, φ v = 1 ∧ q < dot ξ v := by
  have hp := hpos ξ hξ
  have h1 : φ ((φ ξ)⁻¹ • ξ) = 1 := by
    rw [hhom _ _ (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']
  have hne : ({r : ℝ | ∃ v : Fin N → ℝ, φ v = 1 ∧ r = dot ξ v}).Nonempty := ⟨_, ⟨_, h1, rfl⟩⟩
  obtain ⟨r, ⟨v, hv, rfl⟩, hr⟩ := exists_lt_of_lt_csSup hne hq
  exact ⟨v, hv, hr⟩

theorem infHalf (hpos : ∀ v, v ≠ 0 → 0 < φ v)
    (hhom : ∀ (t : ℝ) (v : Fin N → ℝ), 0 ≤ t → φ (t • v) = t * φ v)
    (c : ℝ) (hc : 0 < c) (hcb : ∀ v, c * ‖v‖ ≤ φ v) (ξ : Fin N → ℝ) (hξ : ξ ≠ 0)
    (s : ℝ) (hs : 0 ≤ s) (T : Set ℝ)
    (h1 : ∀ r ∈ T, ∃ w, s ≤ dot ξ w ∧ r = φ w)
    (h2 : ∀ w, s < dot ξ w → φ w ∈ T) : sInf T = s / dualNorm φ ξ := by
  have hD := dual_pos hpos hhom c hc hcb ξ hξ
  have H' : ∀ t, s / dualNorm φ ξ < t → ∃ a ∈ T, a < t := by
    intro t ht
    have hsD : 0 ≤ s / dualNorm φ ξ := div_nonneg hs hD.le
    have htp : 0 < t := lt_of_le_of_lt hsD ht
    have hst : s / t < dualNorm φ ξ := by
      rw [div_lt_iff₀ htp]; rw [div_lt_iff₀ hD] at ht; linarith
    obtain ⟨v, hv, hq⟩ := approx hpos hhom c hc hcb ξ hξ _ hst
    set p := dot ξ v
    have hst0 : 0 ≤ s / t := div_nonneg hs htp.le
    have hp : 0 < p := lt_of_le_of_lt hst0 hq
    have hsp : s / p < t := by
      rw [div_lt_iff₀ hp]; rw [div_lt_iff₀ htp] at hq; linarith
    set t' := (s / p + t) / 2
    have ht'0 : 0 ≤ t' := by have := div_nonneg hs hp.le; positivity
    refine ⟨φ (t' • v), h2 _ ?_, ?_⟩
    · rw [dot_smul]
      have : s / p < t' := by simp only [t']; linarith
      rw [div_lt_iff₀ hp] at this; linarith
    · rw [hhom _ _ ht'0, hv, mul_one]; simp only [t']; linarith
  obtain ⟨a0, ha0, -⟩ := H' (s / dualNorm φ ξ + 1) (by linarith)
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt ⟨a0, ha0⟩ ?_ H'
  intro r hr
  obtain ⟨w, hw, rfl⟩ := h1 r hr
  have := dual_ge hpos hhom c hc hcb ξ w
  rw [div_le_iff₀ hD]; linarith

theorem infZero (hpos : ∀ v, v ≠ 0 → 0 < φ v)
    (hhom : ∀ (t : ℝ) (v : Fin N → ℝ), 0 ≤ t → φ (t • v) = t * φ v) (T : Set ℝ)
    (h0 : (0 : ℝ) ∈ T) (h1 : ∀ r ∈ T, ∃ w, r = φ w) : sInf T = 0 := by
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt ⟨0, h0⟩ ?_ (fun w hw => ⟨0, h0, hw⟩)
  intro r hr
  obtain ⟨w, rfl⟩ := h1 r hr
  exact phi_nn hpos hhom w

end

end OMA.P418543

open OMA.S_mo_418543 OMA.P418543 in
theorem OMA.solution : type_of% @OMA.S_mo_418543.main := by
  intro N φ ν hν hpos hhom ⟨c, hc, hcb⟩
  have hnν : -ν ≠ 0 := neg_ne_zero.mpr hν
  have hDm := dual_pos hpos hhom c hc hcb (-ν) hnν
  have hDp := dual_pos hpos hhom c hc hcb ν hν
  have h00 := phi0 hhom
  -- first infimum
  have hA : ∀ x : Fin N → ℝ,
      sInf {r : ℝ | ∃ y : Fin N → ℝ, dot ν y ≤ 0 ∧ r = φ (y - x)} =
        if 0 < dot ν x then dot ν x / dualNorm φ (-ν) else 0 := by
    intro x
    split_ifs with ha
    · apply infHalf hpos hhom c hc hcb (-ν) hnν _ ha.le
      · rintro r ⟨y, hy, rfl⟩
        refine ⟨y - x, ?_, rfl⟩
        rw [dot_neg, dot_sub]; linarith
      · intro w hw
        refine ⟨w + x, ?_, by simp⟩
        rw [dot_neg] at hw; rw [dot_add]; linarith
    · apply infZero hpos hhom
      · exact ⟨x, by linarith, by simp [h00]⟩
      · rintro r ⟨y, -, rfl⟩; exact ⟨_, rfl⟩
  have hB : ∀ x : Fin N → ℝ,
      sInf {r : ℝ | ∃ y : Fin N → ℝ, ¬ dot ν y ≤ 0 ∧ r = φ (x - y)} =
        if 0 < dot ν x then 0 else (-dot ν x) / dualNorm φ (-ν) := by
    intro x
    split_ifs with ha
    · apply infZero hpos hhom
      · exact ⟨x, by linarith, by simp [h00]⟩
      · rintro r ⟨y, -, rfl⟩; exact ⟨_, rfl⟩
    · apply infHalf hpos hhom c hc hcb (-ν) hnν _ (by linarith)
      · rintro r ⟨y, hy, rfl⟩
        refine ⟨x - y, ?_, rfl⟩
        rw [dot_neg, dot_sub]; linarith
      · intro w hw
        refine ⟨x - w, ?_, by simp⟩
        rw [dot_neg] at hw; rw [dot_sub]; linarith
  have hB' : ∀ x : Fin N → ℝ,
      sInf {r : ℝ | ∃ y : Fin N → ℝ, ¬ dot ν y ≤ 0 ∧ r = φ (y - x)} =
        if 0 < dot ν x then 0 else (-dot ν x) / dualNorm φ ν := by
    intro x
    split_ifs with ha
    · apply infZero hpos hhom
      · exact ⟨x, by linarith, by simp [h00]⟩
      · rintro r ⟨y, -, rfl⟩; exact ⟨_, rfl⟩
    · apply infHalf hpos hhom c hc hcb ν hν _ (by linarith)
      · rintro r ⟨y, hy, rfl⟩
        refine ⟨y - x, ?_, rfl⟩
        rw [dot_sub]; linarith
      · intro w hw
        refine ⟨w + x, ?_, by simp⟩
        rw [dot_add]; linarith
  have hS : ∀ x, signedDist φ ν x = dot ν x / dualNorm φ (-ν) := by
    intro x
    unfold OMA.S_mo_418543.signedDist
    rw [hA, hB]
    split_ifs <;> ring
  refine ⟨hDm, hS, ?_, ?_⟩
  · intro x
    have : OMA.S_mo_418543.signedDist φ ν = fun x => (∑ i : Fin N, ν i * x i) / dualNorm φ (-ν) :=
      funext fun x => by rw [hS]; rfl
    rw [this]
    fun_prop
  · intro hne hdiff
    set U := unreversedSignedDist φ ν
    set q := dot ν ν
    have hq : 0 < q := dot_self_pos ν hν
    have hU : ∀ t : ℝ, U (t • ν) =
        if 0 < t * q then t * q / dualNorm φ (-ν) else t * q / dualNorm φ ν := by
      intro t
      simp only [U]
      unfold unreversedSignedDist
      rw [hA, hB', dot_smul]
      split_ifs <;> ring
    have hg : HasDerivAt (fun t : ℝ => U (t • ν)) (fderiv ℝ U 0 ν) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => t • ν) ((1 : ℝ) • ν) 0 :=
        (hasDerivAt_id (0 : ℝ)).smul_const ν
      have h2 : HasFDerivAt U (fderiv ℝ U 0) ((0 : ℝ) • ν) := by
        rw [zero_smul]; exact hdiff.hasFDerivAt
      have := h2.comp_hasDerivAt (0 : ℝ) h1
      rw [one_smul] at this
      exact this
    have hU0 : U ((0 : ℝ) • ν) = 0 := by rw [hU]; simp
    have hr := hg.tendsto_slope_zero_right
    have hl := hg.tendsto_slope_zero_left
    have er : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        t⁻¹ • (U ((0 + t) • ν) - U ((0 : ℝ) • ν)) = q / dualNorm φ (-ν) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : 0 < t := ht
      rw [hU0, zero_add, hU, if_pos (mul_pos ht' hq), smul_eq_mul, sub_zero]
      field_simp
    have el : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Iio 0),
        t⁻¹ • (U ((0 + t) • ν) - U ((0 : ℝ) • ν)) = q / dualNorm φ ν := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : t < 0 := ht
      have htn : t ≠ 0 := ht'.ne
      rw [hU0, zero_add, hU, if_neg (by nlinarith), smul_eq_mul, sub_zero]
      field_simp
    have r1 := tendsto_nhds_unique (hr.congr' er) tendsto_const_nhds
    have l1 := tendsto_nhds_unique (hl.congr' el) tendsto_const_nhds
    have : q / dualNorm φ (-ν) = q / dualNorm φ ν := r1.symm.trans l1
    rw [div_eq_div_iff hDm.ne' hDp.ne'] at this
    have : dualNorm φ ν = dualNorm φ (-ν) := by
      have := mul_left_cancel₀ hq.ne' this
      exact this
    exact hne this.symm
