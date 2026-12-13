import OMAStatements.S_mo_264796
import Mathlib
-- Credit: @pankajarm

open MeasureTheory

theorem OMA.x213w5_term_nonneg (a b : ℝ) : 0 ≤ Real.exp a * b * b := by
  rw [mul_assoc]
  exact mul_nonneg (Real.exp_pos a).le (mul_self_nonneg b)

theorem OMA.x213w5_hd (s : ℝ) :
    HasDerivAt OMA.S_mo_264796.negPartSq (if s ≤ 0 then s else 0) s := by
  rcases lt_trichotomy s 0 with hs | hs | hs
  · rw [if_pos hs.le]
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) s s := by
      have := (hasDerivAt_pow 2 s).div_const 2
      refine this.congr_deriv ?_
      norm_num
    apply h1.congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hs] with x hx
    simp [OMA.S_mo_264796.negPartSq, (show x ≤ 0 from le_of_lt hx)]
  · subst hs
    rw [if_pos le_rfl, hasDerivAt_iff_isLittleO_nhds_zero]
    have hb : (fun h : ℝ => OMA.S_mo_264796.negPartSq (0 + h) -
        OMA.S_mo_264796.negPartSq 0 - h • (0 : ℝ)) =O[nhds 0] (fun h : ℝ => h ^ 2) := by
      apply Asymptotics.IsBigO.of_bound 1
      filter_upwards with h
      simp only [OMA.S_mo_264796.negPartSq, zero_add, le_refl, if_true, smul_zero, sub_zero]
      split_ifs
      · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg h)]
        rw [abs_of_nonneg (by norm_num; positivity)]
        nlinarith [sq_nonneg h]
      · simp [sq_nonneg h]
    exact hb.trans_isLittleO (Asymptotics.isLittleO_pow_id (by norm_num))
  · rw [if_neg (not_le.mpr hs)]
    apply (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hs] with x hx
    simp [OMA.S_mo_264796.negPartSq, not_le.mpr (show (0:ℝ) < x from hx)]

theorem OMA.x213w5_nonneg (s : ℝ) : 0 ≤ OMA.S_mo_264796.negPartSq s := by
  unfold OMA.S_mo_264796.negPartSq
  split_ifs <;> positivity

theorem OMA.x213w5_pos (s : ℝ) (hs : s < 0) : 0 < OMA.S_mo_264796.negPartSq s := by
  unfold OMA.S_mo_264796.negPartSq
  rw [if_pos hs.le]
  have : 0 < s ^ 2 := by nlinarith
  linarith

theorem OMA.x213w5_cont : Continuous OMA.S_mo_264796.negPartSq :=
  continuous_iff_continuousAt.2 fun s => (OMA.x213w5_hd s).continuousAt

theorem OMA.solution : type_of% @OMA.S_mo_264796.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X lam φ t x
    refine ⟨tsum_nonneg fun i => OMA.x213w5_term_nonneg _ _, ?_⟩
    intro hs ⟨i, hi⟩
    unfold OMA.S_mo_264796.heatKernel
    refine hs.tsum_pos (fun j => OMA.x213w5_term_nonneg _ _) i ?_
    rw [mul_assoc]
    exact mul_pos (Real.exp_pos _) (mul_self_pos.mpr hi)
  · intro s
    refine ⟨OMA.x213w5_nonneg s, ⟨?_, ?_⟩, OMA.x213w5_hd s⟩
    · intro h
      by_contra hc
      exact (OMA.x213w5_pos s (not_le.mp hc)).ne' h
    · intro h
      unfold OMA.S_mo_264796.negPartSq
      rcases h.lt_or_eq with h | h
      · rw [if_neg (not_le.mpr h)]
      · subst h; simp
  · intro L T u D hL hT hcont hu0 hD hder t ht x hx
    set E : ℝ → ℝ := fun s => ∫ x in (0 : ℝ)..L, OMA.S_mo_264796.negPartSq (u s x) with hE
    have hanti : AntitoneOn E (Set.Icc 0 T) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      · intro s hs
        exact (hder s hs).continuousAt.continuousWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        exact (hder s (Set.Ioo_subset_Icc_self hs)).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        rw [(hder s (Set.Ioo_subset_Icc_self hs)).deriv]
        linarith [hD s (Set.Ioo_subset_Icc_self hs)]
    have hE0 : E 0 = 0 := by
      simp only [hE]
      rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ))]
      · simp
      · intro y hy
        rw [Set.uIcc_of_le hL.le] at hy
        simp only
        unfold OMA.S_mo_264796.negPartSq
        rcases (hu0 y hy).lt_or_eq with h | h
        · rw [if_neg (not_le.mpr h)]
        · rw [← h]; simp
    have hEt : E t ≤ 0 := by
      rw [← hE0]
      exact hanti ⟨le_rfl, hT⟩ ht ht.1
    by_contra hneg
    have hlt : u t x < 0 := not_le.mp hneg
    have hpos : 0 < E t := by
      simp only [hE]
      apply intervalIntegral.integral_pos hL
      · exact OMA.x213w5_cont.comp_continuousOn (hcont t ht)
      · intro y _
        exact OMA.x213w5_nonneg _
      · exact ⟨x, hx, OMA.x213w5_pos _ hlt⟩
    linarith
