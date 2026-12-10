import OMAStatements.S_mo_390226
import Mathlib

open Set Filter Topology OMA.S_mo_390226 in
theorem OMA.solution : type_of% @OMA.S_mo_390226.main := by
  rintro ⟨A, -, -, hS, hD⟩
  obtain ⟨d, ⟨-, -, F, hF, hFd⟩, -⟩ := hD 1 one_pos
  -- eventually count A 1 t is nonzero
  have hc : ∀ᶠ t in (atTop : Filter ℝ), count A 1 t ≠ 0 := by
    filter_upwards [hS 1 one_pos] with t ht
    unfold count
    have := Set.ncard_pos ht.1 |>.mpr ht.2
    exact_mod_cast this.ne'
  have hF0 : F 0 = 0 := by
    have h : ∀ t, empirical A 1 t 0 = 0 := by
      intro t
      have : pairs A 0 t = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun p hp => ?_
        have h1 : p.1 < p.2 := hp.2.2.1
        have h2 : p.2 - p.1 < 0 := hp.2.2.2.2
        linarith
      simp [empirical, count, this]
    have := hF 0
    simp only [h] at this
    exact tendsto_nhds_unique this tendsto_const_nhds
  have hF1 : F 1 = 1 := by
    have := hF 1
    refine tendsto_nhds_unique this ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hc] with t ht
    simp [empirical, div_self ht]
  have hFnn : ∀ x, 0 ≤ F x := by
    intro x
    refine ge_of_tendsto (hF x) (Eventually.of_forall fun t => ?_)
    unfold empirical count
    positivity
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun x => (hFd x).continuousAt
  -- greatest zero in [0,1]
  have hK : IsCompact (Icc (0:ℝ) 1 ∩ F ⁻¹' {0}) :=
    isCompact_Icc.inter_right (isClosed_singleton.preimage hFc)
  obtain ⟨x0, ⟨hx0I, hx0z⟩, hx0g⟩ := hK.exists_isGreatest ⟨0, ⟨by simp, hF0⟩⟩
  have hx0z' : F x0 = 0 := hx0z
  have hx01 : x0 < 1 := by
    rcases lt_or_eq_of_le hx0I.2 with h | h
    · exact h
    · rw [h, hF1] at hx0z'; norm_num at hx0z'
  have hpos : ∀ y ∈ Ioo x0 1, 0 < F y := by
    intro y hy
    rcases lt_or_eq_of_le (hFnn y) with h | h
    · exact h
    · exfalso
      have := hx0g ⟨⟨by linarith [hx0I.1, hy.1], hy.2.le⟩, h.symm⟩
      linarith [hy.1]
  -- derivative vanishes on (x0,1)
  have hd0 : ∀ y ∈ Ioo x0 1, d y = 0 := by
    intro y hy
    have hy0 : 0 < y := lt_of_le_of_lt hx0I.1 hy.1
    have hFy := (hpos y hy).ne'
    obtain ⟨e, ⟨-, -, G, hG, hGd⟩, -⟩ := hD y hy0
    have hGF : ∀ x, G x = F (min x y) / F y := by
      intro x
      refine tendsto_nhds_unique (hG x) ?_
      refine ((hF (min x y)).div (hF y) hFy).congr' ?_
      filter_upwards [hc] with t ht
      have h1 : min (min x y) 1 = min x y := min_eq_left ((min_le_right _ _).trans hy.2.le)
      have h2 : min y 1 = y := min_eq_left hy.2.le
      simp only [empirical, h1, h2]
      exact div_div_div_cancel_right₀ ht _ _
    -- right side: G constant 1 on Ici y
    have hr : HasDerivWithinAt G 0 (Ici y) y := by
      refine (hasDerivWithinAt_const y (Ici y) (1:ℝ)).congr (fun x hx => ?_) ?_
      · rw [hGF, min_eq_right (mem_Ici.1 hx), div_self hFy]
      · rw [hGF, min_self, div_self hFy]
    have he : e y = 0 :=
      (uniqueDiffWithinAt_Ici y).eq_deriv _ (hGd y).hasDerivWithinAt hr
    -- left side: F = F y * G on Iic y
    have hl : HasDerivWithinAt F (F y * e y) (Iic y) y := by
      refine ((hGd y).hasDerivWithinAt.const_mul (F y)).congr (fun x hx => ?_) ?_
      · rw [hGF, min_eq_left (mem_Iic.1 hx)]; field_simp
      · rw [hGF, min_self]; field_simp
    have := (uniqueDiffWithinAt_Iic y).eq_deriv _ (hFd y).hasDerivWithinAt hl
    rw [this, he, mul_zero]
  obtain ⟨c, hc', hcs⟩ := exists_hasDerivAt_eq_slope F d hx01 hFc.continuousOn
    (fun x _ => hFd x)
  rw [hd0 c hc', hF1, hx0z', sub_zero] at hcs
  have : (1 - x0) ≠ 0 := by linarith
  rw [eq_div_iff this, zero_mul] at hcs
  norm_num at hcs

