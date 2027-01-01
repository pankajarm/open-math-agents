import OMAStatements.S_arxiv_2605_22706_c2

open OMA.S_arxiv_2605_22706_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_22706_c2.main := by
  intro R K P L F D G W _ _ _ _ _ _ _ _ _ _ _ _ _ _
  intro κ J d q r pP pL pF pD pG hG hW fW hd hmod hq hfree hadd hker hL hD hscale
  have hF : κ F = J (0,-1,-1) := by
    have h := hfree W fW
    rw [hadd L G W pL pG hW, hadd F D G pF pD hG] at h
    have e : κ L + (J (0,-1,-1) + κ D) = 0 := by
      rw [hL, hD, ← map_add, ← map_add]
      exact J.map_zero
    exact add_right_cancel (add_left_cancel (h.trans e.symm))
  have hP : κ P = J (0,-d,-d) := by
    rw [hscale, hF, ← map_zsmul]
    change J (d • (0:ℤ), d • (-1:ℤ), d • (-1:ℤ)) = _
    simp [Int.zsmul_eq_mul]
  have hodd : q % 2 = 1 := by
    let m := d / 4
    have he : d = 4*m+2 := by unfold m; omega
    rw [he] at hq
    have hh : 2*q = 2 * (2 * (4*m^2 + 3*m) + 1) := hq.trans (by ring)
    omega
  have hn : κ P ≠ 0 := by
    rw [hP]
    intro h
    obtain ⟨a, b, c, ha, hb, hc⟩ := (hker _ _ _).mp h
    have ha' := (mul_eq_zero.mp ha.symm).resolve_right (ne_of_gt hd)
    subst a
    have hb' : b * d = 1 * d := by simp at hb; linarith
    have hb1 := mul_right_cancel₀ (ne_of_gt hd) hb'
    subst b
    simp at hc
    omega
  refine ⟨hP, hn, ?_, ?_⟩
  · rw [hP, ← map_add]
    change J (0+0, -d + -d, -d + -d) = 0
    apply (hker _ _ _).mpr
    refine ⟨0, 2, -d-q, ?_, ?_, ?_⟩ <;> ring
  · intro N U _ _ _ _ fN hU fU
    have pN : FinProj R N := by
      obtain ⟨n, ⟨e⟩⟩ := fN
      exact ⟨n, e.toLinearMap, e.symm.toLinearMap, e.symm_apply_apply⟩
    have hzero := hfree U fU
    rw [hadd P N U pP pN hU, hfree N fN, add_zero] at hzero
    exact hn hzero
