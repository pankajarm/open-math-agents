import OMAStatements.S_mo_369888

open OMA.S_mo_369888 Filter
open scoped Topology BigOperators

private def skyscraperIdeal : DifferentialIdeal where
  mem x f := AnalyticAt ℂ f x ∧ (x ≠ 0 ∨ f =ᶠ[𝓝 x] 0)
  analytic h := h.1
  congr h hfg := ⟨h.1.congr hfg, h.2.imp id fun h0 => hfg.symm.trans h0⟩
  local_mem {x f} h := by
    have ha := h.1.eventually_analyticAt
    rcases h.2 with hx | h0
    · have hne : ∀ᶠ y in 𝓝 x, y ≠ 0 := isOpen_ne.mem_nhds hx
      exact ha.and (hne.mono fun _ hy => Or.inl hy)
    · have h0' : ∀ᶠ y in 𝓝 x, f =ᶠ[𝓝 y] 0 := h0.eventually_nhds
      exact ha.and (h0'.mono fun _ hy => Or.inr hy)
  zero_mem x := ⟨analyticAt_const, Or.inr EventuallyEq.rfl⟩
  sub_mem hf hg := ⟨hf.1.sub hg.1, by
    rcases hf.2 with hx | hf0
    · exact Or.inl hx
    · rcases hg.2 with hx | hg0
      · exact Or.inl hx
      · right
        filter_upwards [hf0, hg0] with z hfz hgz
        simp [hfz, hgz]⟩
  mul_mem hf hg := ⟨hf.mul hg.1, by
    rcases hg.2 with hx | hg0
    · exact Or.inl hx
    · right
      filter_upwards [hg0] with z hgz
      simp [hgz]⟩
  deriv_mem {x f} hf := ⟨hf.1.deriv, by
    rcases hf.2 with hx | hf0
    · exact Or.inl hx
    · right
      have h' : deriv f =ᶠ[𝓝 _] deriv (0 : ℂ → ℂ) := hf0.deriv
      simpa using h'⟩

theorem OMA.solution : type_of% @OMA.S_mo_369888.main := by
  refine ⟨skyscraperIdeal, ?_⟩
  intro hlf
  obtain ⟨U, hUopen, h0U, n, b, hb_an, hbasis⟩ := hlf 0
  obtain ⟨r, hrpos, hrball⟩ := Metric.isOpen_iff.mp hUopen 0 h0U
  let y : ℂ := ((r / 2 : ℝ) : ℂ)
  have hy_ne : y ≠ 0 := by
    simp only [y, ne_eq, Complex.ofReal_eq_zero]
    linarith
  have hyU : y ∈ U := by
    apply hrball
    rw [Metric.mem_ball, dist_zero_right]
    simp only [y, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < r / 2)]
    linarith
  have hn0 : n = 0 := by
    by_contra hnpos
    have hpos : 0 < n := Nat.pos_of_ne_zero hnpos
    obtain ⟨c, hc_an, _, huniq⟩ := hbasis y hyU (fun _ => 0) analyticAt_const
    have h1 : ∀ i : Fin n, c i =ᶠ[𝓝 y] fun _ => 0 := by
      refine huniq (fun _ _ => 0) (fun _ => analyticAt_const) ?_
      refine ⟨?_, Or.inl hy_ne⟩
      simp only [zero_mul, Finset.sum_const_zero, sub_self]
      exact analyticAt_const
    have h2 : ∀ i : Fin n, c i =ᶠ[𝓝 y] fun _ => 1 := by
      refine huniq (fun _ _ => 1) (fun _ => analyticAt_const) ?_
      refine ⟨?_, Or.inl hy_ne⟩
      refine analyticAt_const.sub ?_
      exact Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul (hb_an i y hyU)
    have heq := (h1 ⟨0, hpos⟩).symm.trans (h2 ⟨0, hpos⟩)
    have hval := heq.self_of_nhds
    exact zero_ne_one hval
  subst hn0
  obtain ⟨c, _, hmem, _⟩ := hbasis 0 h0U (fun _ => 1) analyticAt_const
  simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at hmem
  rcases hmem.2 with h0ne | h10
  · exact h0ne rfl
  · have hval := h10.self_of_nhds
    exact one_ne_zero hval
