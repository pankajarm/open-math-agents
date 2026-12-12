import OMAStatements.S_mo_347449
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_347449

theorem core {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (v : E → E) (A : E →L[ℝ] E) (p : E) (hA : HasFDerivAt v A p) (hv0 : v p = 0)
    (φ : ℝ → E → E) (h0 : ∀ x, φ 0 x = x)
    (hd : ∀ x t, HasDerivAt (fun s => φ s x) (v (φ t x)) t)
    (t : ℝ) (ht : 0 ≤ t) (c : ℝ) (hc : 0 < c) :
    ∃ δ > 0, ∀ h : E, ‖h‖ < δ →
      ‖φ t (p + h) - p - NormedSpace.exp (t • A) h‖ ≤ c * ‖h‖ := by
  have hexpd : ∀ s : ℝ, HasDerivAt (fun u : ℝ => NormedSpace.exp (u • A))
      (A * NormedSpace.exp (s • A)) s := fun s => hasDerivAt_exp_smul_const' A s
  obtain ⟨M0, hM0⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t)).exists_bound_of_continuousOn
    (f := fun u : ℝ => NormedSpace.exp (u • A))
    (fun u _ => (hexpd u).continuousAt.continuousWithinAt)
  set M := max M0 1 with hMdef
  have hM1 : 1 ≤ M := le_max_right _ _
  have hM : ∀ s ∈ Set.Icc 0 t, ‖NormedSpace.exp (s • A)‖ ≤ M :=
    fun s hs => (hM0 s hs).trans (le_max_left _ _)
  set K := ‖A‖ + 1 with hKdef
  have hK : 0 < K := by positivity
  set Cg := (Real.exp (K * t) - 1) / K with hCgdef
  have hCg : 0 ≤ Cg := by
    apply div_nonneg _ hK.le
    have : 1 ≤ Real.exp (K * t) := Real.one_le_exp (by positivity)
    linarith
  set ε := min 1 (c / (M * Cg + 1)) with hεdef
  have hMC : 0 < M * Cg + 1 := by positivity
  have hε : 0 < ε := lt_min one_pos (div_pos hc hMC)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεc : ε * M * Cg ≤ c := by
    have h1 : ε ≤ c / (M * Cg + 1) := min_le_right _ _
    rw [le_div_iff₀ hMC] at h1
    nlinarith
  have hlo := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hA)
  have hev := (Asymptotics.isLittleO_iff.mp hlo) hε
  obtain ⟨ρ, hρ, hρH⟩ := Metric.eventually_nhds_iff.mp hev
  have hden : 0 < M * (1 + Cg) + 1 := by positivity
  refine ⟨ρ / (M * (1 + Cg) + 1), div_pos hρ hden, ?_⟩
  intro h hh
  rw [lt_div_iff₀ hden] at hh
  set y : ℝ → E := fun s => φ s (p + h) - p with hydef
  set z : ℝ → E := fun s => NormedSpace.exp (s • A) h with hzdef
  set f : ℝ → E := fun s => y s - z s with hfdef
  have hy : ∀ s, HasDerivAt y (v (φ s (p + h))) s := fun s => (hd (p + h) s).sub_const p
  have hz : ∀ s, HasDerivAt z (A (z s)) s := by
    intro s
    have := (hexpd s).clm_apply (hasDerivAt_const s h)
    simpa [hzdef] using this
  have hf : ∀ s, HasDerivAt f (v (φ s (p + h)) - A (z s)) s := fun s => (hy s).sub (hz s)
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun s => (hf s).continuousAt
  have hf0 : f 0 = 0 := by simp [hfdef, hydef, hzdef, h0]
  have hzb : ∀ s ∈ Set.Icc 0 t, ‖z s‖ ≤ M * ‖h‖ := fun s hs =>
    (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact hM s hs)
  have claim : ∀ s ∈ Set.Icc 0 t, (∀ u ∈ Set.Ico 0 s, ‖y u‖ < ρ) →
      ‖f s‖ ≤ ε * M * Cg * ‖h‖ := by
    intro s hs hyu
    have G := norm_le_gronwallBound_of_norm_deriv_right_le (a := 0) (b := s) (δ := 0) (K := K)
      (ε := ε * M * ‖h‖) hfc.continuousOn (fun u _ => (hf u).hasDerivWithinAt)
      (by simp [hf0]) ?_ s ⟨hs.1, le_rfl⟩
    · rw [gronwallBound_of_K_ne_0 hK.ne'] at G
      simp only [zero_mul, zero_add, sub_zero] at G
      refine G.trans ?_
      have he : Real.exp (K * s) ≤ Real.exp (K * t) :=
        Real.exp_le_exp.mpr (by nlinarith [hs.2])
      have hnn : 0 ≤ ε * M * ‖h‖ := by positivity
      calc ε * M * ‖h‖ / K * (Real.exp (K * s) - 1)
          ≤ ε * M * ‖h‖ / K * (Real.exp (K * t) - 1) := by gcongr
        _ = ε * M * Cg * ‖h‖ := by rw [hCgdef]; ring
    · intro u hu
      have hut : u ∈ Set.Icc 0 t := ⟨hu.1, hu.2.le.trans hs.2⟩
      have hyl := hyu u hu
      have hlo' := hρH (y := y u) (by simpa using hyl)
      have hφ : φ u (p + h) = p + y u := by simp [hydef]
      rw [hv0, sub_zero] at hlo'
      rw [hφ]
      have hyz : y u = f u + z u := by simp [hfdef]
      have hA' : ‖A (y u - z u)‖ ≤ ‖A‖ * ‖f u‖ := by
        have : y u - z u = f u := by simp [hfdef]
        rw [this]; exact ContinuousLinearMap.le_opNorm _ _
      have hyn : ‖y u‖ ≤ ‖f u‖ + M * ‖h‖ := by
        rw [hyz]; exact (norm_add_le _ _).trans (by linarith [hzb u hut])
      calc ‖v (p + y u) - A (z u)‖
          = ‖(v (p + y u) - A (y u)) + A (y u - z u)‖ := by
              rw [show A (y u - z u) = A (y u) - A (z u) from map_sub A _ _]
              congr 1; abel
        _ ≤ ‖v (p + y u) - A (y u)‖ + ‖A (y u - z u)‖ := norm_add_le _ _
        _ ≤ ε * ‖y u‖ + ‖A‖ * ‖f u‖ := add_le_add hlo' hA'
        _ ≤ ε * (‖f u‖ + M * ‖h‖) + ‖A‖ * ‖f u‖ := by gcongr
        _ ≤ K * ‖f u‖ + ε * M * ‖h‖ := by
            rw [hKdef]; nlinarith [norm_nonneg (f u)]
  have hyc : Continuous y := continuous_iff_continuousAt.2 fun s => (hy s).continuousAt
  have hsmall : ∀ s ∈ Set.Icc 0 t, ‖f s‖ ≤ ε * M * Cg * ‖h‖ → ‖y s‖ < ρ := by
    intro s hs hfs
    have hyz : y s = f s + z s := by simp [hfdef]
    have : ‖y s‖ ≤ ‖f s‖ + ‖z s‖ := by rw [hyz]; exact norm_add_le _ _
    have hzs := hzb s hs
    have : ε * M * Cg * ‖h‖ ≤ M * Cg * ‖h‖ := by
      have : 0 ≤ M * Cg * ‖h‖ := by positivity
      nlinarith
    nlinarith [norm_nonneg h]
  have hall : ∀ s ∈ Set.Icc 0 t, ‖y s‖ < ρ := by
    by_contra hcon
    push Not at hcon
    set T := Set.Icc 0 t ∩ {u | ρ ≤ ‖y u‖} with hTdef
    have hTne : T.Nonempty := by
      obtain ⟨s, hs, hs'⟩ := hcon; exact ⟨s, hs, hs'⟩
    have hTc : IsClosed T := isClosed_Icc.inter (isClosed_le continuous_const hyc.norm)
    have hTb : BddBelow T := ⟨0, fun u hu => hu.1.1⟩
    have hmem := hTc.csInf_mem hTne hTb
    have hbelow : ∀ u ∈ Set.Ico 0 (sInf T), ‖y u‖ < ρ := by
      intro u hu
      by_contra hn
      push Not at hn
      have : u ∈ T := ⟨⟨hu.1, hu.2.le.trans hmem.1.2⟩, hn⟩
      have := csInf_le hTb this
      linarith [hu.2]
    have := hsmall _ hmem.1 (claim _ hmem.1 hbelow)
    have h2 : ρ ≤ ‖y (sInf T)‖ := hmem.2
    linarith
  have hft := claim t ⟨ht, le_rfl⟩ (fun u hu => hall u ⟨hu.1, hu.2.le⟩)
  have : f t = φ t (p + h) - p - NormedSpace.exp (t • A) h := by simp [hfdef, hydef, hzdef]
  rw [← this]
  refine hft.trans ?_
  have := norm_nonneg h
  nlinarith

end OMA.S_mo_347449

theorem OMA.solution : type_of% @OMA.S_mo_347449.main := by
  intro E _ _ _ v hv p hp φ h0 hd t
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  set A := fderiv ℝ v p
  have hA : HasFDerivAt v A p := (hv.differentiable one_ne_zero p).hasFDerivAt
  have core' : ∀ c > 0, ∃ δ > 0, ∀ h : E, ‖h‖ < δ →
      ‖φ t (p + h) - p - NormedSpace.exp (t • A) h‖ ≤ c * ‖h‖ := by
    intro c hc
    rcases le_total 0 t with ht | ht
    · exact OMA.S_mo_347449.core v A p hA hp φ h0 hd t ht c hc
    · have hd' : ∀ x s, HasDerivAt (fun s => φ (-s) x) (-v (φ (-s) x)) s := by
        intro x s
        have := (hd x (-s)).scomp s (hasDerivAt_neg s)
        simpa [Function.comp_def] using this
      have := OMA.S_mo_347449.core (fun x => -v x) (-A) p hA.neg (by simp [hp])
        (fun s x => φ (-s) x) (by simp [h0]) hd' (-t) (by linarith) c hc
      simpa only [neg_neg, smul_neg, neg_smul] using this
  have hfix : φ t p = p := by
    obtain ⟨δ, hδ, H⟩ := core' 1 one_pos
    have := H 0 (by simpa using hδ)
    simpa [sub_eq_zero] using this
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, H⟩ := core' c hc
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, fun h hh => ?_⟩
  rw [dist_zero_right] at hh
  rw [hfix]
  exact H h hh
