import OMAStatements.S_mo_370031
import Mathlib

-- Credit: @pankajarm

open Topology Filter

namespace OMAX370031

open OMA.S_mo_370031

lemma itd_zero {f : ℝ → ℝ} {x : ℝ} (hx : x ∉ tsupport f) (n : ℕ) :
    iteratedDeriv n f x = 0 := by
  have h : f =ᶠ[𝓝 x] (fun _ => (0:ℝ)) := notMem_tsupport_iff_eventuallyEq.mp hx
  rw [h.iteratedDeriv_eq]
  simp

lemma itd_vanish_of_iter (g : ℝ → ℝ) (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (R : ℝ)
    (hR : tsupport g ⊆ Metric.closedBall 0 R) :
    ∀ n : ℕ, (∀ y, iteratedDeriv n g y = 0) → ∀ y, g y = 0 := by
  intro n
  induction n with
  | zero => intro h y; simpa using h y
  | succ n ih =>
    intro h
    apply ih
    have hd : Differentiable ℝ (iteratedDeriv n g) :=
      (hg.differentiable_iteratedDeriv n (by exact_mod_cast WithTop.coe_lt_top _))
    have hc := is_const_of_deriv_eq_zero hd (fun y => by
      rw [← iteratedDeriv_succ]; exact h y)
    have hout : (|R| + 1) ∉ tsupport g := by
      intro hm
      have := hR hm
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
      have h1 : |(|R| + 1)| = |R| + 1 := abs_of_pos (by positivity)
      rw [h1] at this
      linarith [le_abs_self R]
    intro y
    rw [hc y (|R| + 1)]
    exact itd_zero hout n

noncomputable def coefs (ψ : TF) (n : ℕ) : ℝ := iteratedDeriv n (ψ : ℝ → ℝ) n

lemma coefs_zero_of (ψ : TF) (R : ℝ) (hR : tsupport (ψ : ℝ → ℝ) ⊆ Metric.closedBall 0 R)
    (n : ℕ) (hn : R < n) : coefs ψ n = 0 := by
  apply itd_zero
  intro hm
  have := hR hm
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (Nat.cast_nonneg _)] at this
  linarith

lemma coefs_finite (ψ : TF) : (Function.support (coefs ψ)).Finite := by
  obtain ⟨R, hR⟩ := (TestFunction.hasCompactSupport ψ).isCompact.isBounded.subset_closedBall 0
  apply (Set.finite_Iic ⌈R⌉₊).subset
  intro n hn
  by_contra h
  simp only [Set.mem_Iic, not_le] at h
  apply hn
  apply coefs_zero_of ψ R hR n
  have : (⌈R⌉₊ : ℝ) < n := by exact_mod_cast h
  linarith [Nat.le_ceil R]

lemma cd (ψ : TF) (m : ℕ) : ContDiff ℝ m (ψ : ℝ → ℝ) :=
  (TestFunction.contDiff ψ).of_le (by exact_mod_cast le_top)

noncomputable def T : TF →ₗ[ℝ] ℝ where
  toFun ψ := ∑' n, coefs ψ n
  map_add' ψ χ := by
    have e : coefs (ψ + χ) = coefs ψ + coefs χ := by
      funext n
      simp only [coefs, Pi.add_apply]
      have e2 : ((ψ + χ : TF) : ℝ → ℝ) = (ψ : ℝ → ℝ) + χ := rfl
      rw [e2, iteratedDeriv_add (cd ψ n).contDiffAt (cd χ n).contDiffAt]
    rw [e]
    exact Summable.tsum_add (summable_of_hasFiniteSupport (coefs_finite ψ))
      (summable_of_hasFiniteSupport (coefs_finite χ))
  map_smul' c ψ := by
    have e : coefs (c • ψ) = fun n => c * coefs ψ n := by
      funext n
      simp only [coefs]
      have e2 : ((c • ψ : TF) : ℝ → ℝ) = fun x => c * ψ x := rfl
      rw [e2, iteratedDeriv_const_mul_field]
    simp only [RingHom.id_apply, smul_eq_mul]
    rw [e, tsum_mul_left]

lemma T_apply (ψ : TF) : T ψ = ∑' n, coefs ψ n := rfl

lemma T_cont : Continuous T := by
  rw [TestFunction.continuous_iff_continuous_comp]
  intro K hK
  obtain ⟨R, hR⟩ := K.isCompact.isBounded.subset_closedBall 0
  have e : (T ∘ TestFunction.ofSupportedIn hK) = fun f =>
      ∑ n ∈ Finset.range (⌈R⌉₊ + 1),
        ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ n f (n : ℝ) (fun _ => 1) := by
    funext f
    simp only [Function.comp_apply, T_apply, ContDiffMapSupportedIn.structureMapCLM_top_apply]
    rw [tsum_eq_sum (s := Finset.range (⌈R⌉₊ + 1))]
    · apply Finset.sum_congr rfl
      intro n _
      rw [coefs, iteratedDeriv_eq_iteratedFDeriv]
      rfl
    · intro n hn
      simp only [Finset.mem_range, not_lt] at hn
      apply coefs_zero_of _ R ((ContDiffMapSupportedIn.tsupport_subset f).trans hR)
      have : ((⌈R⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
      push_cast at this
      linarith [Nat.le_ceil R]
  rw [e]
  refine continuous_finsetSum _ (fun n _ => ?_)
  have h1 := (ContDiffMapSupportedIn.structureMapCLM ℝ (E := ℝ) (F := ℝ) (K := K) ⊤ n).continuous
  exact (continuous_eval_const _).comp
    ((continuous_eval_const _).comp h1)

lemma itd_affine (β : ℝ → ℝ) (hβ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) β) (c L N y0 : ℝ) (j : ℕ) (x : ℝ) :
    iteratedDeriv j (fun x => c * β (L * (x - N) + y0)) x =
      c * (L ^ j * iteratedDeriv j β (L * (x - N) + y0)) := by
  have hcd : ContDiff ℝ j (fun w => β (w + y0)) :=
    (hβ.comp (contDiff_id.add contDiff_const)).of_le (by exact_mod_cast le_top)
  have h1 : iteratedDeriv j (fun x => c * β (L * (x - N) + y0)) x =
      c * iteratedDeriv j (fun x => β (L * (x - N) + y0)) x :=
    iteratedDeriv_const_mul_field c (fun x => β (L * (x - N) + y0))
  have h2 : iteratedDeriv j (fun x => β (L * (x - N) + y0)) =
      fun t => iteratedDeriv j (fun z => β (L * z + y0)) (t - N) :=
    iteratedDeriv_comp_sub_const j (fun z => β (L * z + y0)) N
  have h3 : iteratedDeriv j (fun z => β (L * z + y0)) =
      fun t => L ^ j * iteratedDeriv j (fun w => β (w + y0)) (L * t) :=
    iteratedDeriv_comp_const_mul (f := fun w => β (w + y0)) hcd L
  have h4 : iteratedDeriv j (fun w => β (w + y0)) = fun t => iteratedDeriv j β (t + y0) :=
    iteratedDeriv_comp_add_const j β y0
  rw [h1, h2, h3, h4]

lemma bump (K : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ ψ : TF, (∀ j ≤ K, ∀ x, |iteratedDeriv j (ψ : ℝ → ℝ) x| < δ) ∧
      (∀ j x, 1 ≤ |x - ((K + 1 : ℕ) : ℝ)| → iteratedDeriv j (ψ : ℝ → ℝ) x = 0) ∧
      |T ψ| = 1 := by
  let β : ContDiffBump (0 : ℝ) := ⟨1/4, 1/2, by norm_num, by norm_num⟩
  have hβs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (β : ℝ → ℝ) := β.contDiff
  have hβt : tsupport (β : ℝ → ℝ) = Metric.closedBall 0 (1/2) := β.tsupport_eq
  obtain ⟨y0, hy0⟩ : ∃ y0, iteratedDeriv (K + 1) (β : ℝ → ℝ) y0 ≠ 0 := by
    by_contra h
    push Not at h
    have h0 := itd_vanish_of_iter _ hβs (1/2) hβt.le (K + 1) h 0
    have h1 : β 0 = 1 := β.one_of_mem_closedBall (by simpa using β.rIn_pos.le)
    rw [h1] at h0
    norm_num at h0
  have hy0b : |y0| ≤ 1/2 := by
    by_contra hc
    apply hy0
    apply itd_zero
    rw [hβt, Metric.mem_closedBall, Real.dist_eq, sub_zero]
    exact hc
  set a := iteratedDeriv (K + 1) (β : ℝ → ℝ) y0 with ha
  have hapos : 0 < |a| := abs_pos.mpr hy0
  have hbd : ∀ j ∈ Finset.range (K + 1), ∀ᶠ M in atTop,
      ∀ y, |iteratedDeriv j (β : ℝ → ℝ) y| ≤ M := by
    intro j _
    have hcs : HasCompactSupport (iteratedDeriv j (β : ℝ → ℝ)) := by
      apply HasCompactSupport.intro (isCompact_closedBall (0:ℝ) (1/2))
      intro y hy
      apply itd_zero
      rw [hβt]; exact hy
    obtain ⟨M, hM⟩ := (hβs.continuous_iteratedDeriv j
      (by exact_mod_cast le_top)).bounded_above_of_compact_support hcs
    filter_upwards [eventually_ge_atTop M] with M' hM' y
    exact (hM y).trans hM'
  obtain ⟨M, hM⟩ := ((Filter.eventually_all_finset _).2 hbd).exists
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 (by simp) 0)
  set L : ℝ := max 4 (M / (|a| * δ) + 1) with hL
  have hL4 : 4 ≤ L := le_max_left _ _
  have hL0 : 0 < L := by linarith
  have hML : M < δ * L * |a| := by
    have h1 : M / (|a| * δ) < L := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    rw [div_lt_iff₀ (by positivity)] at h1
    linarith [show L * (|a| * δ) = δ * L * |a| by ring]
  set c : ℝ := 1 / (L ^ (K + 1) * a) with hc
  set N : ℝ := ((K + 1 : ℕ) : ℝ) with hN
  let f : ℝ → ℝ := fun x => c * β (L * (x - N) + y0)
  have hfz : ∀ x, 1/4 < |x - N| → f x = 0 := by
    intro x hx
    show c * β (L * (x - N) + y0) = 0
    rw [β.zero_of_le_dist, mul_zero]
    rw [Real.dist_eq, sub_zero]
    show 1/2 ≤ |L * (x - N) + y0|
    have h1 : L * (1/4) ≤ L * |x - N| := by nlinarith
    have h2 : |L * (x - N)| ≤ |L * (x - N) + y0| + |y0| := by
      have := abs_add_le (L * (x - N) + y0) (-y0)
      simpa using this
    rw [abs_mul, abs_of_pos hL0] at h2
    linarith
  have hsupp : Function.support f ⊆ Metric.closedBall N (1/4) := by
    intro x hx
    rw [Metric.mem_closedBall, Real.dist_eq]
    by_contra h
    exact hx (hfz x (lt_of_not_ge h))
  have htsupp : tsupport f ⊆ Metric.closedBall N (1/4) :=
    closure_minimal hsupp Metric.isClosed_closedBall
  have hfcd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f :=
    contDiff_const.mul (hβs.comp ((contDiff_const.mul (contDiff_id.sub contDiff_const)).add
      contDiff_const))
  have hfcs : HasCompactSupport f := HasCompactSupport.intro (isCompact_closedBall N (1/4))
    (fun x hx => hfz x (by rw [Metric.mem_closedBall, Real.dist_eq] at hx; linarith))
  let ψ : TF := ⟨f, hfcd, hfcs, by simp⟩
  have hψf : (ψ : ℝ → ℝ) = f := rfl
  have hout : ∀ j x, 1 ≤ |x - N| → iteratedDeriv j (ψ : ℝ → ℝ) x = 0 := by
    intro j x hx
    rw [hψf]
    apply itd_zero
    intro hm
    have := htsupp hm
    rw [Metric.mem_closedBall, Real.dist_eq] at this
    linarith
  refine ⟨ψ, ?_, hout, ?_⟩
  · intro j hj x
    rw [hψf, itd_affine _ hβs]
    have hB := hM j (Finset.mem_range.2 (Nat.lt_succ_of_le hj)) (L * (x - N) + y0)
    have hLj : L ^ j ≤ L ^ K := pow_le_pow_right₀ (by linarith) hj
    have hcabs : |c| = 1 / (L ^ (K + 1) * |a|) := by
      rw [hc, abs_div, abs_one, abs_mul, abs_of_pos (pow_pos hL0 _)]
    calc |c * (L ^ j * iteratedDeriv j (β : ℝ → ℝ) (L * (x - N) + y0))|
        = |c| * (L ^ j * |iteratedDeriv j (β : ℝ → ℝ) (L * (x - N) + y0)|) := by
          rw [abs_mul, abs_mul, abs_of_pos (pow_pos hL0 j)]
      _ ≤ |c| * (L ^ K * M) := by
          gcongr
      _ < δ := by
          rw [hcabs, pow_succ, div_mul_eq_mul_div, one_mul, div_lt_iff₀ (by positivity)]
          have := mul_lt_mul_of_pos_left hML (pow_pos hL0 K)
          linarith [show L ^ K * (δ * L * |a|) = δ * (L ^ K * L * |a|) by ring]
  · rw [T_apply, tsum_eq_single (K + 1)]
    · rw [coefs, hψf, itd_affine _ hβs]
      have e : L * ((((K + 1 : ℕ) : ℝ)) - N) + y0 = y0 := by rw [hN]; ring
      rw [e, ← ha, hc]
      have : L ^ (K + 1) * a ≠ 0 := mul_ne_zero (pow_ne_zero _ hL0.ne') hy0
      rw [show 1 / (L ^ (K + 1) * a) * (L ^ (K + 1) * a) = 1 by field_simp]
      simp
    · intro n hn
      rw [coefs]
      apply hout
      have h1 : (n : ℤ) ≠ ((K + 1 : ℕ) : ℤ) := by exact_mod_cast hn
      have h2 : 1 ≤ |((n : ℤ) : ℝ) - (((K + 1 : ℕ) : ℤ) : ℝ)| := by
        rw [← Int.cast_sub, ← Int.cast_abs]
        have : (1 : ℤ) ≤ |(n : ℤ) - ((K + 1 : ℕ) : ℤ)| :=
          Int.one_le_abs (sub_ne_zero.mpr h1)
        exact_mod_cast this
      rw [hN]
      simpa using h2

end OMAX370031

theorem OMA.solution : type_of% @OMA.S_mo_370031.main := by
  refine ⟨OMAX370031.T, OMAX370031.T_cont, fun hc => ?_⟩
  have hB := @TopologicalSpace.isTopologicalBasis_of_subbasis OMA.S_mo_370031.TF
    OMA.S_mo_370031.whitneyTopology _ rfl
  have hU : IsOpen[OMA.S_mo_370031.whitneyTopology]
      (OMAX370031.T ⁻¹' Set.Ioo (-1) 1) :=
    @Continuous.isOpen_preimage _ _ OMA.S_mo_370031.whitneyTopology _ _ hc _ isOpen_Ioo
  have h0 : (0 : OMA.S_mo_370031.TF) ∈ OMAX370031.T ⁻¹' Set.Ioo (-1) 1 := by simp
  obtain ⟨v, hv, h0v, hvU⟩ := @TopologicalSpace.IsTopologicalBasis.exists_subset_of_mem_open _
    OMA.S_mo_370031.whitneyTopology _ hB _ _ h0 hU
  obtain ⟨F, ⟨hFfin, hFS⟩, rfl⟩ := hv
  have hK : ∀ s ∈ F, ∀ᶠ K in atTop, ∃ (φ : OMA.S_mo_370031.TF) (k : ℕ) (f : ℕ → ℝ → ℝ),
      (∀ j, Continuous (f j)) ∧ (∀ j x, 0 < f j x) ∧
      s = OMA.S_mo_370031.whitneyBall φ k f ∧ k ≤ K := by
    intro s hs
    obtain ⟨φ, k, f, h1, h2, rfl⟩ := hFS hs
    filter_upwards [eventually_ge_atTop k] with K hK
    exact ⟨φ, k, f, h1, h2, rfl, hK⟩
  obtain ⟨K, hK⟩ := (hFfin.eventually_all.2 hK).exists
  have hδ : ∀ s ∈ F, ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ ψ : OMA.S_mo_370031.TF,
      (∀ j ≤ K, ∀ x, |iteratedDeriv j (ψ : ℝ → ℝ) x| < δ) →
      (∀ j x, 1 ≤ |x - ((K + 1 : ℕ) : ℝ)| → iteratedDeriv j (ψ : ℝ → ℝ) x = 0) → ψ ∈ s := by
    intro s hs
    obtain ⟨φ, k, f, hfc, hfp, rfl, hkK⟩ := hK s hs
    have h0s : (0 : OMA.S_mo_370031.TF) ∈ OMA.S_mo_370031.whitneyBall φ k f := h0v _ hs
    have hφ : ∀ j ≤ k, ∀ x, |iteratedDeriv j (φ : ℝ → ℝ) x| < f j x := by
      intro j hj x
      have := h0s j hj x
      have e : iteratedDeriv j ((0 : OMA.S_mo_370031.TF) : ℝ → ℝ) x = 0 := by
        have e2 : ((0 : OMA.S_mo_370031.TF) : ℝ → ℝ) = fun _ => 0 := rfl
        rw [e2]; simp
      rwa [e, zero_sub, abs_neg] at this
    have hj : ∀ j ∈ Finset.range (k + 1), ∀ᶠ δ in 𝓝[>] (0:ℝ),
        ∀ x ∈ Set.Icc (((K + 1 : ℕ) : ℝ) - 1) (((K + 1 : ℕ) : ℝ) + 1),
          |iteratedDeriv j (φ : ℝ → ℝ) x| + δ < f j x := by
      intro j hj
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hcont : ContinuousOn (fun x => f j x - |iteratedDeriv j (φ : ℝ → ℝ) x|)
          (Set.Icc (((K + 1 : ℕ) : ℝ) - 1) (((K + 1 : ℕ) : ℝ) + 1)) :=
        ((hfc j).sub ((OMAX370031.cd φ j).continuous_iteratedDeriv j le_rfl).abs).continuousOn
      obtain ⟨x0, hx0, hmin⟩ := isCompact_Icc.exists_isMinOn
        (Set.nonempty_Icc.2 (by linarith)) hcont
      have hpos : 0 < f j x0 - |iteratedDeriv j (φ : ℝ → ℝ) x0| := by linarith [hφ j hjk x0]
      filter_upwards [Ioo_mem_nhdsGT hpos] with δ hδ x hx
      have := hmin hx
      simp only [Set.mem_ofPred_eq] at this
      linarith [hδ.2]
    filter_upwards [(Filter.eventually_all_finset _).2 hj] with δ hδ ψ hψ1 hψ2
    show ∀ j ≤ k, ∀ x, _
    intro j hjk x
    have hjK : j ≤ K := hjk.trans hkK
    by_cases hx : x ∈ Set.Icc (((K + 1 : ℕ) : ℝ) - 1) (((K + 1 : ℕ) : ℝ) + 1)
    · have h1 := hδ j (Finset.mem_range.2 (Nat.lt_succ_of_le hjk)) x hx
      have h2 := hψ1 j hjK x
      have h3 := abs_sub (iteratedDeriv j (ψ : ℝ → ℝ) x) (iteratedDeriv j (φ : ℝ → ℝ) x)
      linarith
    · have : 1 ≤ |x - ((K + 1 : ℕ) : ℝ)| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
        rcases hx with hx | hx
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      rw [hψ2 j x this, zero_sub, abs_neg]
      exact hφ j hjk x
  obtain ⟨δ, hδF, hδpos⟩ := ((hFfin.eventually_all.2 hδ).and self_mem_nhdsWithin).exists
  obtain ⟨ψ, hψ1, hψ2, hψT⟩ := OMAX370031.bump K δ hδpos
  have hψv : ψ ∈ ⋂₀ F := fun s hs => hδF s hs ψ hψ1 hψ2
  have := hvU hψv
  simp only [Set.mem_preimage, Set.mem_Ioo] at this
  cases abs_cases (OMAX370031.T ψ) <;> linarith
