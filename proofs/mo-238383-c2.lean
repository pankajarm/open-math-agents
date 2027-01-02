import OMAStatements.S_mo_238383_c2
import Mathlib

namespace P238383
open MeasureTheory OMA.S_mo_238383_c2

lemma exists_bump : ∃ ψ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ (∀ t, 1 / 2 < |t| → ψ t = 0) ∧ ψ 0 = 1 := by
  let f : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  refine ⟨f, f.contDiff, fun t ht => f.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact ht.le), ?_⟩
  exact f.one_of_mem_closedBall (by simp [f])

lemma deriv_zero {ψ : ℝ → ℝ} (h : ∀ t, 1 / 2 < |t| → ψ t = 0) : ∀ t, 1 / 2 < |t| → deriv ψ t = 0 := by
  intro t ht
  have hop : IsOpen {s : ℝ | 1 / 2 < |s|} := isOpen_lt continuous_const continuous_abs
  have : ψ =ᶠ[nhds t] fun _ => 0 := Filter.eventually_of_mem (hop.mem_nhds ht) fun s hs => h s hs
  rw [this.deriv_eq]; simp

/-- translates of a bump at the points b + 2 i -/
def tr (ψ : ℝ → ℝ) (b : ℝ) (i : ℕ) (t : ℝ) : ℝ := ψ (t - (b + 2 * i))

lemma tr_mul {ψ : ℝ → ℝ} (h : ∀ t, 1 / 2 < |t| → ψ t = 0) (b : ℝ) {i j : ℕ} (hij : i ≠ j) (t : ℝ) :
    tr ψ b i t * tr ψ b j t = 0 := by
  by_contra hc
  have h1 := left_ne_zero_of_mul hc
  have h2 := right_ne_zero_of_mul hc
  have h1' : |t - (b + 2 * i)| ≤ 1 / 2 := by by_contra h'; exact h1 (h _ (not_le.1 h'))
  have h2' : |t - (b + 2 * j)| ≤ 1 / 2 := by by_contra h'; exact h2 (h _ (not_le.1 h'))
  rw [abs_le] at h1' h2'
  rcases lt_or_gt_of_ne hij with h3 | h3
  · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h3
    linarith [h1'.1, h1'.2, h2'.1, h2'.2]
  · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h3
    linarith [h1'.1, h1'.2, h2'.1, h2'.2]

lemma sq_sum {ψ : ℝ → ℝ} (h : ∀ t, 1 / 2 < |t| → ψ t = 0) (b : ℝ) {n : ℕ} (c : Fin n → ℝ) (t : ℝ) :
    (∑ i, c i * tr ψ b i t) ^ 2 = ∑ i, (c i) ^ 2 * (tr ψ b i t) ^ 2 := by
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · ring
  · intro j _ hj
    have := tr_mul h b (fun e => hj (Fin.ext e.symm) : (i : ℕ) ≠ j) t
    linear_combination c i * c j * this
  · simp

lemma cs_of {ψ : ℝ → ℝ} (h : ∀ t, 1 / 2 < |t| → ψ t = 0) : HasCompactSupport ψ := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -(1 / 2 : ℝ)) (b := 1 / 2)) fun t ht => h t ?_
  by_contra h'
  exact ht (abs_le.1 (not_lt.1 h'))

lemma sq_zero {ψ : ℝ → ℝ} (h : ∀ t, 1 / 2 < |t| → ψ t = 0) : ∀ t, 1 / 2 < |t| → (fun t => (ψ t) ^ 2) t = 0 := by
  intro t ht
  show (ψ t) ^ 2 = 0
  rw [h t ht, zero_pow two_ne_zero]

lemma cont_sq {ψ : ℝ → ℝ} (hc : Continuous ψ) : Continuous fun t => (ψ t) ^ 2 := by fun_prop

lemma int_sq {ψ : ℝ → ℝ} (hc : Continuous ψ) (h : ∀ t, 1 / 2 < |t| → ψ t = 0) : Integrable fun t => (ψ t) ^ 2 :=
  (cont_sq hc).integrable_of_hasCompactSupport (cs_of (sq_zero h))

lemma int_sum {ψ : ℝ → ℝ} (hc : Continuous ψ) (h : ∀ t, 1 / 2 < |t| → ψ t = 0) (b : ℝ) {n : ℕ} (c : Fin n → ℝ) :
    ∫ t, (∑ i, c i * tr ψ b i t) ^ 2 = (∑ i, (c i) ^ 2) * ∫ t, (ψ t) ^ 2 := by
  have hint := int_sq hc h
  simp_rw [sq_sum h b c]
  rw [integral_finsetSum]
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul]
    congr 1
    exact integral_sub_right_eq_self (fun t => (ψ t) ^ 2) (b + 2 * (i : ℕ))
  · intro i _
    exact (hint.comp_sub_right (b + 2 * (i : ℕ))).const_mul _

lemma int_cyl (g : ℝ → ℝ) : ∫ z in Cyl, g z.1 = (∫ t, g t) * (2 * Real.pi) := by
  have := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) g (fun _ => (1 : ℝ)) Set.univ
    (Set.Icc 0 (2 * Real.pi))
  simp only [mul_one, setIntegral_univ] at this
  rw [Cyl, Measure.volume_eq_prod, this]
  simp [Real.pi_pos.le]

lemma intOn {u : ℝ → ℝ} (hu : HasCompactSupport u) (hs : tsupport u ⊆ Set.Ioi 0) (F : ℝ × ℝ → ℝ)
    (hF : ContinuousOn F (Set.Ioi 0 ×ˢ Set.univ)) (h0 : ∀ z : ℝ × ℝ, z.1 ∉ tsupport u → F z = 0) :
    IntegrableOn F Cyl := by
  have h1 : IntegrableOn F (tsupport u ×ˢ Set.Icc 0 (2 * Real.pi)) :=
    (hF.mono (Set.prod_mono hs (Set.subset_univ _))).integrableOn_compact (hu.isCompact.prod isCompact_Icc)
  refine h1.of_forall_sdiff_eq_zero (MeasurableSet.univ.prod measurableSet_Icc) ?_
  rintro z ⟨⟨-, hz⟩, hz'⟩
  exact h0 z fun h => hz' ⟨h, hz⟩

lemma general (ρ K : ℝ × ℝ → ℝ) (hρ : ContinuousOn ρ (Set.Ioi 0 ×ˢ Set.univ)) (hK : ContinuousOn K (Set.Ioi 0 ×ˢ Set.univ))
    (hK0 : ∀ z, 0 < z.1 → K z ≤ 0) (hinf : ∀ C : ℝ, ∃ T : ℝ, ∀ z : ℝ × ℝ, T ≤ z.1 → C ≤ ρ z)
    (lam : ℝ) (hlam : 0 < lam) (n : ℕ) : ManyBelow ρ K lam n := by
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ := exists_bump
  have hd0 := deriv_zero hψ0
  have hdc : Continuous (deriv ψ) := hψ.continuous_deriv (by simp)
  set A := ∫ t, (ψ t) ^ 2 with hA
  set B := ∫ t, (deriv ψ t) ^ 2 with hB
  have hApos : 0 < A := by
    refine (cont_sq hψ.continuous).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (cs_of (sq_zero hψ0)) (fun t => sq_nonneg _) (x := 0) (by simp [hψ1])
  have hB0 : 0 ≤ B := integral_nonneg fun t => sq_nonneg _
  obtain ⟨T, hT⟩ := hinf (B / (lam * A) + 1)
  set M := B / (lam * A) + 1 with hM
  have hM1 : 1 ≤ M := by have : 0 ≤ B / (lam * A) := by positivity
                         linarith
  have hMB : B < lam * M ^ 2 * A := by
    have h1 : B / (lam * A) < M ^ 2 := by nlinarith
    rw [div_lt_iff₀ (by positivity)] at h1
    linarith
  set b := max T 0 + 1 with hb
  have hzero : ∀ (i : ℕ) (t : ℝ), t ≤ b - 1 / 2 - 1 / 4 → tr ψ b i t = 0 := by
    intro i t ht
    refine hψ0 _ ?_
    rw [lt_abs]; right
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    linarith
  have hsmooth : ∀ i : ℕ, ContDiff ℝ (⊤ : ℕ∞) (tr ψ b i) := fun i => hψ.comp (contDiff_id.sub contDiff_const)
  have hcs : ∀ i : ℕ, HasCompactSupport (tr ψ b i) := by
    intro i
    refine HasCompactSupport.intro (isCompact_Icc (a := b + 2 * i - 1 / 2) (b := b + 2 * i + 1 / 2)) fun t ht => ?_
    refine hψ0 _ ?_
    by_contra h'
    have := abs_le.1 (not_lt.1 h')
    exact ht ⟨by linarith [this.1], by linarith [this.2]⟩
  have hli : LinearIndependent ℝ (fun i : Fin n => tr ψ b i) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have h1 : (∑ i, c i * tr ψ b i (b + 2 * (j : ℕ))) ^ 2 = 0 := by
      have := congrFun hc (b + 2 * (j : ℕ))
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      rw [this]; simp
    rw [sq_sum hψ0] at h1
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1 h1 j (Finset.mem_univ _)
    simpa [tr, hψ1] using h2
  refine ⟨Submodule.span ℝ (Set.range fun i : Fin n => tr ψ b i), ?_, ?_⟩
  · rw [finrank_span_eq_card hli]; simp
  intro u hu
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hu
  have huv : u = fun t => ∑ i, c i * tr ψ b i t := by
    rw [← hc]; funext t; simp
  have hus : ContDiff ℝ (⊤ : ℕ∞) u := by
    rw [huv]; exact ContDiff.sum fun i _ => contDiff_const.mul (hsmooth i)
  have hu0 : ∀ t, t ≤ b - 1 / 2 - 1 / 4 → u t = 0 := by
    intro t ht; rw [huv]; exact Finset.sum_eq_zero fun i _ => by rw [hzero i t ht, mul_zero]
  have hts : tsupport u ⊆ Set.Ici (b - 1 / 2 - 1 / 4) :=
    closure_minimal (fun t ht => by
      by_contra h'; exact ht (hu0 t (not_le.1 h').le)) isClosed_Ici
  have hbT : T ≤ b - 1 / 2 - 1 / 4 := by have := le_max_left T 0; linarith
  have hbp : 0 < b - 1 / 2 - 1 / 4 := by have := le_max_right T 0; linarith
  have hts0 : tsupport u ⊆ Set.Ioi 0 := fun t ht => lt_of_lt_of_le hbp (hts ht)
  have hucs : HasCompactSupport u := by
    refine HasCompactSupport.intro (isCompact_Icc (a := b - 1) (b := b + 2 * n + 1)) fun t ht => ?_
    rw [huv]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [show tr ψ b i t = 0 from ?_, mul_zero]
    refine hψ0 _ ?_
    by_contra h'
    have := abs_le.1 (not_lt.1 h')
    have hi : ((i : ℕ) : ℝ) ≤ n := by exact_mod_cast i.2.le
    have hi0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    exact ht ⟨by linarith [this.1], by linarith [this.2]⟩
  refine ⟨hus, hucs, hts0, fun hne => ?_⟩
  have hdu : deriv u = fun t => ∑ i, c i * tr (deriv ψ) b i t := by
    funext t
    rw [huv]
    have hder : ∀ i : Fin n, HasDerivAt (fun t => c i * tr ψ b i t) (c i * tr (deriv ψ) b i t) t := by
      intro i
      have h1 : HasDerivAt ψ (deriv ψ (t - (b + 2 * (i : ℕ)))) (t - (b + 2 * (i : ℕ))) :=
        (hψ.differentiable (by simp) _).hasDerivAt
      exact (h1.comp_sub_const t (b + 2 * (i : ℕ))).const_mul (c i)
    exact (HasDerivAt.fun_sum fun i _ => hder i).deriv
  have hS : 0 < ∑ i, (c i) ^ 2 := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg _) fun h0 => hne ?_
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (c i))).1 h0.symm
    rw [huv]; funext t
    exact Finset.sum_eq_zero fun i hi => by rw [pow_eq_zero_iff (by norm_num) |>.1 (this i hi), zero_mul]
  have hI1 : ∫ t, (u t) ^ 2 = (∑ i, (c i) ^ 2) * A := by rw [huv]; exact int_sum hψ.continuous hψ0 b c
  have hI2 : ∫ t, (deriv u t) ^ 2 = (∑ i, (c i) ^ 2) * B := by rw [hdu]; exact int_sum hdc hd0 b c
  have huc : ContinuousOn (fun z : ℝ × ℝ => u z.1) (Set.Ioi 0 ×ˢ Set.univ) := (hus.continuous.comp continuous_fst).continuousOn
  have hduc : ContinuousOn (fun z : ℝ × ℝ => deriv u z.1) (Set.Ioi 0 ×ˢ Set.univ) :=
    ((hus.continuous_deriv (by simp)).comp continuous_fst).continuousOn
  have hz1 : ∀ t, t ∉ tsupport u → u t = 0 := fun t ht => image_eq_zero_of_notMem_tsupport ht
  have hz2 : ∀ t, t ∉ tsupport u → deriv u t = 0 := fun t ht => by
    by_contra h'; exact ht (support_deriv_subset h')
  have hmeas : MeasurableSet Cyl := MeasurableSet.univ.prod measurableSet_Icc
  have hle1 : jacobiForm ρ K u ≤ ∫ z in Cyl, (deriv u z.1) ^ 2 := by
    refine setIntegral_mono_on ?_ ?_ hmeas ?_
    · exact intOn hucs hts0 _ ((hduc.pow 2).add (((continuousOn_const.mul hK).mul (huc.pow 2)).mul (hρ.pow 2)))
        fun z hz => by simp [hz1 _ hz, hz2 _ hz]
    · exact intOn hucs hts0 _ (hduc.pow 2) fun z hz => by simp [hz2 _ hz]
    · intro z _
      by_cases hz : z.1 ∈ tsupport u
      · have := hK0 z (hts0 hz)
        have h2 : 0 ≤ (u z.1) ^ 2 * (ρ z) ^ 2 := by positivity
        nlinarith
      · simp [hz1 _ hz]
  have hle2 : ∫ z in Cyl, M ^ 2 * (u z.1) ^ 2 ≤ normSq ρ u := by
    refine setIntegral_mono_on ?_ ?_ hmeas ?_
    · exact intOn hucs hts0 _ (continuousOn_const.mul (huc.pow 2)) fun z hz => by simp [hz1 _ hz]
    · exact intOn hucs hts0 _ ((huc.pow 2).mul (hρ.pow 2)) fun z hz => by simp [hz1 _ hz]
    · intro z _
      by_cases hz : z.1 ∈ tsupport u
      · have h1 : M ≤ ρ z := hT z (hbT.trans (hts hz))
        have h2 : M ^ 2 ≤ (ρ z) ^ 2 := by gcongr
        nlinarith [sq_nonneg (u z.1)]
      · simp [hz1 _ hz]
  rw [int_cyl (fun t => (deriv u t) ^ 2), hI2] at hle1
  rw [int_cyl (fun t => M ^ 2 * (u t) ^ 2), integral_const_mul, hI1] at hle2
  have hpi := Real.pi_pos
  calc jacobiForm ρ K u ≤ (∑ i, (c i) ^ 2) * B * (2 * Real.pi) := hle1
    _ < (∑ i, (c i) ^ 2) * (lam * M ^ 2 * A) * (2 * Real.pi) := by gcongr
    _ = lam * (M ^ 2 * ((∑ i, (c i) ^ 2) * A) * (2 * Real.pi)) := by ring
    _ ≤ lam * normSq ρ u := by gcongr

end P238383

open P238383 in
theorem OMA.solution : type_of% @OMA.S_mo_238383_c2.main := by
  refine ⟨general, fun lam hlam n => general _ _ ?_ ?_ ?_ ?_ lam hlam n⟩
  · exact (Real.continuous_cosh.comp continuous_fst).continuousOn
  · refine ContinuousOn.div continuousOn_const ((Real.continuous_cosh.comp continuous_fst).pow 4).continuousOn fun z _ => ?_
    have := Real.cosh_pos z.1; positivity
  · intro z _
    have := Real.cosh_pos z.1
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
  · intro C
    refine ⟨max C 0, fun z hz => ?_⟩
    have h0 : 0 ≤ z.1 := (le_max_right _ _).trans hz
    have h1 : z.1 ≤ Real.sinh z.1 := Real.self_le_sinh_iff.2 h0
    have h2 := Real.sinh_lt_cosh z.1
    linarith [(le_max_left C 0).trans hz]
