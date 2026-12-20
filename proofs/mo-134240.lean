import OMAStatements.S_mo_134240
import Mathlib

namespace OMA.W3044
open MeasureTheory Filter Topology OMA.S_mo_134240
open scoped ContDiff

theorem intOn_mul {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} {f g : X → ℝ} {s t : Set X}
    (hs : IsClosed s) (hf : LocallyIntegrableOn f s μ) (hg : Continuous g)
    (hgc : HasCompactSupport g) (ht : MeasurableSet t) (hts : t ⊆ s) :
    IntegrableOn (fun x => f x * g x) t μ := by
  have hK : IsCompact (tsupport g ∩ s) := hgc.isCompact.inter_right hs
  have h1 : IntegrableOn f (tsupport g ∩ s) μ :=
    hf.integrableOn_compact_subset Set.inter_subset_right hK
  have h2 : IntegrableOn (fun x => f x * g x) (tsupport g ∩ s) μ :=
    h1.mul_continuousOn hg.continuousOn hK
  refine h2.of_forall_sdiff_eq_zero ht ?_
  intro x hx
  have hxs : x ∈ s := hts hx.1
  have hxg : x ∉ tsupport g := fun h => hx.2 ⟨h, hxs⟩
  simp [image_eq_zero_of_notMem_tsupport hxg]

noncomputable def bet (e s : ℝ) : ℝ := s / (1 + e * s)

theorem bet_hasDerivAt (e s : ℝ) (h : 1 + e * s ≠ 0) :
    HasDerivAt (bet e) (1 / (1 + e * s) ^ 2) s := by
  have h1 : HasDerivAt (fun x : ℝ => 1 + e * x) e s := by
    simpa using ((hasDerivAt_id s).const_mul e).const_add 1
  have h2 := (hasDerivAt_id s).div h1 h
  have h3 : (1 * (1 + e * s) - id s * e) = 1 := by simp; ring
  rw [h3] at h2
  exact h2

theorem bet_deriv (e s : ℝ) (h : 1 + e * s ≠ 0) :
    deriv (bet e) s = 1 / (1 + e * s) ^ 2 := (bet_hasDerivAt e s h).deriv

theorem pos_of_nonneg {e s : ℝ} (he : 0 < e) (hs : 0 ≤ s) : 0 < 1 + e * s := by
  have : 0 ≤ e * s := mul_nonneg he.le hs
  linarith

theorem bet_isRen {e : ℝ} (he : 0 < e) (he1 : e ≤ 1) : IsRenormalizer (bet e) := by
  refine ⟨by simp [bet], ?_, ?_, ?_⟩
  · intro s hs
    exact (bet_hasDerivAt e s (pos_of_nonneg he hs).ne').differentiableAt
  · have hc : ContinuousOn (fun s : ℝ => 1 / (1 + e * s) ^ 2) (Set.Ici 0) := by
      refine ContinuousOn.div continuousOn_const (by fun_prop) ?_
      intro s hs
      exact pow_ne_zero _ (pos_of_nonneg he hs).ne'
    refine hc.congr ?_
    intro s hs
    exact bet_deriv e s (pos_of_nonneg he hs).ne'
  · refine ⟨1 / e, ?_⟩
    intro s hs
    have hD := pos_of_nonneg he hs
    rw [bet_deriv e s hD.ne', abs_of_pos (by positivity)]
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) he]
    have hes : 0 ≤ e * s := mul_nonneg he.le hs
    nlinarith [mul_nonneg hD.le hes]

theorem bet_nonneg {e s : ℝ} (he : 0 < e) (hs : 0 ≤ s) : 0 ≤ bet e s :=
  div_nonneg hs (pos_of_nonneg he hs).le

theorem bet_le {e s : ℝ} (he : 0 < e) (hs : 0 ≤ s) : bet e s ≤ s := by
  have hes : 0 ≤ e * s := mul_nonneg he.le hs
  exact div_le_self hs (by linarith)

theorem dbet_nonneg {e s : ℝ} (he : 0 < e) (hs : 0 ≤ s) : 0 ≤ deriv (bet e) s := by
  rw [bet_deriv e s (pos_of_nonneg he hs).ne']
  positivity

theorem dbet_le {e s : ℝ} (he : 0 < e) (hs : 0 ≤ s) : deriv (bet e) s ≤ 1 := by
  have hD := pos_of_nonneg he hs
  rw [bet_deriv e s hD.ne', div_le_one (by positivity)]
  have hes : 0 ≤ e * s := mul_nonneg he.le hs
  nlinarith

noncomputable def ee (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem ee_pos (n : ℕ) : 0 < ee n := by unfold ee; positivity

theorem ee_le (n : ℕ) : ee n ≤ 1 := by
  unfold ee
  rw [div_le_one (by positivity)]
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

theorem ee_tendsto : Tendsto ee atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem bet_tendsto (s : ℝ) : Tendsto (fun n => bet (ee n) s) atTop (𝓝 s) := by
  have h : Tendsto (fun n => s / (1 + ee n * s)) atTop (𝓝 (s / (1 + 0 * s))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.add (ee_tendsto.mul_const s)) (by simp)
  simpa [bet] using h

theorem dbet_tendsto {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun n => deriv (bet (ee n)) s) atTop (𝓝 1) := by
  have h : Tendsto (fun n => 1 / (1 + ee n * s) ^ 2) atTop (𝓝 (1 / (1 + 0 * s) ^ 2)) :=
    tendsto_const_nhds.div ((tendsto_const_nhds.add (ee_tendsto.mul_const s)).pow 2) (by simp)
  have h2 : (fun n => deriv (bet (ee n)) s) = fun n => 1 / (1 + ee n * s) ^ 2 := by
    funext n
    exact bet_deriv _ _ (pos_of_nonneg (ee_pos n) hs).ne'
  rw [h2]
  simpa using h

theorem bet_measurable (e : ℝ) : Measurable (bet e) := by
  unfold bet
  fun_prop

theorem aux : type_of% @OMA.S_mo_134240.main := by
  intro N B f f₀ hB hfm hf0 hf₀m hf₀0 hfl hf₀l _ hgl hll hren ψ hψ
  have hSm : MeasurableSet (Set.Ioi (0:ℝ) ×ˢ (Set.univ : Set (Vec N × Vec N))) :=
    measurableSet_Ioi.prod MeasurableSet.univ
  have hSsub : Set.Ioi (0:ℝ) ×ˢ (Set.univ : Set (Vec N × Vec N)) ⊆
      Set.Ici (0:ℝ) ×ˢ Set.univ :=
    Set.prod_mono Set.Ioi_subset_Ici_self le_rfl
  have hCl : IsClosed (Set.Ici (0:ℝ) ×ˢ (Set.univ : Set (Vec N × Vec N))) :=
    isClosed_Ici.prod isClosed_univ
  have hψc : Continuous ψ := hψ.1.continuous
  have hT : Continuous (transport ψ) := by
    unfold transport
    exact (hψ.1.continuous_fderiv (by simp)).clm_apply (by fun_prop)
  have hTc : HasCompactSupport (transport ψ) := by
    refine hψ.2.mono' ?_
    intro z hz
    apply support_fderiv_subset (𝕜 := ℝ)
    intro h0
    apply hz
    simp [transport, h0]
  -- integrability of the pieces
  have i1 : IntegrableOn (fun z => f z * transport ψ z) (Set.Ioi (0:ℝ) ×ˢ Set.univ) :=
    intOn_mul hCl hfl hT hTc hSm hSsub
  have i2 : IntegrableOn (fun z => gain B f z * ψ z) (Set.Ioi (0:ℝ) ×ˢ Set.univ) :=
    intOn_mul hCl hgl hψc hψ.2 hSm hSsub
  have i3 : IntegrableOn (fun z => loss B f z * ψ z) (Set.Ioi (0:ℝ) ×ˢ Set.univ) :=
    intOn_mul hCl hll hψc hψ.2 hSm hSsub
  have hψ0c : Continuous (fun y : Vec N × Vec N => ψ (0, y)) := hψc.comp (by fun_prop)
  have hψ0s : HasCompactSupport (fun y : Vec N × Vec N => ψ (0, y)) := by
    refine HasCompactSupport.intro (K := Prod.snd '' tsupport ψ)
      (hψ.2.isCompact.image continuous_snd) ?_
    intro y hy
    exact image_eq_zero_of_notMem_tsupport (fun h => hy ⟨(0, y), h, rfl⟩)
  have i4 : Integrable (fun y => f₀ y * ψ (0, y)) := by
    have := intOn_mul isClosed_univ (locallyIntegrableOn_univ.mpr hf₀l) hψ0c hψ0s
      MeasurableSet.univ subset_rfl
    exact integrableOn_univ.mp this
  -- measurability
  have mg : AEStronglyMeasurable (gain B f)
      (volume.restrict (Set.Ioi (0:ℝ) ×ˢ Set.univ)) :=
    hgl.aestronglyMeasurable.mono_set hSsub
  have ml : AEStronglyMeasurable (loss B f)
      (volume.restrict (Set.Ioi (0:ℝ) ×ˢ Set.univ)) :=
    hll.aestronglyMeasurable.mono_set hSsub
  have mQ : AEStronglyMeasurable (Q B f)
      (volume.restrict (Set.Ioi (0:ℝ) ×ˢ Set.univ)) := mg.sub ml
  -- first limit
  have hA : Tendsto (fun n : ℕ => ∫ z in Set.Ioi (0:ℝ) ×ˢ Set.univ,
      bet (ee n) (f z) * transport ψ z + deriv (bet (ee n)) (f z) * Q B f z * ψ z)
      atTop (𝓝 (∫ z in Set.Ioi (0:ℝ) ×ˢ Set.univ, f z * transport ψ z + Q B f z * ψ z)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun z => ‖f z * transport ψ z‖ + ‖gain B f z * ψ z‖ + ‖loss B f z * ψ z‖)
      ?_ ?_ ?_ ?_
    · intro n
      have m1 : AEStronglyMeasurable (fun z => bet (ee n) (f z))
          (volume.restrict (Set.Ioi (0:ℝ) ×ˢ Set.univ)) :=
        ((bet_measurable _).comp hfm).aestronglyMeasurable
      have m2 : AEStronglyMeasurable (fun z => deriv (bet (ee n)) (f z))
          (volume.restrict (Set.Ioi (0:ℝ) ×ˢ Set.univ)) :=
        ((measurable_deriv _).comp hfm).aestronglyMeasurable
      exact (m1.mul hT.aestronglyMeasurable).add ((m2.mul mQ).mul hψc.aestronglyMeasurable)
    · exact (i1.norm.add i2.norm).add i3.norm
    · intro n
      refine Eventually.of_forall (fun z => ?_)
      have hb0 := bet_nonneg (ee_pos n) (hf0 z)
      have hb1 := bet_le (ee_pos n) (hf0 z)
      have hd0 := dbet_nonneg (ee_pos n) (hf0 z)
      have hd1 := dbet_le (ee_pos n) (hf0 z)
      have hQ : ‖Q B f z‖ ≤ ‖gain B f z‖ + ‖loss B f z‖ := norm_sub_le _ _
      calc ‖bet (ee n) (f z) * transport ψ z + deriv (bet (ee n)) (f z) * Q B f z * ψ z‖
          ≤ ‖bet (ee n) (f z) * transport ψ z‖ + ‖deriv (bet (ee n)) (f z) * Q B f z * ψ z‖ :=
            norm_add_le _ _
        _ = bet (ee n) (f z) * ‖transport ψ z‖
              + deriv (bet (ee n)) (f z) * ‖Q B f z‖ * ‖ψ z‖ := by
            rw [norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg hb0, Real.norm_of_nonneg hd0]
        _ ≤ f z * ‖transport ψ z‖ + 1 * (‖gain B f z‖ + ‖loss B f z‖) * ‖ψ z‖ := by
            gcongr
        _ = ‖f z * transport ψ z‖ + ‖gain B f z * ψ z‖ + ‖loss B f z * ψ z‖ := by
            rw [norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg (hf0 z)]
            ring
    · refine Eventually.of_forall (fun z => ?_)
      have h1 := bet_tendsto (f z)
      have h2 := dbet_tendsto (hf0 z)
      have h3 := (h1.mul_const (transport ψ z)).add ((h2.mul_const (Q B f z)).mul_const (ψ z))
      simpa using h3
  -- second limit
  have hI : Tendsto (fun n : ℕ => ∫ y, bet (ee n) (f₀ y) * ψ (0, y)) atTop
      (𝓝 (∫ y, f₀ y * ψ (0, y))) := by
    refine tendsto_integral_of_dominated_convergence (fun y => ‖f₀ y * ψ (0, y)‖)
      ?_ i4.norm ?_ ?_
    · intro n
      exact (((bet_measurable _).comp hf₀m).aestronglyMeasurable).mul
        hψ0c.aestronglyMeasurable
    · intro n
      refine Eventually.of_forall (fun y => ?_)
      have hb0 := bet_nonneg (ee_pos n) (hf₀0 y)
      have hb1 := bet_le (ee_pos n) (hf₀0 y)
      rw [norm_mul, norm_mul, Real.norm_of_nonneg hb0, Real.norm_of_nonneg (hf₀0 y)]
      gcongr
    · refine Eventually.of_forall (fun y => ?_)
      exact (bet_tendsto (f₀ y)).mul_const _
  have hsum := hA.add hI
  have h0 : (fun n : ℕ => (∫ z in Set.Ioi (0:ℝ) ×ˢ Set.univ,
      bet (ee n) (f z) * transport ψ z + deriv (bet (ee n)) (f z) * Q B f z * ψ z)
      + ∫ y, bet (ee n) (f₀ y) * ψ (0, y)) = fun _ => 0 := by
    funext n
    exact hren (bet (ee n)) (bet_isRen (ee_pos n) (ee_le n)) ψ hψ
  rw [h0] at hsum
  exact tendsto_nhds_unique hsum tendsto_const_nhds

end OMA.W3044

theorem OMA.solution : type_of% @OMA.S_mo_134240.main := OMA.W3044.aux
