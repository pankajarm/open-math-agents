import OMAStatements.S_mo_286576_c2
import Mathlib

namespace P286576
open OMA.S_mo_286576_c2 Filter Topology
open scoped ENNReal

lemma two_pos' : 0 < (2 : ℝ≥0∞).toReal := by norm_num

/-- The diagonal operator with bounded entries `d`. -/
noncomputable def diag (d : ℤ × ℤ → ℂ) (C : ℝ) (hC : 0 ≤ C) (hd : ∀ k, ‖d k‖ ≤ C) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨fun k => d k * u k, by
        have h := ((memℓp_gen_iff two_pos').1 u.2).mul_left (C ^ (2 : ℝ≥0∞).toReal)
        refine memℓp_gen (Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) h)
        rw [norm_mul, ← Real.mul_rpow hC (norm_nonneg _)]
        exact Real.rpow_le_rpow (by positivity) (by gcongr; exact hd k) two_pos'.le⟩
      map_add' := fun u v => lp.ext (funext fun k => mul_add _ _ _)
      map_smul' := fun c u => lp.ext (funext fun k => mul_left_comm _ _ _) } C (fun u => by
    refine lp.norm_le_of_tsum_le two_pos' (by positivity) ?_
    rw [Real.mul_rpow hC (norm_nonneg _), lp.norm_rpow_eq_tsum two_pos', ← tsum_mul_left]
    have h := ((memℓp_gen_iff two_pos').1 u.2).mul_left (C ^ (2 : ℝ≥0∞).toReal)
    have hle : ∀ k, ‖d k * u k‖ ^ (2 : ℝ≥0∞).toReal ≤ C ^ (2 : ℝ≥0∞).toReal * ‖u k‖ ^ (2 : ℝ≥0∞).toReal := fun k => by
      rw [norm_mul, ← Real.mul_rpow hC (norm_nonneg _)]
      exact Real.rpow_le_rpow (by positivity) (by gcongr; exact hd k) two_pos'.le
    exact Summable.tsum_le_tsum hle (Summable.of_nonneg_of_le (fun _ => by positivity) hle h) h)

lemma diag_apply (d C hC hd) (u : H) (k : ℤ × ℤ) : diag d C hC hd u k = d k * u k := rfl

lemma diag_norm (d C hC hd) : ‖diag d C hC hd‖ ≤ C := LinearMap.mkContinuous_norm_le _ hC _

/-- Evaluation at `k`. -/
noncomputable def ev (k : ℤ × ℤ) : H →L[ℂ] ℂ :=
  LinearMap.mkContinuous { toFun := fun u => u k, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } 1
    (fun u => by rw [one_mul]; exact lp.norm_apply_le_norm (by norm_num) u k)

lemma finite_compact (d : ℤ × ℤ → ℂ) (s : Finset (ℤ × ℤ)) (T : H →L[ℂ] H)
    (hT : ∀ u k, T u k = if k ∈ s then d k * u k else 0) : IsCompactOperator T := by
  classical
  have h1 : ∀ k : ℤ × ℤ, IsCompactOperator
      ((ContinuousLinearMap.toSpanSingleton ℂ (lp.single 2 k (d k) : H)).comp (ev k)) := fun k =>
    ((isCompactOperator_id (E := ℂ)).comp_clm (ev k)).clm_comp (ContinuousLinearMap.toSpanSingleton ℂ _)
  have h2 : T = ∑ k ∈ s, (ContinuousLinearMap.toSpanSingleton ℂ (lp.single 2 k (d k) : H)).comp (ev k) := by
    refine ContinuousLinearMap.ext fun u => lp.ext (funext fun j => ?_)
    rw [hT, ContinuousLinearMap.sum_apply, lp.coeFn_sum, Finset.sum_apply]
    have : ∀ k, (((ContinuousLinearMap.toSpanSingleton ℂ (lp.single 2 k (d k) : H)).comp (ev k)) u : ℤ × ℤ → ℂ) j =
        if j = k then d j * u j else 0 := fun k => by
      change u k * (lp.single 2 k (d k) : H) j = _
      rw [lp.single_apply, Pi.single_apply]
      split_ifs with h
      · rw [h, mul_comm]
      · rw [mul_zero]
    simp only [this, Finset.sum_ite_eq]
  rw [h2]
  have h3 : ∀ t : Finset (ℤ × ℤ), IsCompactOperator
      (∑ k ∈ t, (ContinuousLinearMap.toSpanSingleton ℂ (lp.single 2 k (d k) : H)).comp (ev k) : H →L[ℂ] H) := fun t => by
    induction t using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact isCompactOperator_zero
    | insert k t hk ih => rw [Finset.sum_insert hk]; exact (h1 k).add ih
  exact h3 s

/-- A diagonal operator with entries tending to zero is compact. -/
lemma diag_compact (d C hC hd) (h0 : Tendsto d cofinite (𝓝 0)) : IsCompactOperator (diag d C hC hd) := by
  classical
  have key : ∀ ε : ℝ, 0 < ε → ∃ T : H →L[ℂ] H, IsCompactOperator T ∧ ‖diag d C hC hd - T‖ ≤ ε := by
    intro ε hε
    have hev : ∀ᶠ k in cofinite, ‖d k‖ < ε := by
      have := h0.norm; rw [norm_zero] at this
      exact this.eventually (gt_mem_nhds hε)
    set s := (eventually_cofinite.1 hev).toFinset with hs
    have hmem (k) : k ∈ s ↔ ¬ ‖d k‖ < ε := by simp [hs]
    let T := diag (fun k => if k ∈ s then d k else 0) C hC (fun k => by split_ifs; exacts [hd k, by simpa using hC])
    refine ⟨T, finite_compact d s T (fun u k => ?_), ?_⟩
    · change (if k ∈ s then d k else 0) * u k = _
      split_ifs <;> simp
    · have : diag d C hC hd - T = diag (fun k => if k ∈ s then 0 else d k) ε hε.le (fun k => by
          split_ifs with h
          · simpa using hε.le
          · rw [hmem, not_not] at h; exact h.le) := by
        refine ContinuousLinearMap.ext fun u => lp.ext (funext fun k => ?_)
        change d k * u k - (if k ∈ s then d k else 0) * u k = (if k ∈ s then 0 else d k) * u k
        split_ifs <;> ring
      rw [this]; exact diag_norm _ _ _ _
  choose T hT1 hT2 using fun n : ℕ => key (1 / ((n : ℝ) + 1)) (by positivity)
  refine isCompactOperator_of_tendsto (F := T) (l := atTop) ?_ (Eventually.of_forall hT1)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
  rw [norm_sub_rev]; exact hT2 n

lemma m_sub (a b : ℂ) (k μ : ℤ × ℤ) : m a b k - m a b (k - μ) = m a b μ := by
  simp only [m, Prod.fst_sub, Prod.snd_sub, Int.cast_sub]; ring

lemma m_inj (a b : ℂ) (h : LinearIndependent ℝ ![a, b]) (x y : ℝ) (hxy : a * x + b * y = 0) : x = 0 ∧ y = 0 := by
  rw [LinearIndependent.pair_iff] at h
  exact h x y (by rw [← hxy]; simp [mul_comm])

lemma m_tendsto (a b : ℂ) (h : LinearIndependent ℝ ![a, b]) : Tendsto (fun k => ‖m a b k‖) cofinite atTop := by
  let L : ℝ × ℝ →ₗ[ℝ] ℂ :=
    { toFun := fun p => a * p.1 + b * p.2
      map_add' := fun p q => by simp; ring
      map_smul' := fun c p => by simp; ring }
  have hL : Topology.IsClosedEmbedding L := LinearMap.isClosedEmbedding_of_injective (by
    refine LinearMap.ker_eq_bot'.2 fun p hp => ?_
    obtain ⟨h1, h2⟩ := m_inj a b h p.1 p.2 hp
    exact Prod.ext h1 h2)
  have h1 : Tendsto (fun k : ℤ × ℤ => ((k.1 : ℝ), (k.2 : ℝ))) cofinite (cocompact (ℝ × ℝ)) := by
    rw [← coprod_cofinite, ← coprod_cocompact]
    exact Int.tendsto_coe_cofinite.prodMap_coprod Int.tendsto_coe_cofinite
  have h2 := (tendsto_norm_cocompact_atTop (E := ℂ)).comp (hL.tendsto_cocompact.comp h1)
  refine h2.congr fun k => ?_
  simp [L, m]

/-- The bounded transform on scalars. -/
noncomputable def ψ (z : ℂ) : ℂ := z / (√(1 + ‖z‖ ^ 2) : ℝ)

lemma rt_pos (z : ℂ) : 0 < √(1 + ‖z‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
lemma rt_sq (z : ℂ) : √(1 + ‖z‖ ^ 2) ^ 2 = 1 + ‖z‖ ^ 2 := Real.sq_sqrt (by positivity)
lemma rt_ge (z : ℂ) : ‖z‖ ≤ √(1 + ‖z‖ ^ 2) := Real.le_sqrt_of_sq_le (by linarith)

lemma ψ_norm (z : ℂ) : ‖ψ z‖ ≤ 1 := by
  rw [ψ, norm_div, Complex.norm_real, Real.norm_of_nonneg (rt_pos z).le, div_le_one (rt_pos z)]
  exact rt_ge z

lemma ψ_diff (z w : ℂ) : ‖ψ z - ψ w‖ ≤ 2 * ‖z - w‖ / √(1 + ‖z‖ ^ 2) := by
  have hz := rt_pos z; have hw := rt_pos w
  set r := √(1 + ‖z‖ ^ 2) with hr
  set s := √(1 + ‖w‖ ^ 2) with hs
  have hr2 : r ^ 2 = 1 + ‖z‖ ^ 2 := rt_sq z
  have hs2 : s ^ 2 = 1 + ‖w‖ ^ 2 := rt_sq w
  have hzr : ‖z‖ ≤ r := rt_ge z
  have hws : ‖w‖ ≤ s := rt_ge w
  have hrs : |s - r| ≤ ‖z - w‖ := by
    have h1 : |‖w‖ - ‖z‖| ≤ ‖z - w‖ := by rw [abs_sub_comm]; exact abs_norm_sub_norm_le z w
    have h2 : (s - r) * (s + r) = (‖w‖ - ‖z‖) * (‖w‖ + ‖z‖) := by linear_combination hs2 - hr2
    have h3 : |s - r| * (s + r) = |‖w‖ - ‖z‖| * (‖w‖ + ‖z‖) := by
      have := congrArg abs h2
      rwa [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < s + r),
        abs_of_nonneg (by positivity : 0 ≤ ‖w‖ + ‖z‖)] at this
    have h4 : |s - r| * (s + r) ≤ ‖z - w‖ * (s + r) := by
      rw [h3]; gcongr
    exact le_of_mul_le_mul_right h4 (by positivity)
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hz.ne'
  have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  have e : ψ z - ψ w = ((z - w) + w / s * ((s - r : ℝ) : ℂ)) / r := by
    change z / (r : ℂ) - w / (s : ℂ) = _
    push_cast; field_simp; ring
  rw [e, norm_div, Complex.norm_real, Real.norm_of_nonneg hz.le]
  gcongr
  refine (norm_add_le _ _).trans ?_
  have h5 : ‖w / (s : ℂ) * ((s - r : ℝ) : ℂ)‖ ≤ ‖z - w‖ := by
    rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hw.le, Real.norm_eq_abs]
    calc ‖w‖ / s * |s - r| ≤ 1 * |s - r| := by gcongr; exact (div_le_one hw).2 hws
      _ ≤ _ := by rw [one_mul]; exact hrs
  linarith

lemma ψ_shift (a b : ℂ) (h : LinearIndependent ℝ ![a, b]) (μ : ℤ × ℤ) :
    Tendsto (fun k => ψ (m a b k) - ψ (m a b (k - μ))) cofinite (𝓝 0) := by
  refine squeeze_zero_norm (fun k => ψ_diff _ _) ?_
  simp only [m_sub]
  refine Tendsto.div_atTop tendsto_const_nhds ?_
  exact tendsto_atTop_mono (fun k => rt_ge _) (m_tendsto a b h)

/-- The bounded transform of the symbol. -/
noncomputable def FF (a b : ℂ) : H →L[ℂ] H := diag (fun k => ψ (m a b k)) 1 zero_le_one (fun _ => ψ_norm _)

lemma comm_shift (a b : ℂ) (h : LinearIndependent ℝ ![a, b]) (S : H →L[ℂ] H) (hS : S ∈ shifts) :
    IsCompactOperator (FF a b ∘L S - S ∘L FF a b : H →L[ℂ] H) := by
  obtain ⟨μ, hμ⟩ := hS
  have hb : ∀ k, ‖ψ (m a b k) - ψ (m a b (k - μ))‖ ≤ 2 := fun k =>
    (norm_sub_le _ _).trans (by linarith [ψ_norm (m a b k), ψ_norm (m a b (k - μ))])
  have e : FF a b ∘L S - S ∘L FF a b = (diag _ 2 zero_le_two hb) ∘L S := by
    refine ContinuousLinearMap.ext fun u => lp.ext (funext fun k => ?_)
    change ψ (m a b k) * S u k - S (FF a b u) k = (ψ (m a b k) - ψ (m a b (k - μ))) * S u k
    rw [hμ, hμ, FF, diag_apply]; ring
  rw [e]
  exact (diag_compact _ 2 zero_le_two hb (ψ_shift a b h μ)).comp_clm S

lemma comm_all (a b : ℂ) (h : LinearIndependent ℝ ![a, b]) (T : H →L[ℂ] H)
    (hT : T ∈ (Submodule.span ℂ shifts).topologicalClosure) : IsCompactOperator (FF a b ∘L T - T ∘L FF a b : H →L[ℂ] H) := by
  let N : Submodule ℂ (H →L[ℂ] H) :=
    { carrier := {T | IsCompactOperator (FF a b ∘L T - T ∘L FF a b : H →L[ℂ] H)}
      zero_mem' := by
        have : FF a b ∘L (0 : H →L[ℂ] H) - 0 ∘L FF a b = 0 := by simp
        change IsCompactOperator (FF a b ∘L (0 : H →L[ℂ] H) - 0 ∘L FF a b : H →L[ℂ] H)
        rw [this]; exact isCompactOperator_zero
      add_mem' := fun {S T} hS hT => by
        have : FF a b ∘L (S + T) - (S + T) ∘L FF a b =
            (FF a b ∘L S - S ∘L FF a b) + (FF a b ∘L T - T ∘L FF a b) := by
          rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp]; abel
        change IsCompactOperator (FF a b ∘L (S + T) - (S + T) ∘L FF a b : H →L[ℂ] H)
        rw [this]; exact IsCompactOperator.add hS hT
      smul_mem' := fun c T hT => by
        have : FF a b ∘L (c • T) - (c • T) ∘L FF a b = c • (FF a b ∘L T - T ∘L FF a b) := by
          rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, smul_sub]
        change IsCompactOperator (FF a b ∘L (c • T) - (c • T) ∘L FF a b : H →L[ℂ] H)
        rw [this]; exact IsCompactOperator.smul hT c }
  have hcl : IsClosed (N : Set (H →L[ℂ] H)) := by
    have hc : Continuous (fun T : H →L[ℂ] H => FF a b ∘L T - T ∘L FF a b) :=
      (continuous_const.clm_comp continuous_id).sub (continuous_id.clm_comp continuous_const)
    exact isClosed_setOfPred_isCompactOperator.preimage hc
  exact Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 fun S hS => comm_shift a b h S hS) hcl hT

lemma fred (a b : ℂ) (h : LinearIndependent ℝ ![a, b]) :
    IsCompactOperator (ContinuousLinearMap.adjoint (FF a b) ∘L FF a b - 1 : H →L[ℂ] H) := by
  have hc : ∀ k, ‖(starRingEnd ℂ) (ψ (m a b k))‖ ≤ 1 := fun k => by rw [RCLike.norm_conj]; exact ψ_norm _
  have hadj : diag _ 1 zero_le_one hc = ContinuousLinearMap.adjoint (FF a b) := by
    rw [ContinuousLinearMap.eq_adjoint_iff]
    intro u v
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine tsum_congr fun k => ?_
    rw [FF, diag_apply, diag_apply]
    simp only [RCLike.inner_apply, map_mul, RCLike.conj_conj]; ring
  have hval (z : ℂ) : (starRingEnd ℂ) (ψ z) * ψ z - 1 = ((-(1 / (1 + ‖z‖ ^ 2)) : ℝ) : ℂ) := by
    have h1 : (starRingEnd ℂ) (ψ z) * ψ z = ((‖ψ z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul']; push_cast; rfl
    have h2 : ‖ψ z‖ ^ 2 = ‖z‖ ^ 2 / (1 + ‖z‖ ^ 2) := by
      rw [ψ, norm_div, Complex.norm_real, Real.norm_of_nonneg (rt_pos z).le, div_pow, rt_sq]
    rw [h1, h2, ← Complex.ofReal_one, ← Complex.ofReal_sub]
    congr 1
    have : (1 + ‖z‖ ^ 2) ≠ 0 := by positivity
    field_simp; ring
  have hb : ∀ k, ‖(starRingEnd ℂ) (ψ (m a b k)) * ψ (m a b k) - 1‖ ≤ 2 := fun k => by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, RCLike.norm_conj, norm_one]
    nlinarith [ψ_norm (m a b k), norm_nonneg (ψ (m a b k))]
  have e : ContinuousLinearMap.adjoint (FF a b) ∘L FF a b - 1 = diag _ 2 zero_le_two hb := by
    rw [← hadj]
    refine ContinuousLinearMap.ext fun u => lp.ext (funext fun k => ?_)
    change (starRingEnd ℂ) (ψ (m a b k)) * (ψ (m a b k) * u k) - u k = _ * u k
    ring
  rw [e]
  refine diag_compact _ 2 zero_le_two hb ?_
  simp only [hval]
  rw [← Complex.ofReal_zero]
  refine (Complex.continuous_ofReal.tendsto 0).comp ?_
  rw [← neg_zero]
  refine Tendsto.neg (Tendsto.div_atTop tendsto_const_nhds ?_)
  exact tendsto_atTop_add_const_left _ _ ((tendsto_pow_atTop two_ne_zero).comp (m_tendsto a b h))

end P286576

open P286576 OMA.S_mo_286576_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_286576_c2.main := by
  intro a b h
  refine ⟨fun μ u k => by rw [← sub_mul, m_sub], fun μ hμ h0 => hμ ?_, FF a b, fun _ _ => rfl, fred a b h,
    comm_all a b h⟩
  obtain ⟨h1, h2⟩ := m_inj a b h μ.1 μ.2 (by simpa [m] using h0)
  exact Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2)
