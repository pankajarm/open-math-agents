import OMAStatements.S_mo_269855_c2
import Mathlib

open scoped ContDiff

namespace VdPPf
open OMA.S_mo_269855_c2 MeasureTheory Set Filter Topology

lemma DX_eq (U : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : DX U p = fderiv ℝ U p (X p) := by
  have : X p = (X p).1 • ((1 : ℝ), (0 : ℝ)) + (X p).2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [DX]; nth_rewrite 3 [this]; rw [map_add, map_smul, map_smul]; rfl

lemma X_cont : Continuous X := by unfold X; fun_prop

variable {γ : ℝ → ℝ × ℝ} {T : ℝ}

lemma orbit_cont (h : IsClosedOrbit γ T) : Continuous γ :=
  continuous_iff_continuousAt.mpr fun t => (h.2.1 t).continuousAt

/-- `D_X U` has integral zero over a closed orbit. -/
lemma avg (h : IsClosedOrbit γ T) {U : ℝ × ℝ → ℝ} (hU : ContDiff ℝ 1 U) :
    ∫ t in (0 : ℝ)..T, DX U (γ t) = 0 := by
  have hd : ∀ t, HasDerivAt (fun t => U (γ t)) (DX U (γ t)) t := by
    intro t
    rw [DX_eq]
    exact ((hU.differentiable (by norm_num) (γ t)).hasFDerivAt).comp_hasDerivAt t (h.2.1 t)
  have hc : Continuous fun t => DX U (γ t) := by
    simp only [DX_eq]
    exact ((hU.continuous_fderiv (by norm_num)).comp (orbit_cont h)).clm_apply
      (X_cont.comp (orbit_cont h))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable _ _),
    h.2.2.1, sub_self]

/-- Integration over the orbit as a linear functional. -/
noncomputable def I (h : IsClosedOrbit γ T) (V : Submodule ℝ (ℝ × ℝ → ℝ)) (hV : ∀ f ∈ V, Continuous f) :
    V →ₗ[ℝ] ℝ where
  toFun f := ∫ t in (0 : ℝ)..T, f.1 (γ t)
  map_add' f g := intervalIntegral.integral_add
    (((hV f.1 f.2).comp (orbit_cont h)).intervalIntegrable _ _)
    (((hV g.1 g.2).comp (orbit_cont h)).intervalIntegrable _ _)
  map_smul' c f := by simp

lemma Cω_contDiff {f : ℝ × ℝ → ℝ} (hf : f ∈ Cω) : ContDiff ℝ 1 f :=
  contDiff_iff_contDiffAt.mpr fun p => (hf p).contDiffAt

lemma A_contDiff {f : ℝ × ℝ → ℝ} (hf : f ∈ A) : ContDiff ℝ 1 f := hf.1.of_le (mod_cast le_top)

lemma glue_flat (n : ℕ) : iteratedFDeriv ℝ n expNegInvGlue 0 = 0 := by
  have hc : Continuous (iteratedFDeriv ℝ n expNegInvGlue) :=
    (expNegInvGlue.contDiff (n := ⊤)).continuous_iteratedFDeriv (mod_cast le_top)
  have hs : ∀ x ∈ Iio (0 : ℝ), iteratedFDeriv ℝ n expNegInvGlue x = 0 := by
    intro x hx
    have h1 : expNegInvGlue =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hx] with y hy using expNegInvGlue.zero_of_nonpos (le_of_lt hy)
    rw [(h1.iteratedFDeriv ℝ n).eq_of_nhds]
    rw [iteratedFDeriv_zero_fun]; rfl
  have h2 : closure (Iio (0 : ℝ)) ⊆ {x | iteratedFDeriv ℝ n expNegInvGlue x = 0} :=
    closure_minimal hs (isClosed_eq hc continuous_const)
  exact h2 (by rw [closure_Iio]; exact self_mem_Iic)

/-- The squared distance to the origin. -/
def q (p : ℝ × ℝ) : ℝ := p.1 ^ 2 + p.2 ^ 2

lemma q_pos {p : ℝ × ℝ} (hp : p ≠ 0) : 0 < q p := by
  have : ¬ (p.1 = 0 ∧ p.2 = 0) := fun h => hp (Prod.ext h.1 h.2)
  rcases not_and_or.mp this with h | h
  · have := sq_nonneg p.2; have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; unfold q; linarith
  · have := sq_nonneg p.1; have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; unfold q; linarith

lemma q_analytic (p : ℝ × ℝ) : AnalyticAt ℝ q p :=
  (analyticAt_fst.pow 2).add (analyticAt_snd.pow 2)

lemma q_contDiff {n : WithTop ℕ∞} : ContDiff ℝ n q := by unfold q; fun_prop

lemma glue_mem : (fun p => expNegInvGlue (q p)) ∈ A := by
  refine ⟨(expNegInvGlue.contDiff (n := ⊤)).comp q_contDiff, fun n => ?_, fun p hp => ?_⟩
  · have hg : ContDiffAt ℝ n expNegInvGlue (q 0) := (expNegInvGlue.contDiff (n := n)).contDiffAt
    have h := iteratedFDeriv_comp hg (q_contDiff (n := n)).contDiffAt le_rfl
    change iteratedFDeriv ℝ n (expNegInvGlue ∘ q) 0 = 0
    rw [h]
    have h0 : q 0 = 0 := by simp [q]
    have h1 : ftaylorSeries ℝ expNegInvGlue (q 0) = 0 := by
      funext k; rw [h0]; exact glue_flat k
    rw [h1]
    simp only [FormalMultilinearSeries.taylorComp]
    refine Finset.sum_eq_zero fun c _ => ?_
    ext v
    simp [FormalMultilinearSeries.compAlongOrderedFinpartition]
  · have h1 : AnalyticAt ℝ (fun p => Real.exp (-(q p)⁻¹)) p :=
      ((q_analytic p).inv (q_pos hp).ne').neg.rexp
    refine h1.congr ?_
    filter_upwards [(q_analytic p).continuousAt.eventually (lt_mem_nhds (q_pos hp))] with z hz
    rw [expNegInvGlue, if_neg (not_le.mpr hz)]

/-- A nonnegative function, positive off the origin, has positive integral over the orbit. -/
lemma int_pos (h : IsClosedOrbit γ T) {f : ℝ × ℝ → ℝ} (hf : Continuous f) (h0 : ∀ p, 0 ≤ f p)
    (h1 : 0 < f (γ 0)) : 0 < ∫ t in (0 : ℝ)..T, f (γ t) :=
  intervalIntegral.integral_pos h.1 (hf.comp (orbit_cont h)).continuousOn (fun _ _ => h0 _)
    ⟨0, ⟨le_rfl, h.1.le⟩, h1⟩

end VdPPf

open OMA.S_mo_269855_c2 VdPPf in
theorem OMA.solution : type_of% @OMA.S_mo_269855_c2.main := by
  intro γ T h
  constructor
  · let J := I h Cω fun f hf => (Cω_contDiff hf).continuous
    let Φ : Cω →ₗ[ℝ] ℝ × ℝ := ((LinearMap.proj (0 : ℝ × ℝ)).comp Cω.subtype).prod J
    have hΦ : ∀ f : Cω, Φ f = (f.1 0, ∫ t in (0 : ℝ)..T, f.1 (γ t)) := fun f => rfl
    have hk : range Cω ≤ LinearMap.ker Φ := by
      refine Submodule.span_le.mpr ?_
      rintro f ⟨U, hU, hf⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, hΦ, hf, avg h (Cω_contDiff hU)]
      simp [DX, X]
    have hs : Function.Surjective ((range Cω).liftQ Φ hk) := by
      let q' : Cω := ⟨q, q_analytic⟩
      let o : Cω := ⟨fun _ => 1, fun _ => analyticAt_const⟩
      have hp : 0 < ∫ t in (0 : ℝ)..T, q (γ t) :=
        int_pos h (q_contDiff (n := 0)).continuous (fun p => by unfold q; positivity) (q_pos h.2.2.2)
      rintro ⟨a, b⟩
      refine ⟨(range Cω).mkQ (a • o + ((b - a * T) / ∫ t in (0 : ℝ)..T, q (γ t)) • q'), ?_⟩
      rw [Submodule.mkQ_apply, Submodule.liftQ_apply, map_add, map_smul, map_smul, hΦ, hΦ]
      have hq0 : q 0 = 0 := by simp [q]
      ext
      · simp [o, q', hq0]
      · simp [o, q']
        field_simp
        ring
    have := LinearMap.rank_le_of_surjective _ hs
    refine le_trans (le_of_eq ?_) this
    simp [rank_prod', Cardinal.mk_fintype]
    try norm_num
  · let J := I h A fun f hf => (A_contDiff hf).continuous
    have hJ : ∀ f : A, J f = ∫ t in (0 : ℝ)..T, f.1 (γ t) := fun f => rfl
    have hk : range A ≤ LinearMap.ker J := by
      refine Submodule.span_le.mpr ?_
      rintro f ⟨U, hU, hf⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, hJ, hf, avg h (A_contDiff hU)]
    have hs : Function.Surjective ((range A).liftQ J hk) := by
      let g : A := ⟨_, glue_mem⟩
      have hp : 0 < ∫ t in (0 : ℝ)..T, expNegInvGlue (q (γ t)) :=
        int_pos h (A_contDiff glue_mem).continuous (fun p => expNegInvGlue.nonneg _)
          (expNegInvGlue.pos_of_pos (q_pos h.2.2.2))
      intro b
      refine ⟨(range A).mkQ ((b / ∫ t in (0 : ℝ)..T, expNegInvGlue (q (γ t))) • g), ?_⟩
      rw [Submodule.mkQ_apply, Submodule.liftQ_apply, map_smul, hJ]
      exact div_mul_cancel₀ _ hp.ne'
    have := LinearMap.rank_le_of_surjective _ hs
    rwa [Module.rank_self] at this
