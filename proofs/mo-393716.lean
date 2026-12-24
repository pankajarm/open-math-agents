import OMAStatements.S_mo_393716
import Mathlib

open Set MeasureTheory Filter
open scoped ContDiff FourierTransform
noncomputable section
namespace OMA_H_S
open OMA.S_mo_393716

variable {G X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [OpensMeasurableSpace G] [MeasurableSpace X] (D : Slice G X)

def sub (y : ℝ) : Submodule ℂ (Lp ℂ 2 D.μ) where
  carrier := {v | Represents D y v}
  zero_mem' := by
    refine ⟨0, ⟨⟨measurable_const, by simp⟩, by simp⟩, ?_⟩
    filter_upwards [Lp.coeFn_zero ℂ 2 D.μ] with x hx
    exact hx.symm
  add_mem' := by
    rintro a b ⟨F, ⟨⟨m, e⟩, i⟩, h⟩ ⟨F', ⟨⟨m', e'⟩, i'⟩, h'⟩
    refine ⟨F + F', ⟨⟨m.add m', fun k g => ?_⟩, fun u g => ?_⟩, ?_⟩
    · simp [e k g, e' k g, mul_add]
    · simp [i u g, i' u g, mul_add]
    · filter_upwards [h, h', Lp.coeFn_add a b] with x h1 h2 h3
      rw [Pi.add_apply, h1, h2]
      exact h3.symm
  smul_mem' := by
    rintro c a ⟨F, ⟨⟨m, e⟩, i⟩, h⟩
    refine ⟨fun g => c * F g, ⟨⟨m.const_mul c, fun k g => ?_⟩, fun u g => ?_⟩, ?_⟩
    · simp only [e k g]; ring
    · simp only [i u g]; ring
    · filter_upwards [h, Lp.coeFn_smul c a] with x h1 h3
      simp [h1, h3]

lemma fib (y : ℝ) : Fiber D y = sub D y := Submodule.span_eq (sub D y)

lemma mem_fib (y : ℝ) (v : Lp ℂ 2 D.μ) : v ∈ Fiber D y ↔ Represents D y v := by
  rw [fib]; rfl

lemma ph_add (y s t : ℝ) : phase y (s + t) = phase y s * phase y t := by
  unfold phase
  rw [mul_add, Real.exp_add, add_mul, AddChar.map_add_eq_mul]
  push_cast; ring

lemma ph0 (y : ℝ) : phase y 0 = 1 := by simp [phase]

lemma shift (y z : ℝ) (v : Lp ℂ 2 D.μ) (h : Represents D y v) : Represents D z v := by
  obtain ⟨F, ⟨⟨m, e⟩, i⟩, h⟩ := h
  let q : ℝ → ℂ := fun t => (Real.fourierChar (t * (z - y)) : ℂ)
  have hq : Continuous q :=
    continuous_subtype_val.comp (Real.continuous_fourierChar.comp (continuous_id.mul continuous_const))
  have key : ∀ u, q u * phase y u = phase z u := by
    intro u
    simp only [q, phase]
    have : u * z = u * (z - y) + u * y := by ring
    rw [this, AddChar.map_add_eq_mul]
    push_cast; ring
  have qadd : ∀ s t, q (s + t) = q s * q t := by
    intro s t
    simp only [q]
    rw [add_mul, AddChar.map_add_eq_mul]; push_cast; rfl
  refine ⟨fun g => q (D.r g) * F g, ⟨⟨(hq.comp D.continuous_r).measurable.mul m, fun k g => ?_⟩,
    fun u g => ?_⟩, ?_⟩
  · simp only [D.invariant, e k g]; ring
  · simp only [D.translate, qadd, i u g, ← key u]; ring
  · filter_upwards [h] with x hx
    simp [D.normalized, q, hx]

def P (S : Set (G → ℂ)) (f : G → ℂ) (B : ℝ → Fiber D 0) : Prop :=
  f ∈ Elementary D S ∧ Test D f ∧ (∀ y g, Integrable (kernel D f y g)) ∧
    (∀ y, Induced D y (Mellin D f y)) ∧
    (∀ y, ∀ᵐ x ∂D.μ, Mellin D f y (D.rep x) = (B y).val x)

lemma P_zero (S : Set (G → ℂ)) : P D S 0 0 := by
  have hk : ∀ y g, kernel D 0 y g = 0 := by
    intro y g; funext u; simp [kernel]
  have hM : ∀ y, Mellin D 0 y = 0 := by
    intro y; funext g; simp [Mellin, hk]
  refine ⟨zero_mem _, ⟨⟨measurable_const, by simp⟩, ∅, isCompact_empty, by simp⟩, ?_, ?_, ?_⟩
  · intro y g; rw [hk]; exact integrable_zero _ _ _
  · intro y; rw [hM]; exact ⟨⟨measurable_const, by simp⟩, by simp⟩
  · intro y
    filter_upwards [Lp.coeFn_zero ℂ 2 D.μ] with x hx
    simp only [Pi.zero_apply, ZeroMemClass.coe_zero]
    rw [hM]
    exact hx.symm

lemma P_add (S : Set (G → ℂ)) (f f' : G → ℂ) (B B' : ℝ → Fiber D 0)
    (h : P D S f B) (h' : P D S f' B') : P D S (f + f') (B + B') := by
  obtain ⟨a, ⟨⟨m, e⟩, C, hC, s⟩, k, i, r⟩ := h
  obtain ⟨a', ⟨⟨m', e'⟩, C', hC', s'⟩, k', i', r'⟩ := h'
  have hk : ∀ y g, kernel D (f + f') y g = kernel D f y g + kernel D f' y g := by
    intro y g; funext u; simp [kernel, mul_add]
  have hM : ∀ y, Mellin D (f + f') y = Mellin D f y + Mellin D f' y := by
    intro y; funext g
    simp only [Mellin, hk, Pi.add_apply]
    exact integral_add (k y g) (k' y g)
  refine ⟨add_mem a a', ⟨⟨m.add m', fun k g => ?_⟩, C ∪ C', hC.union hC', ?_⟩, ?_, ?_, ?_⟩
  · simp [e k g, e' k g, mul_add]
  · intro g hg
    by_cases h0 : f g = 0
    · have : f' g ≠ 0 := by simpa [h0] using hg
      obtain ⟨x, c, hc, q⟩ := s' g this
      exact ⟨x, c, Or.inr hc, q⟩
    · obtain ⟨x, c, hc, q⟩ := s g h0
      exact ⟨x, c, Or.inl hc, q⟩
  · intro y g; rw [hk]; exact (k y g).add (k' y g)
  · intro y; rw [hM]
    obtain ⟨⟨m1, e1⟩, i1⟩ := i y
    obtain ⟨⟨m2, e2⟩, i2⟩ := i' y
    refine ⟨⟨m1.add m2, fun k g => ?_⟩, fun u g => ?_⟩
    · simp [e1 k g, e2 k g, mul_add]
    · simp [i1 u g, i2 u g, mul_add]
  · intro y
    filter_upwards [r y, r' y, Lp.coeFn_add (B y).val (B' y).val] with x h1 h2 h3
    rw [hM, Pi.add_apply, h1, h2]
    exact h3.symm

lemma P_gen (S : Set (G → ℂ)) (v : Fiber D 0) (hv : v ∈ Vectors D S) (ψ : ℝ → ℂ)
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    ∃ f, P D S f (fun y => 𝓕 ψ y • v) := by
  obtain ⟨F, hS, hF, hae⟩ := hv
  have hF' := hF
  obtain ⟨⟨m, e⟩, i⟩ := hF'
  set f : G → ℂ := fun g => ψ (D.r g) / (2 * Real.pi : ℂ) * F g with hf
  have hk : ∀ y g u, kernel D f y g u =
      (Real.fourierChar (-(u * y)) : ℂ) * ψ (u + D.r g) * F g := by
    intro y g u
    have h1 : phase y (-u) * phase 0 u = (Real.fourierChar (-(u * y)) : ℂ) := by
      unfold phase
      rw [mul_zero, AddChar.map_zero_eq_one, neg_mul, mul_neg, Real.exp_neg]
      have : (Real.exp (Real.pi * u) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.exp_pos _).ne'
      push_cast at this ⊢
      field_simp
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp only [kernel, hf, D.translate, i u g]
    rw [← h1]
    field_simp
  have hint : ∀ y g, Integrable (kernel D f y g) := by
    intro y g
    have : Continuous (fun u => (Real.fourierChar (-(u * y)) : ℂ) * ψ (u + D.r g)) := by
      refine Continuous.mul ?_ (hψ.continuous.comp (continuous_id.add continuous_const))
      exact continuous_subtype_val.comp (Real.continuous_fourierChar.comp
        (continuous_id.mul continuous_const).neg)
    have h2 : Integrable (fun u => (Real.fourierChar (-(u * y)) : ℂ) * ψ (u + D.r g)) := by
      refine this.integrable_of_hasCompactSupport ?_
      exact (hc.comp_homeomorph (Homeomorph.addRight (D.r g))).mul_left
    exact (h2.mul_const (F g)).congr (Eventually.of_forall fun u => (hk y g u).symm)
  have hM : ∀ y g, Mellin D f y g = 𝓕 ψ y * ((Real.fourierChar (D.r g * y) : ℂ) * F g) := by
    intro y g
    have h1 : ∀ u, kernel D f y g u =
        (fun t => (Real.fourierChar (-(t * y)) : ℂ) * ψ t) (u + D.r g) *
          ((Real.fourierChar (D.r g * y) : ℂ) * F g) := by
      intro u
      have : -(u * y) = -((u + D.r g) * y) + D.r g * y := by ring
      rw [hk, this, AddChar.map_add_eq_mul]
      push_cast; ring
    unfold Mellin
    simp_rw [h1]
    rw [integral_mul_const, integral_add_right_eq_self
      (fun t => (Real.fourierChar (-(t * y)) : ℂ) * ψ t), Real.fourier_real_eq]
    rfl
  refine ⟨f, ?_, ⟨⟨?_, ?_⟩, ?_⟩, hint, ?_, ?_⟩
  · exact Submodule.subset_span ⟨F, hS, hF, ψ, hψ, hc, rfl⟩
  · exact (((hψ.continuous.comp D.continuous_r).measurable).div_const _).mul m
  · intro h g
    simp only [hf, D.invariant, e h g]; ring
  · refine ⟨(fun p : ℝ × G => D.a p.1 * p.2) '' (tsupport ψ ×ˢ range D.rep),
      (hc.prod D.compact).image ((D.continuous_a.comp continuous_fst).mul continuous_snd), ?_⟩
    intro g hg
    have h0 : ψ (D.r g) ≠ 0 := by
      intro h0; apply hg; simp [hf, h0]
    obtain ⟨h, x, q⟩ := D.decomp g
    exact ⟨h, _, ⟨(D.r g, D.rep x), ⟨subset_tsupport _ h0, mem_range_self _⟩, rfl⟩, q⟩
  · intro y
    have hq : Continuous (fun g => (Real.fourierChar (D.r g * y) : ℂ)) :=
      continuous_subtype_val.comp (Real.continuous_fourierChar.comp
        (D.continuous_r.mul continuous_const))
    have : Mellin D f y = fun g => 𝓕 ψ y * ((Real.fourierChar (D.r g * y) : ℂ) * F g) :=
      funext (hM y)
    rw [this]
    refine ⟨⟨(hq.measurable.mul m).const_mul _, fun h g => ?_⟩, fun u g => ?_⟩
    · simp only [D.invariant, e h g]; ring
    · have : phase y u = (Real.fourierChar (u * y) : ℂ) * phase 0 u := by
        simp [phase, mul_comm]
      simp only [D.translate, add_mul, AddChar.map_add_eq_mul, i u g, this]
      push_cast; ring
  · intro y
    filter_upwards [hae, Lp.coeFn_smul (𝓕 ψ y) v.val] with x h1 h2
    rw [hM, D.normalized]
    simp [h1, h2]

lemma dense_img (S : Set (G → ℂ)) (hS : Dense (Vectors D S)) : Dense {A | Image D S A} := by
  let M : AddSubmonoid (Lp (Fiber D 0) 2 positiveLine) :=
    { carrier := {A | ∃ f B, P D S f B ∧ B =ᵐ[positiveLine] A}
      zero_mem' := ⟨0, 0, P_zero D S, (Lp.coeFn_zero _ _ _).symm⟩
      add_mem' := by
        rintro a b ⟨f, B, h, q⟩ ⟨f', B', h', q'⟩
        exact ⟨f + f', B + B', P_add D S _ _ _ _ h h', (q.add q').trans (Lp.coeFn_add a b).symm⟩ }
  have sub : (M : Set (Lp (Fiber D 0) 2 positiveLine)) ⊆ {A | Image D S A} := by
    rintro A ⟨f, B, ⟨a, b, c, d, e⟩, q⟩
    refine ⟨f, a, b, c, fun y => ⟨d y, (B y).val, e y⟩, ?_⟩
    filter_upwards [q] with y hy
    rw [← hy]; exact e y
  refine Dense.mono sub ?_
  intro A
  change A ∈ closure (M : Set (Lp (Fiber D 0) 2 positiveLine))
  refine Lp.induction (p := 2) (by norm_num)
    (motive := fun A => A ∈ closure (M : Set (Lp (Fiber D 0) 2 positiveLine))) ?_ ?_ isClosed_closure A
  swap
  · intro f g _ _ _ hf hg
    exact M.topologicalClosure.add_mem hf hg
  intro c E hE hfin
  rw [Lp.simpleFunc.coe_indicatorConst]
  have main : ∀ v ∈ Vectors D S,
      indicatorConstLp 2 hE hfin.ne v ∈ closure (M : Set (Lp (Fiber D 0) 2 positiveLine)) := by
    intro v hv
    let L : ℂ →L[ℂ] Fiber D 0 := ContinuousLinearMap.toSpanSingleton ℂ v
    let Ψ : Lp ℂ 2 (volume : Measure ℝ) → Lp (Fiber D 0) 2 positiveLine := fun W =>
      L.compLpL 2 positiveLine (LpToLpRestrictCLM ℝ ℂ ℂ volume 2 (Ioi 0) (𝓕 W))
    have hΨ : Continuous Ψ := by
      refine (L.compLpL 2 positiveLine).continuous.comp
        ((LpToLpRestrictCLM ℝ ℂ ℂ volume 2 (Ioi 0)).continuous.comp ?_)
      exact (Lp.fourierTransformₗᵢ ℝ ℂ).continuous
    have hd : ∀ W, Ψ W ∈ closure (M : Set (Lp (Fiber D 0) 2 positiveLine)) := by
      intro W
      have hW : W ∈ closure {W : Lp ℂ 2 (volume : Measure ℝ) | ∃ ψ : ℝ → ℂ, ContDiff ℝ ∞ ψ ∧
          HasCompactSupport ψ ∧ W =ᵐ[volume] ψ} := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨g, g1, g2, g3⟩ := (Lp.memLp W).exist_eLpNorm_sub_le (by norm_num) (by norm_num)
          (half_pos hε)
        have gm : MemLp g 2 (volume : Measure ℝ) := g2.continuous.memLp_of_hasCompactSupport g1
        refine ⟨gm.toLp g, ⟨g, g2, g1, gm.coeFn_toLp⟩, ?_⟩
        rw [Lp.dist_def]
        have : eLpNorm (⇑W - ⇑(gm.toLp g)) 2 volume = eLpNorm (⇑W - g) 2 volume :=
          eLpNorm_congr_ae (EventuallyEq.sub (EventuallyEq.refl _ _) gm.coeFn_toLp)
        rw [this]
        refine lt_of_le_of_lt (ENNReal.toReal_le_of_le_ofReal (half_pos hε).le g3) (half_lt_self hε)
      refine closure_minimal ?_ (isClosed_closure.preimage hΨ) hW
      rintro W ⟨ψ, h1, h2, h3⟩
      apply subset_closure
      obtain ⟨f, hf⟩ := P_gen D S v hv ψ h1 h2
      refine ⟨f, _, hf, ?_⟩
      let s : SchwartzMap ℝ ℂ := h2.toSchwartzMap h1
      have hWs : W = s.toLp 2 volume := by
        apply Lp.ext
        exact h3.trans (s.coeFn_toLp 2 volume).symm
      have hFW : ⇑(𝓕 W : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume] 𝓕 ψ := by
        rw [hWs, SchwartzMap.toLp_fourier_eq]
        refine ((𝓕 s).coeFn_toLp 2 volume).trans ?_
        rw [SchwartzMap.fourier_coe]; rfl
      have h4 : ⇑(LpToLpRestrictCLM ℝ ℂ ℂ volume 2 (Ioi 0) (𝓕 W : Lp ℂ 2 (volume : Measure ℝ))) =ᵐ[positiveLine] 𝓕 ψ :=
        (LpToLpRestrictCLM_coeFn ℂ (Ioi 0) (𝓕 W : Lp ℂ 2 (volume : Measure ℝ))).trans (ae_restrict_of_ae hFW)
      filter_upwards [h4, L.coeFn_compLpL (p := 2) (μ := positiveLine)
        (LpToLpRestrictCLM ℝ ℂ ℂ volume 2 (Ioi 0) (𝓕 W : Lp ℂ 2 (volume : Measure ℝ)))] with y a b
      simp only [Ψ]
      exact (congrArg L a.symm).trans b.symm
    have hfin' : volume (E ∩ Ioi 0) ≠ ⊤ := by
      have := hfin.ne
      rwa [positiveLine, Measure.restrict_apply hE] at this
    let w : Lp ℂ 2 (volume : Measure ℝ) :=
      indicatorConstLp 2 (hE.inter measurableSet_Ioi) hfin' (1 : ℂ)
    have := hd (𝓕⁻ w)
    have eq : Ψ (𝓕⁻ w) = indicatorConstLp 2 hE hfin.ne v := by
      simp only [Ψ, FourierTransform.fourier_fourierInv_eq]
      apply Lp.ext
      have h4 : (LpToLpRestrictCLM ℝ ℂ ℂ volume 2 (Ioi 0) w) =ᵐ[positiveLine]
          (E ∩ Ioi 0).indicator (fun _ => (1 : ℂ)) :=
        (LpToLpRestrictCLM_coeFn ℂ (Ioi 0) w).trans (ae_restrict_of_ae indicatorConstLp_coeFn)
      have h5 : ∀ᵐ y ∂positiveLine, y ∈ Ioi (0:ℝ) := ae_restrict_mem measurableSet_Ioi
      filter_upwards [h4, h5, L.coeFn_compLpL (p := 2) (μ := positiveLine)
        (LpToLpRestrictCLM ℝ ℂ ℂ volume 2 (Ioi 0) w),
        (indicatorConstLp_coeFn (p := 2) (hs := hE) (hμs := hfin.ne) (c := v))] with y a m b d
      rw [b, d]
      refine (congrArg L a).trans ?_
      by_cases hy : y ∈ E
      · rw [indicator_of_mem (show y ∈ E ∩ Ioi 0 from ⟨hy, m⟩), indicator_of_mem hy]
        simp [L]
      · rw [indicator_of_notMem (fun h => hy h.1), indicator_of_notMem hy]
        simp
    rwa [eq] at this
  have hcont : Continuous (fun v : Fiber D 0 => indicatorConstLp 2 hE hfin.ne v) := by
    refine (LipschitzWith.of_dist_le_mul (K := (positiveLine.real E ^ (1 / (2:ENNReal).toReal)).toNNReal)
      fun a b => ?_).continuous
    rw [dist_eq_norm, dist_eq_norm]
    have : indicatorConstLp 2 hE hfin.ne a - indicatorConstLp 2 hE hfin.ne b
        = indicatorConstLp 2 hE hfin.ne (a - b) := by
      rw [indicatorConstLp, indicatorConstLp, indicatorConstLp, ← MemLp.toLp_sub]
      congr 1
      exact (indicator_sub' E (fun _ => a) (fun _ => b)).symm
    rw [this, norm_indicatorConstLp (by norm_num) (by norm_num),
      Real.coe_toNNReal _ (by positivity), mul_comm]
  have hcl : IsClosed {v : Fiber D 0 |
      indicatorConstLp 2 hE hfin.ne v ∈ closure (M : Set (Lp (Fiber D 0) 2 positiveLine))} :=
    isClosed_closure.preimage hcont
  exact closure_minimal (fun v hv => main v hv) hcl (hS c)

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_393716.main := by
  intro G X _ _ _ _ _ _ D
  refine ⟨OMA_H_S.mem_fib D, fun y => ?_, ?_, fun S hS => OMA_H_S.dense_img D S hS⟩
  · ext v
    rw [OMA_H_S.mem_fib, OMA_H_S.mem_fib]
    exact ⟨OMA_H_S.shift D y 0 v, OMA_H_S.shift D 0 y v⟩
  · apply OMA_H_S.dense_img D univ
    have : OMA.S_mo_393716.Vectors D univ = univ := by
      refine eq_univ_of_forall fun v => ?_
      obtain ⟨F, h1, h2⟩ := (OMA_H_S.mem_fib D 0 v.val).1 v.2
      exact ⟨F, mem_univ _, h1, h2⟩
    rw [this]; exact dense_univ
