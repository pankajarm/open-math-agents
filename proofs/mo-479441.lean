import OMAStatements.S_mo_479441
import Mathlib

namespace OMA.W3041
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal

noncomputable def ov (a b c d : ℝ) : ℝ := max (min b d - max a c) 0

theorem ov_eq (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) :
    ov a b c d = min b d - min b c - min a d + min a c := by
  unfold ov
  simp only [min_def, max_def]
  split_ifs <;> linarith

theorem ind_mul_ind (A C : Set ℝ) (s : ℝ) :
    A.indicator (1 : ℝ → ℝ) s * C.indicator 1 s = (A ∩ C).indicator 1 s := by
  rw [Set.inter_indicator_one]; rfl

theorem integral_ind_mul (T a b c d : ℝ) (ha : 0 ≤ a) (hb : b ≤ T) (hc : 0 ≤ c)
    (hd : d ≤ T) :
    ∫ s in Ioc 0 T, (Ioc a b).indicator (1 : ℝ → ℝ) s * (Ioc c d).indicator 1 s
      = ov a b c d := by
  simp_rw [ind_mul_ind]
  rw [integral_indicator_one (measurableSet_Ioc.inter measurableSet_Ioc),
    measureReal_restrict_apply (measurableSet_Ioc.inter measurableSet_Ioc)]
  have hsub : Ioc a b ∩ Ioc c d ∩ Ioc 0 T = Ioc a b ∩ Ioc c d := by
    apply Set.inter_eq_left.2
    intro x hx
    simp only [Set.mem_inter_iff, Set.mem_Ioc] at hx ⊢
    constructor <;> linarith [hx.1.1, hx.1.2]
  rw [hsub, Set.Ioc_inter_Ioc, Real.volume_real_Ioc]
  rfl

theorem integrable_ind_mul (T a b c d e : ℝ) :
    Integrable (fun s => e * ((Ioc a b).indicator (1 : ℝ → ℝ) s * (Ioc c d).indicator 1 s))
      (volume.restrict (Ioc 0 T)) := by
  simp_rw [ind_mul_ind]
  exact ((integrable_const (1:ℝ)).indicator
    (measurableSet_Ioc.inter measurableSet_Ioc)).const_mul e

theorem Isum {ι κ : Type*} (T : ℝ) (I : Finset ι) (J : Finset κ) (c : ι → ℝ) (a b : ι → ℝ)
    (d : κ → ℝ) (a' b' : κ → ℝ) (ha : ∀ i ∈ I, 0 ≤ a i) (hb : ∀ i ∈ I, b i ≤ T)
    (ha' : ∀ j ∈ J, 0 ≤ a' j) (hb' : ∀ j ∈ J, b' j ≤ T) :
    ∫ s in Ioc 0 T, (∑ i ∈ I, c i * (Ioc (a i) (b i)).indicator (1 : ℝ → ℝ) s) *
        (∑ j ∈ J, d j * (Ioc (a' j) (b' j)).indicator (1 : ℝ → ℝ) s)
      = ∑ i ∈ I, ∑ j ∈ J, c i * d j * ov (a i) (b i) (a' j) (b' j) := by
  simp_rw [Finset.sum_mul_sum]
  have e1 : ∀ s, ∑ i ∈ I, ∑ j ∈ J, c i * (Ioc (a i) (b i)).indicator (1 : ℝ → ℝ) s *
      (d j * (Ioc (a' j) (b' j)).indicator (1 : ℝ → ℝ) s) =
      ∑ i ∈ I, ∑ j ∈ J, (c i * d j) * ((Ioc (a i) (b i)).indicator (1 : ℝ → ℝ) s *
      (Ioc (a' j) (b' j)).indicator (1 : ℝ → ℝ) s) := by
    intro s; apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring
  simp_rw [e1]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
    integrable_ind_mul T _ _ _ _ _))]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_finsetSum _ (fun j _ => integrable_ind_mul T _ _ _ _ _)]
  apply Finset.sum_congr rfl
  intro j hj
  rw [integral_const_mul, integral_ind_mul T _ _ _ _ (ha i hi) (hb i hi) (ha' j hj) (hb' j hj)]

section prob
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ}

theorem memLp_B (hB : IsPreBrownianReal B P) (s : ℝ≥0) : MemLp (B s) 2 P :=
  (hB.isGaussianProcess.hasGaussianLaw_eval s).memLp_two

theorem integrable_BB (hB : IsPreBrownianReal B P) (s u : ℝ≥0) :
    Integrable (fun ω => B s ω * B u ω) P :=
  (memLp_B hB s).integrable_mul (memLp_B hB u)

theorem EBB (hB : IsPreBrownianReal B P) (s u : ℝ≥0) :
    ∫ ω, B s ω * B u ω ∂P = min (s : ℝ) (u : ℝ) := by
  have h := covariance_eq_sub (memLp_B hB s) (memLp_B hB u)
  rw [hB.covariance_eval, hB.integral_eval, hB.integral_eval] at h
  simp only [mul_zero, sub_zero, NNReal.coe_min] at h
  rw [h]; rfl

theorem Einc (hB : IsPreBrownianReal B P) (a b c d : ℝ≥0) :
    ∫ ω, (B b ω - B a ω) * (B d ω - B c ω) ∂P =
      min (b : ℝ) d - min (b : ℝ) c - min (a : ℝ) d + min (a : ℝ) c := by
  have e : ∀ ω, (B b ω - B a ω) * (B d ω - B c ω) =
      B b ω * B d ω - B b ω * B c ω - B a ω * B d ω + B a ω * B c ω := fun ω => by ring
  simp_rw [e]
  rw [integral_add, integral_sub, integral_sub, EBB hB, EBB hB, EBB hB, EBB hB]
  all_goals first
    | exact integrable_BB hB _ _
    | exact (integrable_BB hB _ _).sub (integrable_BB hB _ _)
    | exact ((integrable_BB hB _ _).sub (integrable_BB hB _ _)).sub (integrable_BB hB _ _)

theorem integrable_inc_mul (hB : IsPreBrownianReal B P) (a b c d : ℝ≥0) (e : ℝ) :
    Integrable (fun ω => e * ((B b ω - B a ω) * (B d ω - B c ω))) P := by
  apply Integrable.const_mul
  exact ((memLp_B hB b).sub (memLp_B hB a)).integrable_mul ((memLp_B hB d).sub (memLp_B hB c))

theorem Esum {ι κ : Type*} (hB : IsPreBrownianReal B P) (I : Finset ι) (J : Finset κ)
    (c : ι → ℝ) (a b : ι → ℝ≥0) (d : κ → ℝ) (a' b' : κ → ℝ≥0)
    (hab : ∀ i ∈ I, a i ≤ b i) (hab' : ∀ j ∈ J, a' j ≤ b' j) :
    ∫ ω, (∑ i ∈ I, c i * (B (b i) ω - B (a i) ω)) * (∑ j ∈ J, d j * (B (b' j) ω - B (a' j) ω)) ∂P
      = ∑ i ∈ I, ∑ j ∈ J, c i * d j * ov (a i) (b i) (a' j) (b' j) := by
  simp_rw [Finset.sum_mul_sum]
  have e1 : ∀ ω, ∑ i ∈ I, ∑ j ∈ J, c i * (B (b i) ω - B (a i) ω) * (d j * (B (b' j) ω - B (a' j) ω))
      = ∑ i ∈ I, ∑ j ∈ J, (c i * d j) * ((B (b i) ω - B (a i) ω) * (B (b' j) ω - B (a' j) ω)) := by
    intro ω; apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring
  simp_rw [e1]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
    integrable_inc_mul hB _ _ _ _ _))]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_finsetSum _ (fun j _ => integrable_inc_mul hB _ _ _ _ _)]
  apply Finset.sum_congr rfl
  intro j hj
  rw [integral_const_mul, Einc hB, ov_eq _ _ _ _ (by exact_mod_cast hab i hi)
    (by exact_mod_cast hab' j hj)]

end prob
end OMA.W3041

namespace OMA.W3041
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

noncomputable def phi (f : ℝ → ℝ) (t : ℝ) (N : ℕ) (s : ℝ) : ℝ :=
  ∑ i ∈ Finset.range N, f ((i : ℝ) * t / N) *
    (Ioc ((i : ℝ) * t / N) (((i : ℝ) + 1) * t / N)).indicator (1 : ℝ → ℝ) s

noncomputable def idx (t : ℝ) (N : ℕ) (s : ℝ) : ℕ := ⌈s * N / t⌉₊ - 1

theorem idx_bounds (t : ℝ) (ht : 0 < t) (N : ℕ) (hN : 0 < N) (s : ℝ) (hs : s ∈ Ioc 0 t) :
    1 ≤ ⌈s * N / t⌉₊ ∧ idx t N s < N ∧
    ((idx t N s : ℕ) : ℝ) < s * N / t ∧ s * N / t ≤ (idx t N s : ℝ) + 1 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hx : 0 < s * N / t := by have := hs.1; positivity
  have hxN : s * N / t ≤ N := by
    rw [div_le_iff₀ ht]; nlinarith [hs.2]
  have h1 : 1 ≤ ⌈s * N / t⌉₊ := Nat.one_le_iff_ne_zero.2 (by
    intro h; rw [Nat.ceil_eq_zero] at h; linarith)
  have h2 : ⌈s * N / t⌉₊ ≤ N := Nat.ceil_le.2 hxN
  have hc1 := Nat.le_ceil (s * N / t)
  have hc2 := Nat.ceil_lt_add_one hx.le
  have hcast : ((idx t N s : ℕ) : ℝ) = (⌈s * N / t⌉₊ : ℝ) - 1 := by
    unfold idx; rw [Nat.cast_sub h1]; simp
  refine ⟨h1, by unfold idx; omega, ?_, ?_⟩
  · rw [hcast]; linarith
  · rw [hcast]; linarith

theorem mem_Ioc_iff_idx (t : ℝ) (ht : 0 < t) (N : ℕ) (hN : 0 < N) (s : ℝ) (hs : s ∈ Ioc 0 t)
    (i : ℕ) : s ∈ Ioc ((i : ℝ) * t / N) (((i : ℝ) + 1) * t / N) ↔ i = idx t N s := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨_, _, hl, hu⟩ := idx_bounds t ht N hN s hs
  have key : s ∈ Ioc ((i : ℝ) * t / N) (((i : ℝ) + 1) * t / N) ↔
      (i : ℝ) < s * N / t ∧ s * N / t ≤ (i : ℝ) + 1 := by
    simp only [Set.mem_Ioc]
    rw [div_lt_iff₀ hN', le_div_iff₀ hN', lt_div_iff₀ ht, div_le_iff₀ ht]
  rw [key]
  constructor
  · rintro ⟨h1, h2⟩
    have a1 : (i : ℝ) < (idx t N s : ℝ) + 1 := by linarith
    have a2 : (idx t N s : ℝ) < (i : ℝ) + 1 := by linarith
    have b1 : i < idx t N s + 1 := by exact_mod_cast a1
    have b2 : idx t N s < i + 1 := by exact_mod_cast a2
    omega
  · rintro rfl; exact ⟨hl, hu⟩

theorem phi_eq (f : ℝ → ℝ) (t : ℝ) (ht : 0 < t) (N : ℕ) (hN : 0 < N) (s : ℝ)
    (hs : s ∈ Ioc 0 t) : phi f t N s = f ((idx t N s : ℝ) * t / N) := by
  unfold phi
  obtain ⟨_, hlt, _, _⟩ := idx_bounds t ht N hN s hs
  rw [Finset.sum_eq_single (idx t N s)]
  · rw [Set.indicator_of_mem ((mem_Ioc_iff_idx t ht N hN s hs _).2 rfl)]; simp
  · intro i _ hi
    rw [Set.indicator_of_notMem (fun h => hi ((mem_Ioc_iff_idx t ht N hN s hs i).1 h))]; simp
  · intro h; exact absurd (Finset.mem_range.2 hlt) h

theorem grid_mem (t : ℝ) (ht : 0 < t) (N : ℕ) (hN : 0 < N) (s : ℝ) (hs : s ∈ Ioc 0 t) :
    s - t / N ≤ (idx t N s : ℝ) * t / N ∧ (idx t N s : ℝ) * t / N < s := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨_, _, hl, hu⟩ := idx_bounds t ht N hN s hs
  have e : s = (s * N / t) * t / N := by field_simp
  constructor
  · have : s - t / N = (s * N / t - 1) * t / N := by field_simp
    rw [this]
    apply div_le_div_of_nonneg_right _ hN'.le
    apply mul_le_mul_of_nonneg_right _ ht.le
    linarith
  · conv_rhs => rw [e]
    apply div_lt_div_of_pos_right _ hN'
    exact mul_lt_mul_of_pos_right hl ht

theorem phi_tendsto (f : ℝ → ℝ) (t : ℝ) (ht : 0 < t) (s : ℝ) (hs : s ∈ Ioc 0 t)
    (hc : ContinuousWithinAt f (Ioc 0 t) s) :
    Tendsto (fun N => phi f t N s) atTop (𝓝 (f s)) := by
  have hev : ∀ᶠ N : ℕ in atTop, phi f t N s = f ((idx t N s : ℝ) * t / N) :=
    eventually_atTop.2 ⟨1, fun N hN => phi_eq f t ht N hN s hs⟩
  refine Tendsto.congr' (EventuallyEq.symm hev) ?_
  have hu : Tendsto (fun N : ℕ => (idx t N s : ℝ) * t / N) atTop (𝓝[Ioc 0 t] s) := by
    apply tendsto_nhdsWithin_iff.2
    have htn : Tendsto (fun N : ℕ => t / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    constructor
    · have h1 : Tendsto (fun N : ℕ => s - t / (N : ℝ)) atTop (𝓝 s) := by
        simpa using (tendsto_const_nhds (x := s)).sub htn
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds
      · exact eventually_atTop.2 ⟨1, fun N hN => (grid_mem t ht N hN s hs).1⟩
      · exact eventually_atTop.2 ⟨1, fun N hN => (grid_mem t ht N hN s hs).2.le⟩
    · have h2 : ∀ᶠ N : ℕ in atTop, t / (N : ℝ) < s := (tendsto_order.1 htn).2 s hs.1
      filter_upwards [h2, eventually_ge_atTop 1] with N hN hN1
      have := grid_mem t ht N hN1 s hs
      exact ⟨by linarith [this.1], by linarith [this.2, hs.2]⟩
  exact hc.tendsto.comp hu

theorem phi_bound (f : ℝ → ℝ) (t : ℝ) (ht : 0 < t) (C : ℝ) (hC : ∀ s ∈ Icc 0 t, |f s| ≤ C)
    (hC0 : 0 ≤ C) (N : ℕ) (s : ℝ) (hs : s ∈ Ioc 0 t) : |phi f t N s| ≤ C := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [phi, hC0]
  rw [phi_eq f t ht N hN s hs]
  apply hC
  have := grid_mem t ht N hN s hs
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  exact ⟨by positivity, by linarith [hs.2]⟩

theorem measurable_phi (f : ℝ → ℝ) (t : ℝ) (N : ℕ) : Measurable (phi f t N) := by
  unfold phi
  apply Finset.measurable_sum
  intro i _
  exact measurable_const.mul (measurable_const.indicator measurableSet_Ioc)

theorem phi_L2 (f : ℝ → ℝ) (t : ℝ) (ht : 0 < t) (C : ℝ) (hC : ∀ s ∈ Icc 0 t, |f s| ≤ C)
    (hcont : ContinuousOn f (Ioc 0 t)) :
    Tendsto (fun N => ∫ s in Ioc 0 t, (phi f t N s - f s) ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun N => ∫ s in Ioc 0 t, (phi f t N s) ^ 2) atTop
      (𝓝 (∫ s in Ioc 0 t, (f s) ^ 2)) := by
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC t ⟨ht.le, le_rfl⟩)
  have hfm : AEStronglyMeasurable f (volume.restrict (Ioc 0 t)) :=
    hcont.aestronglyMeasurable measurableSet_Ioc
  have hlim : ∀ᵐ s ∂(volume.restrict (Ioc 0 t)), Tendsto (fun N => phi f t N s) atTop
      (𝓝 (f s)) := by
    apply ae_restrict_of_forall_mem measurableSet_Ioc
    intro s hs
    exact phi_tendsto f t ht s hs (hcont s hs)
  have hfb : ∀ s ∈ Ioc 0 t, |f s| ≤ C := fun s hs => hC s ⟨hs.1.le, hs.2⟩
  constructor
  · have := tendsto_integral_of_dominated_convergence (μ := volume.restrict (Ioc 0 t))
      (F := fun N s => (phi f t N s - f s) ^ 2) (f := fun _ => (0:ℝ)) (fun _ => (2 * C) ^ 2)
      (fun N => ((measurable_phi f t N).aestronglyMeasurable.sub hfm).pow 2)
      (integrable_const _)
      (fun N => by
        apply ae_restrict_of_forall_mem measurableSet_Ioc
        intro s hs
        have h1 := phi_bound f t ht C hC hC0 N s hs
        have h2 := hfb s hs
        rw [Real.norm_eq_abs, abs_pow]
        apply pow_le_pow_left₀ (abs_nonneg _)
        calc |phi f t N s - f s| ≤ |phi f t N s| + |f s| := abs_sub _ _
          _ ≤ 2 * C := by linarith)
      (by
        filter_upwards [hlim] with s hs
        have := (hs.sub (tendsto_const_nhds (x := f s))).pow 2
        simpa using this)
    simpa using this
  · exact tendsto_integral_of_dominated_convergence (μ := volume.restrict (Ioc 0 t))
      (F := fun N s => (phi f t N s) ^ 2) (fun _ => C ^ 2)
      (fun N => (measurable_phi f t N).aestronglyMeasurable.pow 2)
      (integrable_const _)
      (fun N => by
        apply ae_restrict_of_forall_mem measurableSet_Ioc
        intro s hs
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (phi_bound f t ht C hC hC0 N s hs) 2)
      (by
        filter_upwards [hlim] with s hs
        exact hs.pow 2)

end OMA.W3041

namespace OMA.W3041
open MeasureTheory ProbabilityTheory Filter Set OMA.S_mo_479441
open scoped NNReal Topology

theorem bracket_ge_one {d : ℕ} (x : Fin d → ℝ) : 1 ≤ bracket x := by
  unfold bracket
  have : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have h : (1:ℝ) ≤ 1 + ∑ i, x i ^ 2 := by linarith
  calc (1:ℝ) = Real.sqrt 1 := by simp
    _ ≤ Real.sqrt (1 + ∑ i, x i ^ 2) := Real.sqrt_le_sqrt h

theorem bracket_sq {d : ℕ} (x : Fin d → ℝ) : bracket x ^ 2 = 1 + ∑ i, x i ^ 2 := by
  unfold bracket
  rw [Real.sq_sqrt]
  have : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  linarith

section rhocalc
variable (ρ : ℝ → ℝ) (hρs : ContDiffOn ℝ (⊤ : ℕ∞) ρ (Ici 0))

include hρs in
theorem rho_hasDeriv (r : ℝ) (hr : 0 < r) : HasDerivAt ρ (deriv ρ r) r := by
  have h1 : ContDiffOn ℝ (⊤ : ℕ∞) ρ (Ioi 0) := hρs.mono Ioi_subset_Ici_self
  have h2 : ContDiffAt ℝ (⊤ : ℕ∞) ρ r := h1.contDiffAt (Ioi_mem_nhds hr)
  exact (h2.differentiableAt (by simp)).hasDerivAt

include hρs in
theorem rho_deriv_cont : ContinuousOn (deriv ρ) (Ioi 0) := by
  have h1 : ContDiffOn ℝ (⊤ : ℕ∞) ρ (Ioi 0) := hρs.mono Ioi_subset_Ici_self
  exact h1.continuousOn_deriv_of_isOpen isOpen_Ioi (by simp)

include hρs in
theorem rho_cont : ContinuousOn ρ (Ioi 0) :=
  (hρs.mono Ioi_subset_Ici_self).continuousOn

include hρs in
theorem rhoT_hasDeriv {d : ℕ} (x : Fin d → ℝ) (s : ℝ) (hs : 0 < s) :
    HasDerivAt (fun s => rhoT ρ s x)
      (deriv ρ (bracket x / s) * (bracket x * -(s ^ 2)⁻¹)) s := by
  have hb : 0 < bracket x := lt_of_lt_of_le one_pos (bracket_ge_one x)
  have h1 := (hasDerivAt_inv hs.ne').const_mul (bracket x)
  have h2 := rho_hasDeriv ρ hρs (bracket x * s⁻¹) (by positivity)
  have h3 := h2.comp s h1
  rw [div_eq_mul_inv]
  refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun y => ?_))
  show ρ (bracket x / y) = ρ (bracket x * y⁻¹)
  rw [div_eq_mul_inv]

include hρs in
theorem rhoDot_eq {d : ℕ} (x : Fin d → ℝ) (s : ℝ) (hs : 0 < s) :
    rhoDot ρ s x = deriv ρ (bracket x / s) * (bracket x * -(s ^ 2)⁻¹) :=
  (rhoT_hasDeriv ρ hρs x s hs).deriv

include hρs in
theorem rhoT_cont {d : ℕ} (x : Fin d → ℝ) : ContinuousOn (fun s => rhoT ρ s x) (Ioi 0) := by
  have hb : 0 < bracket x := lt_of_lt_of_le one_pos (bracket_ge_one x)
  apply (rho_cont ρ hρs).comp (continuousOn_const.div continuousOn_id (fun s hs => ne_of_gt hs))
  intro s hs; exact div_pos hb hs

include hρs in
theorem rhoDot_cont {d : ℕ} (x : Fin d → ℝ) : ContinuousOn (fun s => rhoDot ρ s x) (Ioi 0) := by
  have hb : 0 < bracket x := lt_of_lt_of_le one_pos (bracket_ge_one x)
  have e : EqOn (fun s => rhoDot ρ s x)
      (fun s => deriv ρ (bracket x / s) * (bracket x * -(s ^ 2)⁻¹)) (Ioi 0) :=
    fun s hs => rhoDot_eq ρ hρs x s hs
  refine ContinuousOn.congr ?_ e
  apply ContinuousOn.mul
  · apply (rho_deriv_cont ρ hρs).comp (continuousOn_const.div continuousOn_id
      (fun s hs => ne_of_gt hs))
    intro s hs; exact div_pos hb hs
  · apply continuousOn_const.mul
    apply ContinuousOn.neg
    apply ContinuousOn.inv₀ (continuousOn_id.pow 2)
    intro s hs; exact pow_ne_zero 2 (ne_of_gt hs)

noncomputable def Fk {d : ℕ} (x : Fin d → ℝ) (s : ℝ) : ℝ := (bracket x)⁻¹ * sigmaT ρ s x

include hρs in
theorem Fk_cont {d : ℕ} (x : Fin d → ℝ) : ContinuousOn (Fk ρ x) (Ioi 0) := by
  unfold Fk sigmaT
  apply continuousOn_const.mul
  apply ContinuousOn.sqrt
  exact (continuousOn_const.mul (rhoDot_cont ρ hρs x)).mul (rhoT_cont ρ hρs x)

theorem Fk_zero {d : ℕ} (x : Fin d → ℝ) (s : ℝ) (h : rhoT ρ s x = 0) : Fk ρ x s = 0 := by
  unfold Fk sigmaT; rw [h]; simp

end rhocalc

end OMA.W3041

namespace OMA.W3041
open MeasureTheory ProbabilityTheory Filter Set OMA.S_mo_479441
open scoped NNReal Topology

section rhocalc2
variable (ρ : ℝ → ℝ) (hρs : ContDiffOn ℝ (⊤ : ℕ∞) ρ (Ici 0)) (R : ℝ) (hR0 : 0 < R)
  (hR : ∀ r, R ≤ r → ρ r = 0)

include hR0 hR in
theorem rhoT_vanish {d : ℕ} (x : Fin d → ℝ) (s : ℝ) (hs : 0 < s) (hsR : s ≤ bracket x / R) :
    rhoT ρ s x = 0 := by
  unfold rhoT
  apply hR
  rw [le_div_iff₀ hs]
  rw [le_div_iff₀ hR0] at hsR
  linarith

include hρs hR0 hR in
theorem Fk_bounded {d : ℕ} (x : Fin d → ℝ) (t : ℝ) (ht : 0 < t) :
    ∃ C, ∀ s ∈ Icc 0 t, |Fk ρ x s| ≤ C := by
  have hb : 0 < bracket x := lt_of_lt_of_le one_pos (bracket_ge_one x)
  set s0 := min (bracket x / R) t with hs0
  have hs0p : 0 < s0 := lt_min (div_pos hb hR0) ht
  obtain ⟨C1, hC1⟩ := (isCompact_Icc (a := s0) (b := t)).exists_bound_of_continuousOn
    ((Fk_cont ρ hρs x).mono (fun s hs => lt_of_lt_of_le hs0p hs.1))
  refine ⟨max C1 |Fk ρ x 0|, fun s hs => ?_⟩
  rcases eq_or_lt_of_le hs.1 with h | h
  · rw [← h]; exact le_max_right _ _
  · by_cases hss : s < s0
    · rw [Fk_zero ρ x s (rhoT_vanish ρ R hR0 hR x s h (le_trans hss.le (min_le_left _ _)))]
      simp only [abs_zero]
      exact le_trans (abs_nonneg _) (le_max_right _ _)
    · have := hC1 s ⟨le_of_not_gt hss, hs.2⟩
      rw [Real.norm_eq_abs] at this
      exact le_trans this (le_max_left _ _)

include hρs hR0 hR in
theorem Fk_sq_integral {d : ℕ} (x : Fin d → ℝ) (t : ℝ) (ht : 0 < t)
    (hσ : ∀ s : ℝ, 0 < s → 0 ≤ 2 * rhoDot ρ s x * rhoT ρ s x) :
    ∫ s in Ioc 0 t, (Fk ρ x s) ^ 2 = (bracket x)⁻¹ ^ 2 * (rhoT ρ t x) ^ 2 := by
  have hb : 0 < bracket x := lt_of_lt_of_le one_pos (bracket_ge_one x)
  set g : ℝ → ℝ := fun s => (bracket x)⁻¹ ^ 2 * (2 * rhoDot ρ s x * rhoT ρ s x) with hg
  have h1 : ∫ s in Ioc 0 t, (Fk ρ x s) ^ 2 = ∫ s in Ioc 0 t, g s := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    simp only [Fk, sigmaT, hg]
    rw [mul_pow, Real.sq_sqrt (hσ s hs.1)]
  set s0 := min (bracket x / R) t with hs0
  have hs0p : 0 < s0 := lt_min (div_pos hb hR0) ht
  have hs0t : s0 ≤ t := min_le_right _ _
  have h2 : ∫ s in Ioc 0 t, g s = ∫ s in Ioc s0 t, g s := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
    · intro s hs; exact ⟨lt_trans hs0p hs.1, hs.2⟩
    · intro s hs
      have hs1 : s ≤ s0 := by
        by_contra hc
        exact hs.2 ⟨lt_of_not_ge hc, hs.1.2⟩
      simp only [hg]
      rw [rhoT_vanish ρ R hR0 hR x s hs.1.1 (le_trans hs1 (min_le_left _ _))]
      ring
  rw [h1, h2, ← intervalIntegral.integral_of_le hs0t]
  have hderiv : ∀ y ∈ uIcc s0 t, HasDerivAt (fun s => (bracket x)⁻¹ ^ 2 * (rhoT ρ s x) ^ 2)
      (g y) y := by
    intro y hy
    rw [uIcc_of_le hs0t] at hy
    have hy0 : 0 < y := lt_of_lt_of_le hs0p hy.1
    have h3 := rhoT_hasDeriv ρ hρs x y hy0
    rw [← rhoDot_eq ρ hρs x y hy0] at h3
    have h4 := (h3.pow 2).const_mul ((bracket x)⁻¹ ^ 2)
    have h5 := h4.congr_deriv (show (bracket x)⁻¹ ^ 2 * ((2:ℕ) * rhoT ρ y x ^ (2 - 1) *
      rhoDot ρ y x) = g y by simp only [hg]; push_cast; ring)
    exact h5
  have hcont : ContinuousOn g (uIcc s0 t) := by
    rw [uIcc_of_le hs0t]
    apply continuousOn_const.mul
    apply ((continuousOn_const.mul (rhoDot_cont ρ hρs x)).mul (rhoT_cont ρ hρs x)).mono
    intro s hs; exact lt_of_lt_of_le hs0p hs.1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
  rw [rhoT_vanish ρ R hR0 hR x s0 hs0p (min_le_left _ _)]
  ring

end rhocalc2

end OMA.W3041

namespace OMA.W3041
open MeasureTheory ProbabilityTheory Filter Set OMA.S_mo_479441
open scoped NNReal Topology

section perk
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ}

theorem grid_cast (i N : ℕ) (t : ℝ≥0) : (((i : ℝ≥0) * t / N : ℝ≥0) : ℝ) = (i : ℝ) * t / N := by
  push_cast; rfl

theorem grid_cast1 (i N : ℕ) (t : ℝ≥0) :
    ((((i : ℝ≥0) + 1) * t / N : ℝ≥0) : ℝ) = ((i : ℝ) + 1) * t / N := by
  push_cast; rfl

theorem rs_eq (f : ℝ → ℝ) (t : ℝ≥0) (N : ℕ) (ω : Ω) :
    riemannSum f B t N ω = ∑ i ∈ Finset.range N, f ((i : ℝ) * t / N) *
      (B (((i : ℝ≥0) + 1) * t / N) ω - B ((i : ℝ≥0) * t / N) ω) := by
  unfold riemannSum; push_cast; rfl

theorem ES (hB : IsPreBrownianReal B P) (f : ℝ → ℝ) (t : ℝ≥0) (N M : ℕ) :
    ∫ ω, riemannSum f B t N ω * riemannSum f B t M ω ∂P =
      ∫ s in Ioc 0 (t : ℝ), phi f t N s * phi f t M s := by
  simp_rw [rs_eq]
  rw [Esum hB (Finset.range N) (Finset.range M) _ _ _ _ _ _
    (fun i _ => by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right (by simp) (by positivity))
    (fun i _ => by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right (by simp) (by positivity))]
  unfold phi
  rw [Isum (t : ℝ) (Finset.range N) (Finset.range M) _ _ _ _ _ _
    (fun i _ => by positivity) (fun i hi => ?_) (fun i _ => by positivity) (fun i hi => ?_)]
  · simp_rw [grid_cast, grid_cast1]
  · have hi' := Finset.mem_range.1 hi
    have hN : (0:ℝ) < N := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) hi')
    rw [div_le_iff₀ hN]
    have : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi'
    nlinarith [t.2]
  · have hi' := Finset.mem_range.1 hi
    have hN : (0:ℝ) < M := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) hi')
    rw [div_le_iff₀ hN]
    have : (i : ℝ) + 1 ≤ M := by exact_mod_cast hi'
    nlinarith [t.2]

theorem memLp_rs (hB : IsPreBrownianReal B P) (f : ℝ → ℝ) (t : ℝ≥0) (N : ℕ) :
    MemLp (riemannSum f B t N) 2 P := by
  have : riemannSum f B t N = fun ω => ∑ i ∈ Finset.range N, f ((i : ℝ) * t / N) *
      (B (((i : ℝ≥0) + 1) * t / N) ω - B ((i : ℝ≥0) * t / N) ω) := by
    funext ω; exact rs_eq f t N ω
  rw [this]
  apply memLp_finsetSum
  intro i _
  exact ((memLp_B hB _).sub (memLp_B hB _)).const_mul _

theorem integral_rs (hB : IsPreBrownianReal B P) (f : ℝ → ℝ) (t : ℝ≥0) (N : ℕ) :
    ∫ ω, riemannSum f B t N ω ∂P = 0 := by
  simp_rw [rs_eq]
  rw [integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro i _
    rw [integral_const_mul, integral_sub ((memLp_B hB _).integrable one_le_two)
      ((memLp_B hB _).integrable one_le_two),
      hB.integral_eval, hB.integral_eval]
    simp
  · intro i _
    exact (((memLp_B hB _).sub (memLp_B hB _)).integrable one_le_two).const_mul _

theorem gauss_rs (hB : IsPreBrownianReal B P) (f : ℝ → ℝ) (t : ℝ≥0) (N : ℕ) :
    HasGaussianLaw (riemannSum f B t N) P := by
  let τ : ℕ ⊕ ℕ → ℝ≥0 := fun j => Sum.elim (fun i : ℕ => ((i : ℝ≥0) + 1) * t / N)
    (fun i : ℕ => (i : ℝ≥0) * t / N) j
  let c : ℕ ⊕ ℕ → ℝ := fun j => Sum.elim (fun i : ℕ => f ((i : ℝ) * t / N))
    (fun i : ℕ => -f ((i : ℝ) * t / N)) j
  have hZ := (hB.isGaussianProcess.comp_right τ).smul c
  have h := hZ.hasGaussianLaw_fun_sum (I := (Finset.range N).disjSum (Finset.range N))
  have e : riemannSum f B t N = fun ω => ∑ j ∈ (Finset.range N).disjSum (Finset.range N),
      c j • (B ∘ τ) j ω := by
    funext ω
    rw [rs_eq, Finset.sum_disjSum]
    simp only [τ, c, Function.comp_apply, Sum.elim_inl, Sum.elim_inr, smul_eq_mul]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [e]
  exact h

end perk

end OMA.W3041

namespace OMA.W3041
open MeasureTheory ProbabilityTheory Filter Set OMA.S_mo_479441
open scoped NNReal Topology

section perk2
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ}

theorem integ_of_bdd (T : ℝ) (g : ℝ → ℝ) (hg : AEStronglyMeasurable g (volume.restrict (Ioc 0 T)))
    (K : ℝ) (hK : ∀ s ∈ Ioc 0 T, |g s| ≤ K) : Integrable g (volume.restrict (Ioc 0 T)) :=
  Integrable.of_bound hg K (ae_restrict_of_forall_mem measurableSet_Ioc
    (fun s hs => by rw [Real.norm_eq_abs]; exact hK s hs))

variable (f : ℝ → ℝ) (t : ℝ≥0) (ht : 0 < t) (C : ℝ) (hC : ∀ s ∈ Icc 0 (t : ℝ), |f s| ≤ C)
  (hcont : ContinuousOn f (Ioc 0 (t : ℝ)))

include ht hC in
theorem phi_integ (N M : ℕ) : Integrable (fun s => phi f t N s * phi f t M s)
    (volume.restrict (Ioc 0 (t : ℝ))) := by
  have ht' : (0 : ℝ) < t := ht
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC t ⟨ht'.le, le_rfl⟩)
  apply integ_of_bdd _ (fun s => phi f t N s * phi f t M s)
    (((measurable_phi f t N).mul (measurable_phi f t M)).aestronglyMeasurable) (C * C)
  intro s hs
  show |phi f t N s * phi f t M s| ≤ C * C
  rw [abs_mul]
  exact mul_le_mul (phi_bound f t ht' C hC hC0 N s hs) (phi_bound f t ht' C hC hC0 M s hs)
    (abs_nonneg _) hC0

include ht hC in
theorem sq_diff (hB : IsPreBrownianReal B P) (N M : ℕ) :
    ∫ ω, (riemannSum f B t N ω - riemannSum f B t M ω) ^ 2 ∂P =
      ∫ s in Ioc 0 (t : ℝ), (phi f t N s - phi f t M s) ^ 2 := by
  have e1 : ∀ ω, (riemannSum f B t N ω - riemannSum f B t M ω) ^ 2 =
      riemannSum f B t N ω * riemannSum f B t N ω -
      2 * (riemannSum f B t N ω * riemannSum f B t M ω) +
      riemannSum f B t M ω * riemannSum f B t M ω := fun ω => by ring
  have e2 : ∀ s, (phi f t N s - phi f t M s) ^ 2 =
      phi f t N s * phi f t N s - 2 * (phi f t N s * phi f t M s) +
      phi f t M s * phi f t M s := fun s => by ring
  simp_rw [e1, e2]
  have iP : ∀ a b : ℕ, Integrable (fun ω => riemannSum f B t a ω * riemannSum f B t b ω) P :=
    fun a b => (memLp_rs hB f t a).integrable_mul (memLp_rs hB f t b)
  have i1 : Integrable (fun ω => riemannSum f B t N ω * riemannSum f B t N ω -
      2 * (riemannSum f B t N ω * riemannSum f B t M ω)) P := (iP N N).sub ((iP N M).const_mul 2)
  have i2 : Integrable (fun ω => 2 * (riemannSum f B t N ω * riemannSum f B t M ω)) P :=
    (iP N M).const_mul 2
  have j1 : Integrable (fun s => phi f t N s * phi f t N s - 2 * (phi f t N s * phi f t M s))
      (volume.restrict (Ioc 0 (t : ℝ))) :=
    (phi_integ f t ht C hC N N).sub ((phi_integ f t ht C hC N M).const_mul 2)
  have j2 : Integrable (fun s => 2 * (phi f t N s * phi f t M s))
      (volume.restrict (Ioc 0 (t : ℝ))) := (phi_integ f t ht C hC N M).const_mul 2
  rw [integral_add i1 (iP M M), integral_sub (iP N N) i2, integral_const_mul,
    integral_add j1 (phi_integ f t ht C hC M M), integral_sub (phi_integ f t ht C hC N N) j2,
    integral_const_mul, ES hB, ES hB, ES hB]

include ht hC hcont in
theorem L2_bound (N M : ℕ) :
    ∫ s in Ioc 0 (t : ℝ), (phi f t N s - phi f t M s) ^ 2 ≤
      2 * (∫ s in Ioc 0 (t : ℝ), (phi f t N s - f s) ^ 2) +
      2 * (∫ s in Ioc 0 (t : ℝ), (phi f t M s - f s) ^ 2) := by
  have ht' : (0 : ℝ) < t := ht
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC t ⟨ht'.le, le_rfl⟩)
  have hfm : AEStronglyMeasurable f (volume.restrict (Ioc 0 (t:ℝ))) :=
    hcont.aestronglyMeasurable measurableSet_Ioc
  have hfb : ∀ s ∈ Ioc 0 (t:ℝ), |f s| ≤ C := fun s hs => hC s ⟨hs.1.le, hs.2⟩
  have iD : ∀ a : ℕ, Integrable (fun s => (phi f t a s - f s) ^ 2)
      (volume.restrict (Ioc 0 (t : ℝ))) := by
    intro a
    apply integ_of_bdd _ (fun s => (phi f t a s - f s) ^ 2)
      (((measurable_phi f t a).aestronglyMeasurable.sub hfm).pow 2) ((2 * C) ^ 2)
    intro s hs
    show |(phi f t a s - f s) ^ 2| ≤ (2 * C) ^ 2
    rw [abs_pow]
    apply pow_le_pow_left₀ (abs_nonneg _)
    have h1 := phi_bound f t ht' C hC hC0 a s hs
    have h2 := hfb s hs
    calc |phi f t a s - f s| ≤ |phi f t a s| + |f s| := abs_sub _ _
      _ ≤ 2 * C := by linarith
  have iE : Integrable (fun s => (phi f t N s - phi f t M s) ^ 2)
      (volume.restrict (Ioc 0 (t : ℝ))) := by
    apply integ_of_bdd _ (fun s => (phi f t N s - phi f t M s) ^ 2)
      ((((measurable_phi f t N).sub (measurable_phi f t M))).pow_const 2).aestronglyMeasurable
      ((2 * C) ^ 2)
    intro s hs
    show |(phi f t N s - phi f t M s) ^ 2| ≤ (2 * C) ^ 2
    rw [abs_pow]
    apply pow_le_pow_left₀ (abs_nonneg _)
    have h1 := phi_bound f t ht' C hC hC0 N s hs
    have h2 := phi_bound f t ht' C hC hC0 M s hs
    calc |phi f t N s - phi f t M s| ≤ |phi f t N s| + |phi f t M s| := abs_sub _ _
      _ ≤ 2 * C := by linarith
  have e : 2 * (∫ s in Ioc 0 (t : ℝ), (phi f t N s - f s) ^ 2) +
      2 * (∫ s in Ioc 0 (t : ℝ), (phi f t M s - f s) ^ 2) =
      ∫ s in Ioc 0 (t : ℝ), (2 * (phi f t N s - f s) ^ 2 + 2 * (phi f t M s - f s) ^ 2) := by
    have e0 := integral_add ((iD N).const_mul 2) ((iD M).const_mul 2)
    rw [integral_const_mul, integral_const_mul] at e0
    exact e0.symm
  rw [e]
  apply integral_mono iE (((iD N).const_mul 2).add ((iD M).const_mul 2))
  intro s
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (phi f t N s + phi f t M s - 2 * f s)]

include ht hC hcont in
theorem exists_SI (hB : IsPreBrownianReal B P) :
    ∃ Y, TendstoInMeasure P (fun N => riemannSum f B t N) atTop Y := by
  let F : ℕ → Lp ℝ 2 P := fun N => (memLp_rs hB f t N).toLp
  have hnorm : ∀ N M, ‖F N - F M‖ ^ 2 =
      ∫ ω, (riemannSum f B t N ω - riemannSum f B t M ω) ^ 2 ∂P := by
    intro N M
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    have h1 := Lp.coeFn_sub (F N) (F M)
    have h2 := (memLp_rs hB f t N).coeFn_toLp
    have h3 := (memLp_rs hB f t M).coeFn_toLp
    filter_upwards [h1, h2, h3] with ω e1 e2 e3
    rw [e1, Pi.sub_apply]
    simp only [F] at e2 e3 ⊢
    rw [e2, e3, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have hcau : CauchySeq F := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hL := (phi_L2 f t ht C hC hcont).1
    have hev := (tendsto_order.1 hL).2 (ε ^ 2 / 4) (by positivity)
    obtain ⟨N0, hN0⟩ := eventually_atTop.1 hev
    refine ⟨N0, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have h1 := hnorm m n
    rw [sq_diff f t ht C hC hB] at h1
    have h2 := L2_bound f t ht C hC hcont m n
    have h3 := hN0 m hm
    have h4 := hN0 n hn
    have h6 : 2 * (∫ s in Ioc 0 (t : ℝ), (phi f t m s - f s) ^ 2) +
        2 * (∫ s in Ioc 0 (t : ℝ), (phi f t n s - f s) ^ 2) < ε ^ 2 := by linarith [h3, h4]
    have h5 : ‖F m - F n‖ ^ 2 < ε ^ 2 := by
      rw [h1]
      exact lt_of_le_of_lt h2 h6
    exact lt_of_pow_lt_pow_left₀ 2 hε.le h5
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcau
  refine ⟨y, ?_⟩
  apply tendstoInMeasure_of_tendsto_eLpNorm (p := 2) two_ne_zero
    (fun N => (memLp_rs hB f t N).aestronglyMeasurable) (Lp.aestronglyMeasurable y)
  have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' F y).1 hy
  refine h.congr (fun N => ?_)
  apply eLpNorm_congr_ae
  exact (memLp_rs hB f t N).coeFn_toLp.sub EventuallyEq.rfl

end perk2

end OMA.W3041

namespace OMA.W3041
open MeasureTheory ProbabilityTheory Filter Set OMA.S_mo_479441
open scoped NNReal Topology

section perk3
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ}

variable (f : ℝ → ℝ) (t : ℝ≥0) (ht : 0 < t) (C : ℝ) (hC : ∀ s ∈ Icc 0 (t : ℝ), |f s| ≤ C)
  (hcont : ContinuousOn f (Ioc 0 (t : ℝ)))

theorem var_rs (hB : IsPreBrownianReal B P) (N : ℕ) :
    Var[riemannSum f B t N; P] = ∫ s in Ioc 0 (t : ℝ), phi f t N s ^ 2 := by
  rw [variance_eq_sub (memLp_rs hB f t N), integral_rs hB]
  have e1 : ∫ ω, (riemannSum f B t N ^ 2) ω ∂P = ∫ ω, riemannSum f B t N ω *
      riemannSum f B t N ω ∂P := by
    apply integral_congr_ae; filter_upwards with ω; simp [sq]
  rw [e1, ES hB]
  simp [sq]

theorem law_rs (hB : IsPreBrownianReal B P) (N : ℕ) :
    P.map (riemannSum f B t N) =
      gaussianReal 0 (∫ s in Ioc 0 (t : ℝ), phi f t N s ^ 2).toNNReal := by
  rw [(gauss_rs hB f t N).map_eq_gaussianReal, integral_rs hB, var_rs f t hB N]

include ht hC hcont in
theorem law_SI (hB : IsPreBrownianReal B P) (Y : Ω → ℝ)
    (hY : TendstoInMeasure P (fun N => riemannSum f B t N) atTop Y) :
    HasLaw Y (gaussianReal 0 (∫ s in Ioc 0 (t : ℝ), f s ^ 2).toNNReal) P := by
  set v : ℕ → ℝ := fun N => ∫ s in Ioc 0 (t : ℝ), phi f t N s ^ 2 with hvdef
  set v0 : ℝ := ∫ s in Ioc 0 (t : ℝ), f s ^ 2 with hv0
  have hv : Tendsto v atTop (𝓝 v0) := (phi_L2 f t ht C hC hcont).2
  have hcf : ∀ θ : ℝ, Tendsto (fun N => charFun (gaussianReal 0 (v N).toNNReal) θ) atTop
      (𝓝 (charFun (gaussianReal 0 v0.toNNReal) θ)) := by
    intro θ
    simp only [charFun_gaussianReal]
    apply Tendsto.cexp
    apply Tendsto.sub tendsto_const_nhds
    apply Tendsto.div_const
    apply Tendsto.mul_const
    have hc : Continuous (fun w : ℝ => ((w.toNNReal : ℝ≥0) : ℂ)) := by fun_prop
    exact (hc.tendsto v0).comp hv
  let μN : ℕ → ProbabilityMeasure ℝ := fun N => ⟨gaussianReal 0 (v N).toNNReal, inferInstance⟩
  let μ0 : ProbabilityMeasure ℝ := ⟨gaussianReal 0 v0.toNNReal, inferInstance⟩
  have h1 : Tendsto μN atTop (𝓝 μ0) := ProbabilityMeasure.tendsto_of_tendsto_charFun hcf
  have hmeas : ∀ N, AEMeasurable (riemannSum f B t N) P :=
    fun N => (memLp_rs hB f t N).aestronglyMeasurable.aemeasurable
  have hdist := hY.tendstoInDistribution hmeas
  have h2 := hdist.tendsto
  have h3 : (fun n => (⟨P.map (riemannSum f B t n),
      Measure.isProbabilityMeasure_map (hdist.forall_aemeasurable n)⟩ : ProbabilityMeasure ℝ))
      = μN := funext (fun n => Subtype.ext (law_rs f t hB n))
  rw [h3] at h2
  have h4 := tendsto_nhds_unique h2 h1
  exact ⟨hdist.aemeasurable_limit, congrArg Subtype.val h4⟩

noncomputable def Rf (N : ℕ) (x : ℝ≥0 → ℝ) : ℝ :=
  ∑ i ∈ Finset.range N, f ((i : ℝ) * t / N) * (x (((i : ℝ≥0) + 1) * t / N) - x ((i : ℝ≥0) * t / N))

theorem measurable_Rf (N : ℕ) : Measurable (Rf f t N) := by
  unfold Rf
  apply Finset.measurable_sum
  intro i _
  exact measurable_const.mul ((measurable_pi_apply _).sub (measurable_pi_apply _))

theorem factor_SI (Y : Ω → ℝ) (hY : TendstoInMeasure P (fun N => riemannSum f B t N) atTop Y) :
    ∃ G : (ℝ≥0 → ℝ) → ℝ, Measurable G ∧ Y =ᵐ[P] fun ω => G (fun s => B s ω) := by
  obtain ⟨ns, _, hae⟩ := hY.exists_seq_tendsto_ae
  refine ⟨fun x => limUnder atTop (fun j => Rf f t (ns j) x),
    (StronglyMeasurable.limUnder (fun j => (measurable_Rf f t (ns j)).stronglyMeasurable)).measurable,
    ?_⟩
  filter_upwards [hae] with ω hω
  have e : (fun j => Rf f t (ns j) (fun s => B s ω)) = fun j => riemannSum f B t (ns j) ω := by
    funext j; rw [rs_eq]; rfl
  show Y ω = limUnder atTop (fun j => Rf f t (ns j) (fun s => B s ω))
  rw [e]
  exact (hω.limUnder_eq).symm

end perk3

end OMA.W3041

namespace OMA.W3041
open MeasureTheory ProbabilityTheory Filter Set OMA.S_mo_479441
open scoped NNReal Topology

theorem theta_map {d : ℕ} (L : ℝ) (ρ : ℝ → ℝ) (t : ℝ≥0) :
    (theta d L).map (fourierMultiplier L (rhoT ρ t)) =
      Measure.infinitePi (fun k : Fin d → ℤ => gaussianReal 0
        ((bracket (freq L k))⁻¹ ^ 2 * (rhoT ρ t (freq L k)) ^ 2).toNNReal) := by
  unfold theta
  have e : fourierMultiplier L (rhoT ρ t) =
      fun (u : (Fin d → ℤ) → ℝ) k => (fun k x => rhoT ρ t (freq L k) * x) k (u k) := rfl
  rw [e, Measure.infinitePi_map_pi (f := fun k x => rhoT ρ t (freq L k) * x) _
    (fun k => measurable_const.mul measurable_id)]
  congr 1
  funext k
  rw [gaussianReal_map_const_mul, mul_zero]
  congr 1
  apply NNReal.eq
  have hb2 := bracket_sq (freq L k)
  have hpos : 0 < 1 + ∑ i, freq L k i ^ 2 := by
    have : 0 ≤ ∑ i, freq L k i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    linarith
  simp only [NNReal.coe_mul, NNReal.coe_mk]
  rw [Real.coe_toNNReal _ (inv_nonneg.2 hpos.le), Real.coe_toNNReal _ (by positivity)]
  rw [inv_pow, hb2]
  ring

end OMA.W3041

theorem OMA.W3041.aux : type_of% @OMA.S_mo_479441.main := by
  open MeasureTheory ProbabilityTheory Filter Set OMA.S_mo_479441 OMA.W3041 in
  intro d L hL ρ hρs hρnn hR hρ0 hσ t ht Ω _ P _ β hβ hind
  obtain ⟨R0, hR0⟩ := hR
  have hRpos : (0:ℝ) < max R0 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hRz : ∀ r, max R0 1 ≤ r → ρ r = 0 := fun r hr => hR0 r (le_trans (le_max_left _ _) hr)
  have ht' : (0:ℝ) < t := ht
  have hB : ∀ k, IsPreBrownianReal (β k) P := fun k => (hβ k).toIsPreBrownianReal
  have hbound : ∀ k : Fin d → ℤ, ∃ C, ∀ s ∈ Icc 0 (t:ℝ), |integrand L ρ k s| ≤ C :=
    fun k => Fk_bounded ρ hρs (max R0 1) hRpos hRz (freq L k) t ht'
  choose C hC using hbound
  have hcont : ∀ k : Fin d → ℤ, ContinuousOn (integrand L ρ k) (Ioc 0 (t:ℝ)) :=
    fun k => (Fk_cont ρ hρs (freq L k)).mono (fun s hs => hs.1)
  have hint : ∀ k : Fin d → ℤ, ∫ s in Ioc 0 (t:ℝ), (integrand L ρ k s) ^ 2 =
      (bracket (freq L k))⁻¹ ^ 2 * (rhoT ρ t (freq L k)) ^ 2 :=
    fun k => Fk_sq_integral ρ hρs (max R0 1) hRpos hRz (freq L k) t ht'
      (fun s hs => hσ s hs (freq L k))
  refine ⟨?_, ?_⟩
  · have hex : ∀ k : Fin d → ℤ, ∃ Y, TendstoInMeasure P (fun N => riemannSum (integrand L ρ k) (β k) t N)
        atTop Y := fun k => exists_SI (integrand L ρ k) t ht (C k) (hC k) (hcont k) (hB k)
    choose Y hY using hex
    exact ⟨Y, hY⟩
  · intro Y hY
    have hlaw : ∀ k : Fin d → ℤ, HasLaw (Y k) (gaussianReal 0
        ((bracket (freq L k))⁻¹ ^ 2 * (rhoT ρ t (freq L k)) ^ 2).toNNReal) P := by
      intro k
      rw [← hint k]
      exact law_SI (integrand L ρ k) t ht (C k) (hC k) (hcont k) (hB k) (Y k) (hY k)
    have hfac : ∀ k : Fin d → ℤ, ∃ G : (NNReal → ℝ) → ℝ, Measurable G ∧
        Y k =ᵐ[P] fun ω => G (fun s => β k s ω) :=
      fun k => factor_SI (integrand L ρ k) t (Y k) (hY k)
    choose G hGm hGe using hfac
    have hindY : iIndepFun Y P :=
      (hind.comp (fun k => G k) hGm).congr (fun k => (hGe k).symm)
    have hmeas : AEMeasurable (fun ω k => Y k ω) P :=
      aemeasurable_pi_lambda _ (fun k => (hlaw k).aemeasurable)
    rw [theta_map]
    exact hindY.hasLaw_infinitePi hlaw hmeas

theorem OMA.solution : type_of% @OMA.S_mo_479441.main := OMA.W3041.aux
