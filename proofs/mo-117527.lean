import OMAStatements.S_mo_117527
import Mathlib

namespace OMA.P117527
open OMA.S_mo_117527 Filter Topology
open scoped Cardinal

theorem fd_dual (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] :
    FiniteDimensional ℝ (StrongDual ℝ Z) ∧
      Module.finrank ℝ (StrongDual ℝ Z) = Module.finrank ℝ Z := by
  let e : Module.Dual ℝ Z ≃ₗ[ℝ] StrongDual ℝ Z := LinearMap.toContinuousLinearMap
  exact ⟨LinearEquiv.finiteDimensional e, by rw [← e.finrank_eq, Subspace.dual_finrank_eq]⟩

theorem reflexive_of_fd (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] : IsReflexiveSpace Z := by
  obtain ⟨h1, h2⟩ := fd_dual Z
  have := h1
  obtain ⟨h3, h4⟩ := fd_dual (StrongDual ℝ Z)
  have := h3
  have inj : Function.Injective (NormedSpace.inclusionInDoubleDual ℝ Z) :=
    (NormedSpace.inclusionInDoubleDualLi (𝕜 := ℝ) (E := Z)).injective
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [h4, h2])
    (f := (NormedSpace.inclusionInDoubleDual ℝ Z).toLinearMap)).mp inj

theorem dens_eq (T : Type) [NormedAddCommGroup T] [NormedSpace ℝ T] [Nontrivial T]
    [TopologicalSpace.SeparableSpace T] : densityChar T = ℵ₀ := by
  have : Infinite T := Module.Free.infinite ℝ T
  have hinf : ∀ s : Set T, Dense s → ℵ₀ ≤ Cardinal.mk s := by
    intro s hs
    rw [← Cardinal.infinite_iff]
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have hf : s.Finite := Set.toFinite s
    have h2 : s = Set.univ := by rw [← hs.closure_eq, hf.isClosed.closure_eq]
    rw [h2] at hf
    exact Set.infinite_univ hf
  obtain ⟨s, hsc, hsd⟩ := TopologicalSpace.exists_countable_dense T
  have hs : Cardinal.mk s = ℵ₀ := le_antisymm (Cardinal.mk_le_aleph0_iff.mpr hsc.to_subtype) (hinf s hsd)
  apply le_antisymm
  · exact csInf_le' ⟨s, hsd, hs⟩
  · exact le_csInf ⟨_, s, hsd, hs⟩ (fun κ ⟨t, ht, htk⟩ => htk ▸ hinf t ht)

abbrev K := ℕ → Bool
abbrev CX := C(K, ℝ)

theorem saturated : IsStronglyReflexiveSaturated CX := by
  intro Y hY
  by_cases hbot : Y = ⊥
  · subst hbot
    exact ⟨⊥, le_rfl, Submodule.closed_of_finiteDimensional _, reflexive_of_fd _, rfl⟩
  · obtain ⟨y, hyY, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    refine ⟨ℝ ∙ y, (Submodule.span_singleton_le_iff_mem _ _).mpr hyY,
      Submodule.closed_of_finiteDimensional _, reflexive_of_fd _, ?_⟩
    have : Nontrivial Y := Submodule.nontrivial_iff_ne_bot.mpr hbot
    have : Nontrivial (ℝ ∙ y) := Submodule.nontrivial_iff_ne_bot.mpr
      (by rw [Ne, Submodule.span_singleton_eq_bot]; exact hy0)
    rw [dens_eq, dens_eq]

noncomputable def chi (t : K) (N : ℕ) : CX :=
  ⟨fun x => if ∀ i : Fin N, x i = t i then (1:ℝ) else 0,
    (continuous_of_discreteTopology (f := fun y : Fin N → Bool =>
      if ∀ i : Fin N, y i = t i then (1:ℝ) else 0)).comp
      (continuous_pi fun i => continuous_apply (i : ℕ))⟩

theorem chi_apply (t : K) (N : ℕ) (x : K) :
    chi t N x = if ∀ i : Fin N, x i = t i then (1:ℝ) else 0 := rfl

theorem disj_sum {J : Type} (φ : StrongDual ℝ CX) (s : Finset J) (h : J → CX)
    (h01 : ∀ j x, h j x = 0 ∨ h j x = 1)
    (hd : ∀ x, ∀ j ∈ s, ∀ j' ∈ s, j ≠ j' → h j x = 0 ∨ h j' x = 0) :
    ∑ j ∈ s, |φ (h j)| ≤ ‖φ‖ := by
  let c : J → ℝ := fun j => if 0 ≤ φ (h j) then 1 else -1
  have hc : ∀ j, c j * φ (h j) = |φ (h j)| := by
    intro j; simp only [c]; split_ifs with h1
    · rw [abs_of_nonneg h1]; ring
    · rw [abs_of_neg (lt_of_not_ge h1)]; ring
  have hc1 : ∀ j, |c j| = 1 := by intro j; simp only [c]; split_ifs <;> simp
  let g : CX := ∑ j ∈ s, c j • h j
  have hg : ‖g‖ ≤ 1 := by
    rw [ContinuousMap.norm_le _ zero_le_one]
    intro x
    have hgx : g x = ∑ j ∈ s, c j * h j x := by
      simp only [g, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul,
        Pi.smul_apply, smul_eq_mul]
    rw [hgx]
    by_cases hex : ∃ j ∈ s, h j x ≠ 0
    · obtain ⟨j0, hj0, hne⟩ := hex
      rw [Finset.sum_eq_single j0]
      · have : h j0 x = 1 := (h01 j0 x).resolve_left hne
        rw [this, mul_one, Real.norm_eq_abs, hc1]
      · intro j hj hjne
        rcases hd x j hj j0 hj0 hjne with h' | h'
        · rw [h', mul_zero]
        · exact absurd h' hne
      · intro h'; exact absurd hj0 h'
    · push Not at hex
      rw [Finset.sum_eq_zero (fun j hj => by rw [hex j hj, mul_zero])]
      simp
  calc ∑ j ∈ s, |φ (h j)| = φ g := by
        simp only [g, map_sum, map_smul, smul_eq_mul, hc]
    _ ≤ |φ g| := le_abs_self _
    _ ≤ ‖φ‖ * ‖g‖ := φ.le_opNorm g
    _ ≤ ‖φ‖ * 1 := by gcongr
    _ = ‖φ‖ := mul_one _

theorem chi01 (t : K) (N : ℕ) (x : K) : chi t N x = 0 ∨ chi t N x = 1 := by
  rw [chi_apply]; split_ifs <;> simp

theorem chi_succ (t : K) (N : ℕ) (x : K) (h : chi t (N+1) x = 1) : chi t N x = 1 := by
  rw [chi_apply] at h ⊢
  split_ifs at h with h1
  · rw [if_pos]; intro i; exact h1 ⟨i, by omega⟩
  · simp at h

theorem tend (φ : StrongDual ℝ CX) (t : K) :
    ∃ L, Tendsto (fun N => φ (chi t N)) atTop (𝓝 L) := by
  let d : ℕ → CX := fun n => chi t n - chi t (n+1)
  have hd01 : ∀ n x, d n x = 0 ∨ d n x = 1 := by
    intro n x
    simp only [d, ContinuousMap.sub_apply]
    rcases chi01 t (n+1) x with h | h
    · rw [h]; rcases chi01 t n x with h' | h' <;> simp [h']
    · rw [h, chi_succ t n x h]; simp
  have hdd : ∀ x n m, n < m → d n x = 0 ∨ d m x = 0 := by
    intro x n m hnm
    simp only [d, ContinuousMap.sub_apply]
    rcases chi01 t m x with h | h
    · right; rw [h]; rcases chi01 t (m+1) x with h' | h'
      · rw [h']; simp
      · rw [chi_succ t m x h'] at h; simp at h
    · left
      have hm : ∀ k, k ≤ m → chi t k x = 1 := by
        intro k hk
        rw [chi_apply] at h ⊢
        split_ifs at h with h1
        · rw [if_pos]; intro i; exact h1 ⟨i, by omega⟩
        · simp at h
      rw [hm n hnm.le, hm (n+1) hnm]; simp
  have hb : ∀ M, ∑ n ∈ Finset.range M, |φ (d n)| ≤ ‖φ‖ := by
    intro M
    apply disj_sum φ (Finset.range M) d hd01
    intro x j _ j' _ hjj
    rcases lt_or_gt_of_ne hjj with h | h
    · exact hdd x j j' h
    · exact (hdd x j' j h).symm
  have hsum : Summable (fun n => φ (d n)) :=
    Summable.of_abs (summable_of_sum_range_le (fun n => abs_nonneg _) hb)
  refine ⟨φ (chi t 0) - ∑' n, φ (d n), ?_⟩
  have h1 := (hsum.hasSum.tendsto_sum_nat).const_sub (φ (chi t 0))
  refine h1.congr (fun N => ?_)
  have : ∑ i ∈ Finset.range N, φ (d i) = φ (chi t 0) - φ (chi t N) := by
    simp only [d, map_sub]
    exact Finset.sum_range_sub' (fun i => φ (chi t i)) N
  rw [this]; ring

noncomputable def atom (t : K) (φ : StrongDual ℝ CX) : ℝ :=
  limUnder atTop (fun N => φ (chi t N))

theorem tendsto_atom (t : K) (φ : StrongDual ℝ CX) :
    Tendsto (fun N => φ (chi t N)) atTop (𝓝 (atom t φ)) :=
  tendsto_nhds_limUnder (tend φ t)

theorem atom_add (t : K) (φ ψ : StrongDual ℝ CX) : atom t (φ + ψ) = atom t φ + atom t ψ :=
  tendsto_nhds_unique (tendsto_atom t (φ + ψ)) ((tendsto_atom t φ).add (tendsto_atom t ψ))

theorem atom_smul (t : K) (c : ℝ) (φ : StrongDual ℝ CX) : atom t (c • φ) = c * atom t φ :=
  tendsto_nhds_unique (tendsto_atom t (c • φ)) ((tendsto_atom t φ).const_mul c)

theorem atom_sum_le {Γ : Type} (ι : Γ → K) (hι : Function.Injective ι)
    (φ : StrongDual ℝ CX) (S : Finset Γ) : ∑ t ∈ S, |atom (ι t) φ| ≤ ‖φ‖ := by
  have hlim : Tendsto (fun N => ∑ t ∈ S, |φ (chi (ι t) N)|) atTop
      (𝓝 (∑ t ∈ S, |atom (ι t) φ|)) :=
    tendsto_finsetSum _ (fun t _ => (tendsto_atom (ι t) φ).abs)
  refine le_of_tendsto hlim ?_
  have hev : ∀ᶠ N in atTop, ∀ t ∈ S, ∀ t' ∈ S, t ≠ t' →
      ∀ x : K, chi (ι t) N x = 0 ∨ chi (ι t') N x = 0 := by
    rw [eventually_all_finset]; intro t _
    rw [eventually_all_finset]; intro t' _
    by_cases htt : t = t'
    · exact Eventually.of_forall (fun _ h => absurd htt h)
    · have hne : ι t ≠ ι t' := fun h => htt (hι h)
      obtain ⟨i, hi⟩ : ∃ i, ι t i ≠ ι t' i := by
        by_contra hc; push Not at hc; exact hne (funext hc)
      rw [eventually_atTop]
      refine ⟨i+1, fun N hN _ x => ?_⟩
      rw [chi_apply, chi_apply]
      by_cases h1 : ∀ j : Fin N, x j = ι t j
      · right; rw [if_neg]; intro h2
        exact hi ((h1 ⟨i, by omega⟩).symm.trans (h2 ⟨i, by omega⟩))
      · left; rw [if_neg h1]
  filter_upwards [hev] with N hN
  exact disj_sum φ S (fun t => chi (ι t) N) (fun t x => chi01 _ _ _)
    (fun x t ht t' ht' h => hN t ht t' ht' h x)

section generic
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {Γ : Type}
  (a : Γ → StrongDual ℝ Y → ℝ)
  (hadd : ∀ t φ ψ, a t (φ + ψ) = a t φ + a t ψ)
  (hsmul : ∀ t (c : ℝ) φ, a t (c • φ) = c * a t φ)
  (hS : ∀ φ (S : Finset Γ), ∑ t ∈ S, |a t φ| ≤ ‖φ‖)

include hS in
theorem g_summable (φ : StrongDual ℝ Y) : Summable (fun t => |a t φ|) :=
  summable_of_sum_le (fun t => abs_nonneg _) (hS φ)

include hS in
theorem g_tsum_le (φ : StrongDual ℝ Y) : ∑' t, |a t φ| ≤ ‖φ‖ :=
  Real.tsum_le_of_sum_le (fun t => abs_nonneg _) (hS φ)

theorem g_term_bound (f : lp (fun _ : Γ => ℝ) ⊤) (φ : StrongDual ℝ Y) (t : Γ) :
    ‖f t * a t φ‖ ≤ ‖f‖ * |a t φ| := by
  rw [Real.norm_eq_abs, abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have := lp.norm_apply_le_norm ENNReal.top_ne_zero f t
  rwa [Real.norm_eq_abs] at this

include hS in
theorem g_term_summable (f : lp (fun _ : Γ => ℝ) ⊤) (φ : StrongDual ℝ Y) :
    Summable (fun t => f t * a t φ) :=
  Summable.of_norm_bounded ((g_summable a hS φ).mul_left ‖f‖) (g_term_bound a f φ)

include hS in
theorem g_bound (f : lp (fun _ : Γ => ℝ) ⊤) (φ : StrongDual ℝ Y) :
    ‖(∑' t, f t * a t φ : ℝ)‖ ≤ ‖f‖ * ‖φ‖ := by
  rw [Real.norm_eq_abs]
  have hs := g_term_summable a hS f φ
  calc |∑' t, f t * a t φ| ≤ ∑' t, ‖f t * a t φ‖ := by
        rw [← Real.norm_eq_abs]; exact norm_tsum_le_tsum_norm hs.norm
    _ ≤ ∑' t, ‖f‖ * |a t φ| :=
        Summable.tsum_le_tsum (g_term_bound a f φ) hs.norm
          ((g_summable a hS φ).mul_left ‖f‖)
    _ = ‖f‖ * ∑' t, |a t φ| := tsum_mul_left
    _ ≤ ‖f‖ * ‖φ‖ := mul_le_mul_of_nonneg_left (g_tsum_le a hS φ) (norm_nonneg _)

include hadd hsmul hS in
noncomputable def gTf (f : lp (fun _ : Γ => ℝ) ⊤) : StrongDual ℝ (StrongDual ℝ Y) :=
  LinearMap.mkContinuous
    { toFun := fun φ => ∑' t, f t * a t φ
      map_add' := fun φ ψ => by
        simp only [hadd, mul_add]
        exact (g_term_summable a hS f φ).tsum_add (g_term_summable a hS f ψ)
      map_smul' := fun c φ => by
        simp only [hsmul, RingHom.id_apply, smul_eq_mul]
        rw [← tsum_mul_left]; congr 1; ext t; ring }
    ‖f‖ (fun φ => g_bound a hS f φ)

include hadd hsmul hS in
theorem gTf_apply (f : lp (fun _ : Γ => ℝ) ⊤) (φ : StrongDual ℝ Y) :
    gTf a hadd hsmul hS f φ = ∑' t, f t * a t φ := rfl

include hadd hsmul hS in
noncomputable def gT : lp (fun _ : Γ => ℝ) ⊤ →L[ℝ] StrongDual ℝ (StrongDual ℝ Y) :=
  LinearMap.mkContinuous
    { toFun := gTf a hadd hsmul hS
      map_add' := fun f g => by
        ext φ
        change gTf a hadd hsmul hS (f + g) φ = gTf a hadd hsmul hS f φ + gTf a hadd hsmul hS g φ
        rw [gTf_apply, gTf_apply, gTf_apply]
        simp only [lp.coeFn_add, Pi.add_apply, add_mul]
        exact (g_term_summable a hS f φ).tsum_add (g_term_summable a hS g φ)
      map_smul' := fun c f => by
        ext φ
        change gTf a hadd hsmul hS (c • f) φ = c * gTf a hadd hsmul hS f φ
        rw [gTf_apply, gTf_apply]
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc]
        exact tsum_mul_left }
    1 (fun f => by
      rw [one_mul]
      change ‖gTf a hadd hsmul hS f‖ ≤ ‖f‖
      exact LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _)

include hadd hsmul hS in
theorem gT_apply (f : lp (fun _ : Γ => ℝ) ⊤) : gT a hadd hsmul hS f = gTf a hadd hsmul hS f := rfl

include hadd hsmul hS in
open Classical in
theorem g_embeds (e : Γ → StrongDual ℝ Y) (he : ∀ s, ‖e s‖ ≤ 1)
    (hae : ∀ t s, a t (e s) = if t = s then 1 else 0) :
    IsomorphicallyEmbeds (lp (fun _ : Γ => ℝ) ⊤) (StrongDual ℝ (StrongDual ℝ Y)) := by
  refine ⟨gT a hadd hsmul hS, 1, one_pos, fun f => ?_⟩
  rw [one_mul]
  refine lp.norm_le_of_forall_le (C := ‖gT a hadd hsmul hS f‖) (ContinuousLinearMap.opNorm_nonneg _) ?_
  intro s
  have hv : gT a hadd hsmul hS f (e s) = f s := by
    rw [gT_apply, gTf_apply]
    simp only [hae, mul_ite, mul_one, mul_zero]
    rw [tsum_eq_single s]
    · simp
    · intro b hb; rw [if_neg hb]
  calc ‖f s‖ = ‖gT a hadd hsmul hS f (e s)‖ := by rw [hv]
    _ ≤ ‖gT a hadd hsmul hS f‖ * ‖e s‖ := (gT a hadd hsmul hS f).le_opNorm _
    _ ≤ ‖gT a hadd hsmul hS f‖ * 1 := by gcongr; exact he s
    _ = ‖gT a hadd hsmul hS f‖ := mul_one _

end generic

open Classical in
theorem atom_eval (t x : K) :
    atom t (ContinuousMap.evalCLM ℝ x) = if x = t then 1 else 0 := by
  apply tendsto_nhds_unique (tendsto_atom t _)
  split_ifs with h
  · subst h
    refine tendsto_const_nhds.congr (fun N => ?_)
    simp [ContinuousMap.evalCLM_apply, chi_apply]
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ t i := by
      by_contra hc; push Not at hc; exact h (funext hc)
    refine tendsto_const_nhds.congr' ?_
    rw [EventuallyEq, eventually_atTop]
    refine ⟨i+1, fun N hN => ?_⟩
    rw [ContinuousMap.evalCLM_apply, chi_apply, if_neg]
    intro h2; exact hi (h2 ⟨i, by omega⟩)

theorem eval_norm (x : K) : ‖(ContinuousMap.evalCLM ℝ x : StrongDual ℝ CX)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun g => by rw [one_mul, ContinuousMap.evalCLM_apply]; exact g.norm_coe_le_norm x)

open Classical in
theorem atom_eval' {Γ : Type} (ι : Γ → K) (hι : Function.Injective ι) (t s : Γ) :
    atom (ι t) (ContinuousMap.evalCLM ℝ (ι s)) = if t = s then 1 else 0 := by
  rw [atom_eval, hι.eq_iff]
  by_cases h : t = s
  · simp [h]
  · rw [if_neg (Ne.symm h), if_neg h]

theorem exists_inj : ∃ ι : Omega1 → K, Function.Injective ι := by
  have h : Cardinal.mk Omega1 ≤ Cardinal.mk K := by
    rw [Cardinal.mk_out]
    have : Cardinal.mk K = 𝔠 := by
      simp [K, Cardinal.two_power_aleph0]
    rw [this]; exact Cardinal.aleph_one_le_continuum
  obtain ⟨e⟩ := Cardinal.le_def _ _ |>.mp h
  exact ⟨e, e.injective⟩

end OMA.P117527

theorem OMA.solution : type_of% @OMA.S_mo_117527.main := by
  obtain ⟨ι, hι⟩ := OMA.P117527.exists_inj
  exact ⟨OMA.P117527.CX, inferInstance, inferInstance, inferInstance, OMA.P117527.saturated,
    Or.inl (OMA.P117527.g_embeds (fun t φ => OMA.P117527.atom (ι t) φ)
      (fun t φ ψ => OMA.P117527.atom_add _ φ ψ) (fun t c φ => OMA.P117527.atom_smul _ c φ)
      (fun φ S => OMA.P117527.atom_sum_le ι hι φ S)
      (fun s => ContinuousMap.evalCLM ℝ (ι s)) (fun s => OMA.P117527.eval_norm (ι s))
      (OMA.P117527.atom_eval' ι hι))⟩

