import OMAStatements.S_mo_242103
import Mathlib

namespace OMA.W284

open Filter Set
open scoped Topology

theorem killer {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : X →L[ℂ] X) (φ : X →L[ℂ] ℂ)
    (hq : Tendsto (fun n : ℕ => ‖φ.comp (T ^ n)‖ ^ (1 / (n : ℝ))) atTop (𝓝 0))
    (μ : ℂ) (hμ : μ ≠ 0) (v : X) (hv : Module.End.HasEigenvector T.toLinearMap μ v) : φ v = 0 := by
  by_contra hne
  have hTv : T v = μ • v := hv.apply_eq_smul
  have hpow : ∀ n : ℕ, (T ^ n) v = μ ^ n • v := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ContinuousLinearMap.mul_apply, hTv, map_smul, ih, smul_smul, ← pow_succ']
  have hvn : v ≠ 0 := hv.2
  have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hvn
  set c := ‖φ v‖ / ‖v‖ with hcdef
  have hc : 0 < c := div_pos (norm_pos_iff.mpr hne) hvp
  have hlow : ∀ n : ℕ, n ≠ 0 → ‖μ‖ * c ^ (1 / (n : ℝ)) ≤ ‖φ.comp (T ^ n)‖ ^ (1 / (n : ℝ)) := by
    intro n hn
    have h1 : ‖μ‖ ^ n * c ≤ ‖φ.comp (T ^ n)‖ := by
      have := (φ.comp (T ^ n)).le_opNorm v
      rw [ContinuousLinearMap.comp_apply, hpow, map_smul, smul_eq_mul, norm_mul, norm_pow] at this
      rw [hcdef, ← mul_div_assoc, div_le_iff₀ hvp]
      exact this
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
    rwa [Real.mul_rpow (by positivity) hc.le, one_div, Real.pow_rpow_inv_natCast (norm_nonneg _) hn,
      ← one_div] at h2
  have hlim1 : Tendsto (fun n : ℕ => ‖μ‖ * c ^ (1 / (n : ℝ))) atTop (𝓝 (‖μ‖ * 1)) := by
    apply Tendsto.const_mul
    have := (Real.continuousAt_const_rpow (b := 0) hc.ne').tendsto.comp
      tendsto_one_div_atTop_nhds_zero_nat
    simpa [Function.comp_def] using this
  have := le_of_tendsto_of_tendsto hlim1 hq
    (eventually_atTop.mpr ⟨1, fun n hn => hlow n (by omega)⟩)
  rw [mul_one] at this
  exact hμ (norm_le_zero_iff.mp this)

end OMA.W284

open Filter Set in
open scoped Topology in
theorem OMA.solution : type_of% @OMA.S_mo_242103.main := by
  intro X _ _ _ T _ hfr _ _ hinf _ _ _ _ hU
  rintro ⟨φ, hφ, hq⟩
  set S := spectrum ℂ T with hSdef
  have hScl : IsClosed S := (spectrum.isCompact T).isClosed
  have hF : (frontier S).Infinite := by
    by_cases hint : interior S = ∅
    · have : frontier S = S := by rw [frontier, hScl.closure_eq, hint, Set.sdiff_empty]
      rw [this]; exact hinf
    · obtain ⟨p, hp⟩ := Set.nonempty_iff_ne_empty.mpr hint
      set B := ‖T‖ * ‖(1 : X →L[ℂ] X)‖ with hBdef
      have hB0 : 0 ≤ B := by positivity
      have hB : ∀ z ∈ S, ‖z‖ ≤ B := fun z hz => by
        simpa using spectrum.subset_closedBall_norm_mul T hz
      have key : ∀ n : ℕ, ∃ t : ℝ, t ≠ 0 ∧
          p + (t : ℂ) * (1 + (n : ℂ) * Complex.I) ∈ frontier S := by
        intro n
        set w : ℂ := 1 + (n : ℂ) * Complex.I with hw
        let g : ℝ → ℂ := fun t => p + (t : ℂ) * w
        have hg : Continuous g := by fun_prop
        have hne : (frontier (g ⁻¹' S)).Nonempty := by
          rw [nonempty_frontier_iff]
          refine ⟨⟨0, by simp [g, interior_subset hp]⟩, ?_⟩
          intro hall
          have hw1 : 1 ≤ ‖w‖ := by
            have := Complex.abs_re_le_norm w
            simpa [w] using this
          set T0 : ℝ := B + ‖p‖ + 1 with hT0
          have ht : T0 ∈ g ⁻¹' S := by rw [hall]; trivial
          have h1 := hB _ ht
          have h2 : ‖(T0 : ℂ) * w‖ ≤ ‖g T0‖ + ‖p‖ := by
            have : (T0 : ℂ) * w = g T0 - p := by simp [g]
            rw [this]; exact norm_sub_le _ _
          have h3 : T0 ≤ ‖(T0 : ℂ) * w‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
            nlinarith [show (0:ℝ) < T0 by positivity]
          linarith
        obtain ⟨t, ht⟩ := hne
        have ht' := hg.frontier_preimage_subset S ht
        refine ⟨t, ?_, ht'⟩
        rintro rfl
        simp only [Set.mem_preimage, g, Complex.ofReal_zero, zero_mul, add_zero] at ht'
        exact ht'.2 hp
      choose t ht0 htF using key
      refine Set.infinite_of_injective_forall_mem
        (f := fun n : ℕ => p + (t n : ℂ) * (1 + (n : ℂ) * Complex.I)) ?_ htF
      intro a b hab
      have h := add_left_cancel hab
      have hre := congrArg Complex.re h
      have him := congrArg Complex.im h
      simp at hre him
      rw [hre] at him
      have := mul_left_cancel₀ (ht0 b) him
      exact_mod_cast this
  have hF' : (frontier S \ {0}).Infinite := hF.sdiff (Set.finite_singleton 0)
  let e := hF'.natEmbedding
  have hev : ∀ n, ∃ v, Module.End.HasEigenvector T.toLinearMap ((e n : ℂ)) v :=
    fun n => (hfr _ (e n).2.1).exists_hasEigenvector
  choose v hv using hev
  have hli : LinearIndependent ℂ v :=
    Module.End.eigenvectors_linearIndependent' T.toLinearMap (fun n => ((e n : ℂ)))
      (fun a b h => e.injective (Subtype.ext h)) v hv
  have hdense := hU v hli (fun n => ⟨_, hv n⟩)
  have hzero : ∀ n, φ (v n) = 0 := fun n =>
    OMA.W284.killer T φ hq _ (e n).2.2 (v n) (hv n)
  apply hφ
  have hle : (Submodule.span ℂ (range v)).topologicalClosure ≤ LinearMap.ker (φ : X →ₗ[ℂ] ℂ) := by
    apply Submodule.topologicalClosure_minimal
    · rw [Submodule.span_le]
      rintro _ ⟨n, rfl⟩
      exact hzero n
    · exact φ.isClosed_ker
  ext x
  have hx : x ∈ (Submodule.span ℂ (range v)).topologicalClosure := by rw [hdense]; trivial
  simpa using hle hx
