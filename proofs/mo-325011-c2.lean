import OMAStatements.S_mo_325011_c2
import Mathlib

namespace W4fMo325011

open OMA.S_mo_325011_c2

variable {𝕜 H : Type} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Square-summable coefficient sequences. -/
abbrev L2 (𝕜 : Type) [RCLike 𝕜] := lp (fun _ : ℕ => 𝕜) 2

theorem nsq (c : L2 𝕜) : ‖c‖ ^ 2 = ∑' i, ‖c i‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) c
  simpa using h

theorem mem2 {c : ℕ → 𝕜} (h : Summable fun i => ‖c i‖ ^ 2) : Memℓp c 2 :=
  memℓp_gen (by simpa using h)

/-- The analysis operator. -/
theorem analysis {ζ : ℕ → H} {B : ℝ} (h : Upper 𝕜 ζ B) :
    ∃ Z : H →L[𝕜] L2 𝕜, ∀ x i, (Z x) i = inner 𝕜 (ζ i) x := by
  let Z : H →ₗ[𝕜] L2 𝕜 :=
    { toFun := fun x => ⟨fun i => inner 𝕜 (ζ i) x, mem2 (h x).1⟩
      map_add' := fun x y => by ext i; exact inner_add_right _ _ _
      map_smul' := fun a x => by ext i; simp [inner_smul_right] }
  refine ⟨Z.mkContinuous (Real.sqrt (max B 0)) fun x => ?_, fun x i => rfl⟩
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (le_max_right _ _), nsq]
  exact (h x).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

theorem synth {ζ : ℕ → H} {Z : H →L[𝕜] L2 𝕜} (hZ : ∀ x i, (Z x) i = inner 𝕜 (ζ i) x) (c : L2 𝕜) :
    HasSum (fun i => c i • ζ i) (ContinuousLinearMap.adjoint Z c) := by
  have h := (lp.hasSum_single (by norm_num) c).mapL (ContinuousLinearMap.adjoint Z)
  convert h using 2 with i
  refine ext_inner_left 𝕜 fun v => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, lp.inner_single_right, hZ, inner_smul_right]
  simp [RCLike.inner_apply]

theorem dual_frame {ζ : ℕ → H} {Z : H →L[𝕜] L2 𝕜} (hZ : ∀ x i, (Z x) i = inner 𝕜 (ζ i) x)
    {A : ℝ} (hA : 0 < A) (h : ∀ x : H, A * ‖x‖ ^ 2 ≤ ∑' i, ‖inner 𝕜 (ζ i) x‖ ^ 2) :
    ∃ η, IsDual 𝕜 ζ η ∧ ∀ (x : H) (c : ℕ → 𝕜), Summable (fun i => ‖c i‖ ^ 2) →
      HasSum (fun i => c i • ζ i) x → ∑' i, ‖inner 𝕜 (η i) x‖ ^ 2 ≤ ∑' i, ‖c i‖ ^ 2 := by
  set T := ContinuousLinearMap.adjoint Z with hT
  have hu : IsUnit (T ∘L Z) := by
    refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map _ (c := ⟨A, hA.le⟩) hA fun x => ?_
    rw [ContinuousLinearMap.comp_apply, hT, ContinuousLinearMap.adjoint_inner_left,
      inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, nsq]
    simp_rw [hZ]
    have := h x
    change ‖x‖ ^ 2 * A ≤ _
    linarith
  obtain ⟨u, hu⟩ := hu
  set R : H →L[𝕜] H := ↑u⁻¹ with hR
  have hSR : ∀ x, T (Z (R x)) = x := by
    intro x
    have : (u : H →L[𝕜] H) * R = 1 := u.mul_inv
    rw [hu] at this
    exact congrArg (fun f : H →L[𝕜] H => f x) this
  have hsa : ∀ x y, inner 𝕜 (R y) x = inner 𝕜 y (R x) := by
    intro x y
    conv_lhs => rw [← hSR x]
    conv_rhs => rw [← hSR y]
    rw [hT, ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left]
  have hco : ∀ x i, inner 𝕜 (R (ζ i)) x = (Z (R x)) i := by
    intro x i
    rw [hsa, hZ]
  refine ⟨fun i => R (ζ i), ⟨⟨‖Z ∘L R‖ ^ 2, fun x => ?_⟩, fun x => ?_⟩, fun x c hc hx => ?_⟩
  · simp_rw [hco]
    constructor
    · have := (lp.memℓp (Z (R x))).summable (by norm_num)
      simpa using this
    · rw [← nsq, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((Z ∘L R).le_opNorm x) 2
  · simp_rw [hco]
    have := synth hZ (Z (R x))
    rwa [← hT, hSR] at this
  · simp_rw [hco]
    let c' : L2 𝕜 := ⟨c, mem2 hc⟩
    have h1 : T c' = x := (synth hZ c').unique hx
    have h2 : inner 𝕜 (Z (R x)) (c' - Z (R x)) = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_right, map_sub, ← hT, h1, hSR, sub_self,
        inner_zero_right]
    have h3 := norm_add_sq (𝕜 := 𝕜) (Z (R x)) (c' - Z (R x))
    rw [h2, add_sub_cancel] at h3
    have h4 : ‖Z (R x)‖ ^ 2 ≤ ‖c'‖ ^ 2 := by
      rw [h3]; simp
    rwa [nsq, nsq] at h4

theorem frame_of_dual {ζ η : ℕ → H} {B : ℝ} (hB : Upper 𝕜 ζ B) (h : IsDual 𝕜 ζ η) :
    IsFrame 𝕜 ζ := by
  refine ⟨⟨B, hB⟩, ?_⟩
  obtain ⟨Z, hZ⟩ := analysis hB
  obtain ⟨⟨B', hB'⟩, hd⟩ := h
  obtain ⟨E, hE⟩ := analysis hB'
  have hx : ∀ x, ContinuousLinearMap.adjoint Z (E x) = x := by
    intro x
    have := synth hZ (E x)
    simp_rw [hE] at this
    exact this.unique (hd x)
  have hb : ∀ x, ‖x‖ ≤ (‖E‖ + 1) * ‖Z x‖ := by
    intro x
    rcases eq_or_ne x 0 with rfl | h0
    · simp
    have hp : 0 < ‖x‖ := norm_pos_iff.mpr h0
    have h1 : ‖x‖ ^ 2 ≤ ‖E x‖ * ‖Z x‖ := by
      have h2 : inner 𝕜 (ContinuousLinearMap.adjoint Z (E x)) x = inner 𝕜 (E x) (Z x) :=
        ContinuousLinearMap.adjoint_inner_left _ _ _
      rw [hx] at h2
      have h3 := norm_inner_le_norm (𝕜 := 𝕜) (E x) (Z x)
      rw [← h2, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at h3
      exact h3
    have h4 := E.le_opNorm x
    have h5 : ‖x‖ * ‖x‖ ≤ ‖x‖ * (‖E‖ * ‖Z x‖) := by
      nlinarith [mul_le_mul_of_nonneg_right h4 (norm_nonneg (Z x))]
    have h6 := le_of_mul_le_mul_left h5 hp
    nlinarith [norm_nonneg (Z x)]
  refine ⟨((‖E‖ + 1) ^ 2)⁻¹, by positivity, fun x => ?_⟩
  simp_rw [← hZ]
  rw [← nsq, inv_mul_le_iff₀ (by positivity), ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hb x) 2

end W4fMo325011

open W4fMo325011 OMA.S_mo_325011_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_325011_c2.main := by
  intro 𝕜 H _ _ _ _ ζ B h0B hB
  obtain ⟨Z, hZ⟩ := analysis hB
  have hmin : IsFrame 𝕜 ζ → _ := fun ⟨_, A, hA, h⟩ => dual_frame hZ hA h
  refine ⟨⟨fun h => ?_, fun ⟨η, h⟩ => frame_of_dual hB h⟩, hmin, ?_⟩
  · obtain ⟨η, h, -⟩ := hmin h
    exact ⟨η, h⟩
  · intro η hη x e he
    have hs := synth hZ ⟨e, mem2 he⟩
    set t := ContinuousLinearMap.adjoint Z ⟨e, mem2 he⟩ with ht
    refine ⟨x + t, ?_, ?_⟩
    · simp_rw [add_smul]
      exact (hη.2 x).add hs
    · rw [add_sub_cancel_left]
      rcases eq_or_ne t 0 with h0 | h0
      · rw [h0, norm_zero, zero_pow two_ne_zero]
        exact mul_nonneg h0B (tsum_nonneg fun i => by positivity)
      · have hp : 0 < ‖t‖ ^ 2 := by positivity
        have h1 : ‖t‖ ^ 2 ≤ ‖(⟨e, mem2 he⟩ : lp (fun _ : ℕ => 𝕜) 2)‖ * ‖Z t‖ := by
          have h2 := ContinuousLinearMap.adjoint_inner_left Z t ⟨e, mem2 he⟩
          rw [← ht] at h2
          have h3 := norm_inner_le_norm (𝕜 := 𝕜) (⟨e, mem2 he⟩ : lp (fun _ : ℕ => 𝕜) 2) (Z t)
          rw [← h2, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at h3
          exact h3
        have h4 : ‖Z t‖ ^ 2 ≤ B * ‖t‖ ^ 2 := by
          rw [nsq]; simp_rw [hZ]; exact (hB t).2
        have h5 := nsq (𝕜 := 𝕜) ⟨e, mem2 he⟩
        change _ = ∑' i, ‖e i‖ ^ 2 at h5
        rw [← h5]
        have h6 := pow_le_pow_left₀ hp.le h1 2
        rw [mul_pow] at h6
        refine le_of_mul_le_mul_right ?_ hp
        nlinarith [mul_le_mul_of_nonneg_left h4
          (sq_nonneg ‖(⟨e, mem2 he⟩ : lp (fun _ : ℕ => 𝕜) 2)‖)]
