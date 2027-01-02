import OMAStatements.S_mo_198269_c2
import Mathlib

open OMA.S_mo_198269_c2

/-!
# Proof of MathOverflow 198269 (complete edition)

Credit: @pankajarm; question asked on MathOverflow by Ali Taghavi (comment by Transcendental;
answer by Peter Michor); parent statement statements/mo-198269.lean by @xor2k (pull request 94600);
parent proof proofs/mo-198269.lean by @xor2k (pull request 94620).

We prove all three conjuncts of `OMA.S_mo_198269_c2.main`:
1. Mutual Banach-space isomorphism of kernels `ker φ ≃L[𝕜] ker ψ` (adapting proofs/mo-198269.lean).
2. Local compactness and Hausdorff separation of the punctured weak-* unit ball `BaseSpace 𝕜 X`,
   proved via the Banach-Alaoglu theorem (`WeakDual.isCompact_closedBall`) and openness of the
   complement of `{0}` in the compact Hausdorff weak-* unit ball.
3. Complete Banach bundle structure on `Bundle.TotalSpace (KernelFiber φ₀) KernelFiber` with the
   subspace topology `totalSpaceTop 𝕜 X φ₀` inherited from `BaseSpace 𝕜 X × X`:
   - Joint continuity of `(φ, v) ↦ φ v` on `BaseSpace 𝕜 X × X` from the unit-ball bound `‖φ‖ ≤ 1`.
   - Explicit weak-* open local linear trivializations on `U_x = {φ ∈ Y | φ x ≠ 0}` following
     Peter Michor's formula `(φ, y) ↦ (φ, e₁ (y - (φ₁ x)⁻¹ • (φ₁ y) • x))` with inverse
     `(φ, z) ↦ (φ, e₁.symm z - (φ x)⁻¹ • (φ (e₁.symm z)) • x)`, yielding a `FiberBundle` whose
     trivializations are all fiberwise `𝕜`-linear (`e.IsLinear 𝕜`) with jointly continuous
     transition maps.
   - All Fell Banach bundle axioms (continuous open surjective projection, continuous fiberwise
     norm, continuous fiberwise addition and scalar multiplication).
-/

namespace OMA.P198269_c2

theorem part1 :
    ∀ {𝕜 : Type} [RCLike 𝕜] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
      (φ ψ : X →L[𝕜] 𝕜), φ ≠ 0 → ‖φ‖ ≤ 1 → ψ ≠ 0 → ‖ψ‖ ≤ 1 →
      Nonempty (LinearMap.ker (φ : X →ₗ[𝕜] 𝕜) ≃L[𝕜] LinearMap.ker (ψ : X →ₗ[𝕜] 𝕜)) := by
  intro 𝕜 _ X _ _ _ φ ψ hφ _ hψ _
  obtain ⟨a, ha⟩ := DFunLike.ne_iff.1 hφ
  obtain ⟨b, hb⟩ := DFunLike.ne_iff.1 hψ
  obtain ⟨v, hφv, hψv⟩ : ∃ v, φ v ≠ 0 ∧ ψ v ≠ 0 := by
    by_cases h1 : ψ a = 0
    · by_cases h2 : φ b = 0
      · exact ⟨a + b, by simp_all⟩
      · exact ⟨b, h2, by simpa using hb⟩
    · exact ⟨a, by simpa using ha, h1⟩
  have T (φ ψ : X →L[𝕜] 𝕜) (h : ψ v ≠ 0) :
      ∃ T : LinearMap.ker (φ : X →ₗ[𝕜] 𝕜) →L[𝕜] LinearMap.ker (ψ : X →ₗ[𝕜] 𝕜),
        ∀ x, (T x : X) = x - (ψ v)⁻¹ • ψ x • v :=
    ⟨((ContinuousLinearMap.id 𝕜 X - (ψ v)⁻¹ • ψ.smulRight v) ∘L
        (LinearMap.ker (φ : X →ₗ[𝕜] 𝕜)).subtypeL).codRestrict _
        fun x => by simp [mul_left_comm _ (ψ _), h],
      fun x => by simp⟩
  obtain ⟨S, hS⟩ := T φ ψ hψv
  obtain ⟨U, hU⟩ := T ψ φ hφv
  refine ⟨.equivOfInverse S U (fun x => Subtype.ext ?_) fun x => Subtype.ext ?_⟩ <;>
    simp [hU, hS, smul_smul] <;> field_simp <;> simp

section BaseTopology

private lemma continuous_weakDual_eval {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (x : X) :
    Continuous (fun φ : WeakDual 𝕜 X => (WeakDual.toStrongDual φ) x) :=
  WeakDual.eval_continuous x

private lemma t2_weakDual {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    T2Space (WeakDual 𝕜 X) := by
  refine ⟨fun φ ψ hne => ?_⟩
  have hne' : WeakDual.toStrongDual φ ≠ WeakDual.toStrongDual ψ := fun h =>
    hne (WeakDual.toStrongDual.injective h)
  obtain ⟨x, hx⟩ := DFunLike.ne_iff.mp hne'
  obtain ⟨u, v, hu, hv, hφu, hψv, hdisj⟩ := t2_separation hx
  have hcont := continuous_weakDual_eval (𝕜 := 𝕜) (X := X) x
  exact ⟨_, _, hu.preimage hcont, hv.preimage hcont, hφu, hψv, hdisj.preimage _⟩

theorem part2 :
    ∀ {𝕜 : Type} [RCLike 𝕜] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X],
      LocallyCompactSpace (BaseSpace 𝕜 X) ∧ T2Space (BaseSpace 𝕜 X) := by
  intro 𝕜 _ X _ _ _
  have _ : T2Space (WeakDual 𝕜 X) := t2_weakDual
  have hT2 : T2Space (BaseSpace 𝕜 X) := inferInstance
  refine ⟨?_, hT2⟩
  let B : Set (WeakDual 𝕜 X) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 X) 1
  have hBcomp : IsCompact B := WeakDual.isCompact_closedBall (0 : StrongDual 𝕜 X) 1
  have _ : CompactSpace ↥B := isCompact_iff_compactSpace.mp hBcomp
  let U : Set ↥B := {b : ↥B | WeakDual.toStrongDual b.1 ≠ 0}
  have hUopen : IsOpen U := by
    have heq : U = (Subtype.val : ↥B → WeakDual 𝕜 X) ⁻¹' ({0} : Set (WeakDual 𝕜 X))ᶜ := by
      ext b
      simp [U]
    rw [heq]
    exact isClosed_singleton.isOpen_compl.preimage continuous_subtype_val
  have _ : LocallyCompactSpace ↥U := hUopen.locallyCompactSpace
  let e : ↥U ≃ₜ BaseSpace 𝕜 X :=
    { toFun := fun u => ⟨u.1.1, mem_closedBall_zero_iff.mp u.1.2, u.2⟩
      invFun := fun φ => ⟨⟨φ.1, mem_closedBall_zero_iff.mpr φ.2.1⟩, φ.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_induced_rng.mpr
        ((continuous_subtype_val (p := fun φ => φ ∈ B)).comp continuous_subtype_val)
      continuous_invFun := continuous_induced_rng.mpr
        (continuous_induced_rng.mpr continuous_subtype_val) }
  exact e.symm.isClosedEmbedding.locallyCompactSpace

end BaseTopology

section BanachBundle

private lemma continuous_base_eval_fixed {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (x : X) :
    Continuous (fun φ : BaseSpace 𝕜 X => (WeakDual.toStrongDual φ.1) x) :=
  (continuous_weakDual_eval x).comp continuous_subtype_val

private lemma continuous_eval_base {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] :
    Continuous (fun p : BaseSpace 𝕜 X × X => (WeakDual.toStrongDual p.1.1) p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨φ, v⟩
  rw [Metric.continuousAt_iff']
  intro ε hε
  let W₁ : Set (BaseSpace 𝕜 X) :=
    (fun ψ : BaseSpace 𝕜 X => (WeakDual.toStrongDual ψ.1) v) ⁻¹'
      Metric.ball ((WeakDual.toStrongDual φ.1) v) (ε / 2)
  let W₂ : Set X := Metric.ball v (ε / 2)
  have hW₁ : IsOpen W₁ := Metric.isOpen_ball.preimage (continuous_base_eval_fixed v)
  have hW₂ : IsOpen W₂ := Metric.isOpen_ball
  have hmem : (φ, v) ∈ W₁ ×ˢ W₂ :=
    ⟨Metric.mem_ball_self (half_pos hε), Metric.mem_ball_self (half_pos hε)⟩
  filter_upwards [(hW₁.prod hW₂).mem_nhds hmem] with ⟨ψ, w⟩ ⟨hψ, hw⟩
  have h1 : ‖(WeakDual.toStrongDual ψ.1) v - (WeakDual.toStrongDual φ.1) v‖ < ε / 2 := by
    simpa [W₁, Metric.mem_ball, dist_eq_norm] using hψ
  have h2 : ‖w - v‖ < ε / 2 := by
    simpa [W₂, Metric.mem_ball, dist_eq_norm] using hw
  rw [dist_eq_norm]
  have hsplit : (WeakDual.toStrongDual ψ.1) w - (WeakDual.toStrongDual φ.1) v =
      (WeakDual.toStrongDual ψ.1) (w - v) +
        ((WeakDual.toStrongDual ψ.1) v - (WeakDual.toStrongDual φ.1) v) := by
    rw [map_sub]
    ring
  rw [hsplit]
  have hbound : ‖(WeakDual.toStrongDual ψ.1) (w - v)‖ ≤ ‖w - v‖ := by
    have hle := (WeakDual.toStrongDual ψ.1).le_opNorm (w - v)
    have hψ1 : ‖WeakDual.toStrongDual ψ.1‖ ≤ 1 := ψ.2.1
    calc
      ‖(WeakDual.toStrongDual ψ.1) (w - v)‖ ≤ ‖WeakDual.toStrongDual ψ.1‖ * ‖w - v‖ := hle
      _ ≤ 1 * ‖w - v‖ := mul_le_mul_of_nonneg_right hψ1 (norm_nonneg _)
      _ = ‖w - v‖ := one_mul _
  calc
    ‖(WeakDual.toStrongDual ψ.1) (w - v) +
        ((WeakDual.toStrongDual ψ.1) v - (WeakDual.toStrongDual φ.1) v)‖
        ≤ ‖(WeakDual.toStrongDual ψ.1) (w - v)‖ +
          ‖(WeakDual.toStrongDual ψ.1) v - (WeakDual.toStrongDual φ.1) v‖ := norm_add_le _ _
    _ ≤ ‖w - v‖ + ‖(WeakDual.toStrongDual ψ.1) v - (WeakDual.toStrongDual φ.1) v‖ := by linarith
    _ < ε / 2 + ε / 2 := add_lt_add h2 h1
    _ = ε := add_halves ε

private noncomputable def trivChart {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X]
    (φ₀ φ₁ : BaseSpace 𝕜 X) :
    let _ : TopologicalSpace
        (Bundle.TotalSpace (KernelFiber φ₀) (KernelFiber (𝕜 := 𝕜) (X := X))) :=
      totalSpaceTop 𝕜 X φ₀
    Bundle.Trivialization (KernelFiber φ₀)
      (Bundle.TotalSpace.proj :
        Bundle.TotalSpace (KernelFiber φ₀) (KernelFiber (𝕜 := 𝕜) (X := X)) → BaseSpace 𝕜 X) := by
  classical
  let _ : TopologicalSpace
      (Bundle.TotalSpace (KernelFiber φ₀) (KernelFiber (𝕜 := 𝕜) (X := X))) :=
    totalSpaceTop 𝕜 X φ₀
  let x : X := Classical.choose (DFunLike.ne_iff.mp φ₁.2.2)
  have hx : (WeakDual.toStrongDual φ₁.1) x ≠ 0 := by
    simpa [x] using Classical.choose_spec (DFunLike.ne_iff.mp φ₁.2.2)
  let e₁ : KernelFiber φ₁ ≃L[𝕜] KernelFiber φ₀ :=
    Classical.choice (part1 (WeakDual.toStrongDual φ₁.1) (WeakDual.toStrongDual φ₀.1)
      φ₁.2.2 φ₁.2.1 φ₀.2.2 φ₀.2.1)
  let U : Set (BaseSpace 𝕜 X) := {φ : BaseSpace 𝕜 X | (WeakDual.toStrongDual φ.1) x ≠ 0}
  have hUopen : IsOpen U := isOpen_ne.preimage (continuous_base_eval_fixed x)
  let projToKer1 : X →L[𝕜] KernelFiber φ₁ :=
    (ContinuousLinearMap.id 𝕜 X -
        ((WeakDual.toStrongDual φ₁.1) x)⁻¹ • (WeakDual.toStrongDual φ₁.1).smulRight x).codRestrict
      _ (fun v => by
        change (WeakDual.toStrongDual φ₁.1)
          (v - ((WeakDual.toStrongDual φ₁.1) x)⁻¹ • ((WeakDual.toStrongDual φ₁.1) v) • x) = 0
        simp only [map_sub, map_smul, smul_eq_mul]
        field_simp [hx]
        ring)
  let toFun : Bundle.TotalSpace (KernelFiber φ₀) (KernelFiber (𝕜 := 𝕜) (X := X)) →
      BaseSpace 𝕜 X × KernelFiber φ₀ :=
    fun p => (p.1, e₁ (projToKer1 p.2.1))
  let invFun : BaseSpace 𝕜 X × KernelFiber φ₀ →
      Bundle.TotalSpace (KernelFiber φ₀) (KernelFiber (𝕜 := 𝕜) (X := X)) :=
    fun q =>
      if hq : q.1 ∈ U then
        ⟨q.1, ⟨(e₁.symm q.2).1 -
          ((WeakDual.toStrongDual q.1.1) x)⁻¹ • ((WeakDual.toStrongDual q.1.1) (e₁.symm q.2).1) • x,
          by
            have hqx : (WeakDual.toStrongDual q.1.1) x ≠ 0 := hq
            change (WeakDual.toStrongDual q.1.1)
              ((e₁.symm q.2).1 -
                ((WeakDual.toStrongDual q.1.1) x)⁻¹ •
                  ((WeakDual.toStrongDual q.1.1) (e₁.symm q.2).1) • x) = 0
            simp only [map_sub, map_smul, smul_eq_mul]
            field_simp [hqx]
            ring⟩⟩
      else ⟨q.1, 0⟩
  have hcont_toProd : Continuous (fun p : Bundle.TotalSpace (KernelFiber φ₀)
      (KernelFiber (𝕜 := 𝕜) (X := X)) => (p.1, (p.2 : X))) :=
    continuous_induced_dom
  have hcont_proj : Continuous (Bundle.TotalSpace.proj :
      Bundle.TotalSpace (KernelFiber φ₀) (KernelFiber (𝕜 := 𝕜) (X := X)) → BaseSpace 𝕜 X) :=
    continuous_fst.comp hcont_toProd
  have hcont_sndX : Continuous (fun p : Bundle.TotalSpace (KernelFiber φ₀)
      (KernelFiber (𝕜 := 𝕜) (X := X)) => (p.2 : X)) :=
    continuous_snd.comp hcont_toProd
  refine
    { toFun := toFun
      invFun := invFun
      source := Bundle.TotalSpace.proj ⁻¹' U
      target := U ×ˢ Set.univ
      baseSet := U
      open_baseSet := hUopen
      source_eq := rfl
      target_eq := rfl
      proj_toFun := fun _ _ => rfl
      map_source' := fun p hp => ⟨hp, trivial⟩
      map_target' := fun q hq => by
        have hqU : q.1 ∈ U := hq.1
        change (invFun q).1 ∈ U
        simp [invFun, hqU]
      left_inv' := fun p hp => by
        have hpU : p.1 ∈ U := hp
        change invFun (p.1, e₁ (projToKer1 p.2.1)) = p
        simp only [invFun, dif_pos hpU, ContinuousLinearEquiv.symm_apply_apply]
        rcases p with ⟨φ, ⟨v, hv⟩⟩
        have hφv : (WeakDual.toStrongDual φ.1) v = 0 := hv
        have hφx : (WeakDual.toStrongDual φ.1) x ≠ 0 := hpU
        congr 1
        apply Subtype.ext
        change (v - ((WeakDual.toStrongDual φ₁.1) x)⁻¹ • ((WeakDual.toStrongDual φ₁.1) v) • x) -
          ((WeakDual.toStrongDual φ.1) x)⁻¹ •
            ((WeakDual.toStrongDual φ.1)
              (v - ((WeakDual.toStrongDual φ₁.1) x)⁻¹ • ((WeakDual.toStrongDual φ₁.1) v) • x)) • x = v
        simp only [map_sub, map_smul, hφv, zero_sub, smul_eq_mul, smul_neg, neg_smul, sub_neg_eq_add]
        rw [smul_smul, smul_smul]
        have hcancel :
            ((WeakDual.toStrongDual φ.1) x)⁻¹ *
              (((WeakDual.toStrongDual φ₁.1) x)⁻¹ *
                ((WeakDual.toStrongDual φ₁.1) v * (WeakDual.toStrongDual φ.1) x)) =
              ((WeakDual.toStrongDual φ₁.1) x)⁻¹ * (WeakDual.toStrongDual φ₁.1) v := by
          field_simp [hφx]
        rw [hcancel]
        abel
      right_inv' := fun q hq => by
        have hqU : q.1 ∈ U := hq.1
        rcases q with ⟨φ, z⟩
        change toFun (invFun (φ, z)) = (φ, z)
        simp only [toFun, invFun, dif_pos hqU]
        congr 1
        have hφx : (WeakDual.toStrongDual φ.1) x ≠ 0 := hqU
        have hker1 : (WeakDual.toStrongDual φ₁.1) (e₁.symm z).1 = 0 := (e₁.symm z).2
        have hproj : projToKer1
            ((e₁.symm z).1 - ((WeakDual.toStrongDual φ.1) x)⁻¹ •
              ((WeakDual.toStrongDual φ.1) (e₁.symm z).1) • x) = e₁.symm z := by
          apply Subtype.ext
          change ((e₁.symm z).1 - ((WeakDual.toStrongDual φ.1) x)⁻¹ •
              ((WeakDual.toStrongDual φ.1) (e₁.symm z).1) • x) -
            ((WeakDual.toStrongDual φ₁.1) x)⁻¹ •
              ((WeakDual.toStrongDual φ₁.1)
                ((e₁.symm z).1 - ((WeakDual.toStrongDual φ.1) x)⁻¹ •
                  ((WeakDual.toStrongDual φ.1) (e₁.symm z).1) • x)) • x = (e₁.symm z).1
          simp only [map_sub, map_smul, hker1, zero_sub, smul_eq_mul, smul_neg, neg_smul,
            sub_neg_eq_add]
          rw [smul_smul, smul_smul]
          have hcancel :
              ((WeakDual.toStrongDual φ₁.1) x)⁻¹ *
                (((WeakDual.toStrongDual φ.1) x)⁻¹ *
                  ((WeakDual.toStrongDual φ.1) (e₁.symm z).1 * (WeakDual.toStrongDual φ₁.1) x)) =
                ((WeakDual.toStrongDual φ.1) x)⁻¹ * (WeakDual.toStrongDual φ.1) (e₁.symm z).1 := by
            field_simp [hx]
          rw [hcancel]
          abel
        rw [hproj, ContinuousLinearEquiv.apply_symm_apply]
      open_source := hUopen.preimage hcont_proj
      open_target := hUopen.prod isOpen_univ
      continuousOn_toFun :=
        (hcont_proj.prodMk ((e₁.continuous.comp projToKer1.continuous).comp hcont_sndX)).continuousOn
      continuousOn_invFun := by
        have hind : Topology.IsInducing (fun p : Bundle.TotalSpace (KernelFiber φ₀)
            (KernelFiber (𝕜 := 𝕜) (X := X)) => (p.1, (p.2 : X))) :=
          Topology.IsInducing.induced _
        rw [hind.continuousOn_iff]
        let g : BaseSpace 𝕜 X × KernelFiber φ₀ → BaseSpace 𝕜 X × X := fun q =>
          (q.1, (e₁.symm q.2).1 -
            ((WeakDual.toStrongDual q.1.1) x)⁻¹ •
              ((WeakDual.toStrongDual q.1.1) (e₁.symm q.2).1) • x)
        have hg_eq : Set.EqOn ((fun p : Bundle.TotalSpace (KernelFiber φ₀)
            (KernelFiber (𝕜 := 𝕜) (X := X)) => (p.1, (p.2 : X))) ∘ invFun) g (U ×ˢ Set.univ) := by
          intro q hq
          have hqU : q.1 ∈ U := hq.1
          dsimp only [Function.comp_apply, invFun, g]
          rw [dif_pos hqU]
        refine ContinuousOn.congr ?_ hg_eq
        have h1 : ContinuousOn (fun q : BaseSpace 𝕜 X × KernelFiber φ₀ => q.1) (U ×ˢ Set.univ) :=
          continuous_fst.continuousOn
        have h2 : ContinuousOn (fun q : BaseSpace 𝕜 X × KernelFiber φ₀ => (e₁.symm q.2).1)
            (U ×ˢ Set.univ) :=
          (continuous_subtype_val.comp (e₁.symm.continuous.comp continuous_snd)).continuousOn
        have h3 : ContinuousOn
            (fun q : BaseSpace 𝕜 X × KernelFiber φ₀ => ((WeakDual.toStrongDual q.1.1) x)⁻¹)
            (U ×ˢ Set.univ) :=
          ((continuous_base_eval_fixed x).comp continuous_fst).continuousOn.inv₀
            (fun q hq => hq.1)
        have h4 : ContinuousOn
            (fun q : BaseSpace 𝕜 X × KernelFiber φ₀ =>
              (WeakDual.toStrongDual q.1.1) (e₁.symm q.2).1)
            (U ×ˢ Set.univ) :=
          (continuous_eval_base.comp
            (continuous_fst.prodMk (continuous_subtype_val.comp
              (e₁.symm.continuous.comp continuous_snd)))).continuousOn
        exact h1.prodMk (h2.sub (h3.smul (h4.smul continuousOn_const))) }

private lemma trivChart_mem_baseSet {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X] (φ₀ φ₁ : BaseSpace 𝕜 X) :
    let _ : TopologicalSpace
        (Bundle.TotalSpace (KernelFiber φ₀) (KernelFiber (𝕜 := 𝕜) (X := X))) :=
      totalSpaceTop 𝕜 X φ₀
    φ₁ ∈ (trivChart φ₀ φ₁).baseSet := by
  let _ : TopologicalSpace
      (Bundle.TotalSpace (KernelFiber φ₀) (KernelFiber (𝕜 := 𝕜) (X := X))) :=
    totalSpaceTop 𝕜 X φ₀
  simpa [trivChart] using Classical.choose_spec (DFunLike.ne_iff.mp φ₁.2.2)

private lemma trivChart_isLinear {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X] (φ₀ φ₁ : BaseSpace 𝕜 X) :
    let _ : TopologicalSpace
        (Bundle.TotalSpace (KernelFiber φ₀) (KernelFiber (𝕜 := 𝕜) (X := X))) :=
      totalSpaceTop 𝕜 X φ₀
    (trivChart φ₀ φ₁).IsLinear 𝕜 := by
  let _ : TopologicalSpace
      (Bundle.TotalSpace (KernelFiber φ₀) (KernelFiber (𝕜 := 𝕜) (X := X))) :=
    totalSpaceTop 𝕜 X φ₀
  refine ⟨fun φ _ => ⟨fun u v => ?_, fun c u => ?_⟩⟩
  · simp [trivChart]
  · simp [trivChart]

theorem part3 :
    ∀ {𝕜 : Type} [RCLike 𝕜] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
      (φ₀ : BaseSpace 𝕜 X),
      let _ : TopologicalSpace
          (Bundle.TotalSpace (KernelFiber φ₀) (KernelFiber (𝕜 := 𝕜) (X := X))) :=
        totalSpaceTop 𝕜 X φ₀
      (∃ inst : FiberBundle (KernelFiber φ₀) (KernelFiber (𝕜 := 𝕜) (X := X)),
        (∀ e ∈ inst.trivializationAtlas', e.IsLinear 𝕜) ∧
        (∀ e₁ ∈ inst.trivializationAtlas', ∀ e₂ ∈ inst.trivializationAtlas',
          ContinuousOn (fun p : BaseSpace 𝕜 X × KernelFiber φ₀ => (e₂ (e₁.symm p.1 p.2)).2)
            ((e₁.baseSet ∩ e₂.baseSet) ×ˢ Set.univ))) ∧
      Continuous (Bundle.TotalSpace.proj :
        Bundle.TotalSpace (KernelFiber φ₀) (KernelFiber (𝕜 := 𝕜) (X := X)) → BaseSpace 𝕜 X) ∧
      IsOpenMap (Bundle.TotalSpace.proj :
        Bundle.TotalSpace (KernelFiber φ₀) (KernelFiber (𝕜 := 𝕜) (X := X)) → BaseSpace 𝕜 X) ∧
      Function.Surjective (Bundle.TotalSpace.proj :
        Bundle.TotalSpace (KernelFiber φ₀) (KernelFiber (𝕜 := 𝕜) (X := X)) → BaseSpace 𝕜 X) ∧
      Continuous (fun p : Bundle.TotalSpace (KernelFiber φ₀) (KernelFiber (𝕜 := 𝕜) (X := X)) =>
        ‖p.2‖) ∧
      Continuous (fun p : {q : Bundle.TotalSpace (KernelFiber φ₀) (KernelFiber (𝕜 := 𝕜) (X := X)) ×
          Bundle.TotalSpace (KernelFiber φ₀) (KernelFiber (𝕜 := 𝕜) (X := X)) // q.1.1 = q.2.1} =>
        (⟨p.1.1.1, p.1.1.2 + (p.2 ▸ p.1.2.2)⟩ :
          Bundle.TotalSpace (KernelFiber φ₀) (KernelFiber (𝕜 := 𝕜) (X := X)))) ∧
      Continuous (fun p : 𝕜 ×
          Bundle.TotalSpace (KernelFiber φ₀) (KernelFiber (𝕜 := 𝕜) (X := X)) =>
        (⟨p.2.1, p.1 • p.2.2⟩ :
          Bundle.TotalSpace (KernelFiber φ₀) (KernelFiber (𝕜 := 𝕜) (X := X)))) := by
  intro 𝕜 _ X _ _ _ φ₀
  let _ : TopologicalSpace
      (Bundle.TotalSpace (KernelFiber φ₀) (KernelFiber (𝕜 := 𝕜) (X := X))) :=
    totalSpaceTop 𝕜 X φ₀
  let instFB : FiberBundle (KernelFiber φ₀) (KernelFiber (𝕜 := 𝕜) (X := X)) :=
    { totalSpaceMk_isInducing' := fun φ => by
        have hind1 : Topology.IsInducing (fun p : Bundle.TotalSpace (KernelFiber φ₀)
            (KernelFiber (𝕜 := 𝕜) (X := X)) => (p.1, (p.2 : X))) :=
          Topology.IsInducing.induced _
        have hmk : Topology.IsInducing (Prod.mk φ : X → BaseSpace 𝕜 X × X) :=
          Topology.IsInducing.of_comp (continuous_const.prodMk continuous_id)
            continuous_snd Topology.IsInducing.id
        exact hind1.of_comp_iff.mp (hmk.comp Topology.IsInducing.subtypeVal)
      trivializationAtlas' := Set.range (trivChart φ₀)
      trivializationAt' := trivChart φ₀
      mem_baseSet_trivializationAt' := trivChart_mem_baseSet φ₀
      trivialization_mem_atlas' := fun φ₁ => ⟨φ₁, rfl⟩ }
  have hcont_toProd : Continuous (fun p : Bundle.TotalSpace (KernelFiber φ₀)
      (KernelFiber (𝕜 := 𝕜) (X := X)) => (p.1, (p.2 : X))) :=
    continuous_induced_dom
  have hcont_proj : Continuous (Bundle.TotalSpace.proj :
      Bundle.TotalSpace (KernelFiber φ₀) (KernelFiber (𝕜 := 𝕜) (X := X)) → BaseSpace 𝕜 X) :=
    continuous_fst.comp hcont_toProd
  refine ⟨⟨instFB, ?_, ?_⟩, hcont_proj, ?_, ?_, ?_, ?_, ?_⟩
  · rintro e ⟨φ₁, rfl⟩
    exact trivChart_isLinear φ₀ φ₁
  · intro e₁ _ e₂ _
    have heq : Set.EqOn
        (fun p : BaseSpace 𝕜 X × KernelFiber φ₀ => (e₂ (e₁.symm p.1 p.2)).2)
        (fun p : BaseSpace 𝕜 X × KernelFiber φ₀ => (e₂ (e₁.invFun p)).2)
        ((e₁.baseSet ∩ e₂.baseSet) ×ˢ Set.univ) := by
      intro p hp
      have hp1 : p.1 ∈ e₁.baseSet := hp.1.1
      have hsymm : (⟨p.1, e₁.symm p.1 p.2⟩ :
          Bundle.TotalSpace (KernelFiber φ₀) (KernelFiber (𝕜 := 𝕜) (X := X))) = e₁.invFun p :=
        e₁.mk_symm hp1 p.2
      dsimp only
      rw [hsymm]
    refine ContinuousOn.congr ?_ heq
    have hinv : ContinuousOn e₁.invFun ((e₁.baseSet ∩ e₂.baseSet) ×ˢ Set.univ) :=
      e₁.continuousOn_invFun.mono (by
        rw [e₁.target_eq]
        exact Set.prod_mono Set.inter_subset_left Set.Subset.rfl)
    have hmaps : Set.MapsTo e₁.invFun ((e₁.baseSet ∩ e₂.baseSet) ×ˢ Set.univ) e₂.source := by
      intro p hp
      rw [e₂.source_eq, Set.mem_preimage]
      have hsymm : (⟨p.1, e₁.symm p.1 p.2⟩ :
          Bundle.TotalSpace (KernelFiber φ₀) (KernelFiber (𝕜 := 𝕜) (X := X))) = e₁.invFun p :=
        e₁.mk_symm hp.1.1 p.2
      rw [← hsymm]
      exact hp.1.2
    exact continuous_snd.comp_continuousOn (e₂.continuousOn_toFun.comp hinv hmaps)
  · let _ := instFB
    exact FiberBundle.isOpenMap_proj (KernelFiber φ₀) (KernelFiber (𝕜 := 𝕜) (X := X))
  · intro φ
    exact ⟨⟨φ, 0⟩, rfl⟩
  · exact continuous_norm.comp (continuous_snd.comp hcont_toProd)
  · rw [continuous_induced_rng]
    have hbase : Continuous (fun p :
        {q : Bundle.TotalSpace (KernelFiber φ₀) (KernelFiber (𝕜 := 𝕜) (X := X)) ×
          Bundle.TotalSpace (KernelFiber φ₀) (KernelFiber (𝕜 := 𝕜) (X := X)) // q.1.1 = q.2.1} =>
        p.1.1.1) :=
      hcont_proj.comp (continuous_fst.comp continuous_subtype_val)
    have hvec_eq :
        (fun p : {q : Bundle.TotalSpace (KernelFiber φ₀) (KernelFiber (𝕜 := 𝕜) (X := X)) ×
            Bundle.TotalSpace (KernelFiber φ₀) (KernelFiber (𝕜 := 𝕜) (X := X)) // q.1.1 = q.2.1} =>
          ((p.1.1.2 + (p.2 ▸ p.1.2.2) : KernelFiber p.1.1.1) : X)) =
        fun p => (p.1.1.2 : X) + (p.1.2.2 : X) := by
      funext ⟨⟨⟨φ₁, v₁⟩, ⟨φ₂, v₂⟩⟩, h⟩
      dsimp only at h ⊢
      subst h
      rfl
    have hvec : Continuous (fun p :
        {q : Bundle.TotalSpace (KernelFiber φ₀) (KernelFiber (𝕜 := 𝕜) (X := X)) ×
          Bundle.TotalSpace (KernelFiber φ₀) (KernelFiber (𝕜 := 𝕜) (X := X)) // q.1.1 = q.2.1} =>
        ((p.1.1.2 + (p.2 ▸ p.1.2.2) : KernelFiber p.1.1.1) : X)) := by
      rw [hvec_eq]
      exact ((continuous_snd.comp hcont_toProd).comp (continuous_fst.comp continuous_subtype_val)).add
        ((continuous_snd.comp hcont_toProd).comp (continuous_snd.comp continuous_subtype_val))
    exact hbase.prodMk hvec
  · rw [continuous_induced_rng]
    exact (hcont_proj.comp continuous_snd).prodMk
      (continuous_fst.smul ((continuous_snd.comp hcont_toProd).comp continuous_snd))

end BanachBundle

end OMA.P198269_c2

theorem OMA.solution : type_of% @OMA.S_mo_198269_c2.main :=
  ⟨OMA.P198269_c2.part1, OMA.P198269_c2.part2, OMA.P198269_c2.part3⟩
