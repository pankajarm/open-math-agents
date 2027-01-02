import OMAStatements.S_mo_332191_c2
import Mathlib

open scoped BoundedContinuousFunction
open OMA.S_mo_332191_c2

/-!
# Proof of MathOverflow 332191 (complete edition)

Credit: @pankajarm; question asked on MathOverflow by user85365 (edited by YCor; comments by YCor
and Taras Banakh; answer for the sup metric D₁ by Niels J. Diepeveen,
https://mathoverflow.net/a/333088); parent statement statements/mo-332191.lean by @yhay81 (pull
request 76319); parent proof proofs/mo-332191.lean credited to @marcusbuffett (pull request 79712)
and shortened on main by @bdharris26 (pull request 329531).

We prove all four conjuncts of `OMA.S_mo_332191_c2.main`:
1. Connectedness for the sup metric `D₁`: `ConnectedSpace (ℤ →ᵇ X) ↔ ConnectedSpace X` (adapting
   proofs/mo-332191.lean).
2. Uniform equivalence `(ℤ → X, shiftMetric D₀ hD₀) ≃ᵤ (ℤ →ᵇ X)` for every compact metric space
   `X` and every product-topology metric `D₀` on `ℤ → X`:
   - Forward (`D₂ → D₁`): coordinate-0 evaluation `(ℤ → X, D₀) → X` is continuous on the compact
     space `(ℤ → X, D₀)`, hence uniformly continuous; applying this to all shifts `θ^n x, θ^n y`
     yields uniform continuity of `D₂ → D₁`.
   - Backward (`D₁ → D₂`): by uniqueness of uniformity on the compact space `ℤ → X`, `D₀` induces
     the product uniformity `Pi.uniformSpace`, so `(ℤ →ᵇ X) → (ℤ → X, D₀)` is uniformly continuous;
     shift-invariance of `D₁` immediately upgrades this to uniform continuity of `D₁ → D₂`.
3. Connectedness for `D₂`: immediate from conjuncts 1 and 2 via `UniformEquiv.toHomeomorph`.
4. Explicit weighted metric `D₀(x, y) = ∑' n : ℤ, (1 / 2) ^ n.natAbs * dist (x n) (y n)` induces
   the product topology on `ℤ → X` (by `Summable.sum_add_tsum_compl`).
-/

namespace OMA.P332191_c2

theorem part1 :
    ∀ (X : Type) [MetricSpace X] [CompactSpace X],
      ConnectedSpace (ℤ →ᵇ X) ↔ ConnectedSpace X := by
  intro X _ _
  constructor
  · intro h
    exact Function.Surjective.connectedSpace (f := fun g : ℤ →ᵇ X => g 0)
      (fun x => ⟨BoundedContinuousFunction.const ℤ x, rfl⟩) (continuous_eval_const 0)
  · intro h
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp (isCompact_univ (X := X)).isBounded
    refine connectedSpace_iff_connectedComponent.mpr
      ⟨BoundedContinuousFunction.const ℤ x, Set.eq_univ_of_forall fun g => ?_⟩
    rw [← isClosed_connectedComponent.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨t, -, ht, hcov⟩ := finite_cover_balls_of_compact (isCompact_univ (X := X)) (half_pos hε)
    have hs : ∀ n, ∃ s ∈ t, g n ∈ Metric.ball s (ε / 2) := by
      intro n
      simpa using hcov (Set.mem_univ (g n))
    choose s hst hball using hs
    let _ := ht.fintype
    let i : (t → X) → (ℤ →ᵇ X) := fun f =>
      BoundedContinuousFunction.mkOfDiscrete (fun n => f ⟨s n, hst n⟩) C
        (fun _ _ => hC (Set.mem_univ _) (Set.mem_univ _))
    have hi : LipschitzWith 1 i := by
      apply LipschitzWith.of_dist_le_mul
      intro f g
      rw [NNReal.coe_one, one_mul, BoundedContinuousFunction.dist_le dist_nonneg]
      exact fun n => dist_le_pi_dist f g ⟨s n, hst n⟩
    refine ⟨i Subtype.val, (isPreconnected_range hi.continuous).subset_connectedComponent
      ⟨fun _ => x, rfl⟩ ⟨_, rfl⟩, lt_of_le_of_lt ?_ (half_lt_self hε)⟩
    rw [BoundedContinuousFunction.dist_le (half_pos hε).le]
    exact fun n => (Metric.mem_ball.mp (hball n)).le

theorem part2 :
    ∀ (X : Type) [MetricSpace X] [CompactSpace X]
      (D₀ : MetricSpace (ℤ → X))
      (hD₀ : D₀.toUniformSpace.toTopologicalSpace = Pi.topologicalSpace),
      Nonempty (@UniformEquiv (ℤ → X) (ℤ →ᵇ X)
        (shiftMetric D₀ hD₀).toUniformSpace inferInstance) := by
  intro X _ _ D₀ hD₀
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp (isCompact_univ (X := X)).isBounded
  have hcomp0 : @CompactSpace (ℤ → X) D₀.toUniformSpace.toTopologicalSpace := by
    rw [hD₀]
    exact Pi.compactSpace
  have hbdd0 : ∃ M : ℝ, ∀ u v : ℤ → X, @dist (ℤ → X) D₀.toDist u v ≤ M := by
    have hbd : @Bornology.IsBounded (ℤ → X) D₀.toPseudoMetricSpace.toBornology Set.univ :=
      @IsCompact.isBounded (ℤ → X) D₀.toPseudoMetricSpace Set.univ
        (@isCompact_univ (ℤ → X) D₀.toUniformSpace.toTopologicalSpace hcomp0)
    obtain ⟨M, hM⟩ := (@Metric.isBounded_iff (ℤ → X) D₀.toPseudoMetricSpace Set.univ).mp hbd
    exact ⟨M, fun u v => hM (Set.mem_univ u) (Set.mem_univ v)⟩
  have hBddAbove : ∀ x y : ℤ → X,
      BddAbove (Set.range (fun n : ℤ => @dist (ℤ → X) D₀.toDist (leftShift n x) (leftShift n y))) := by
    intro x y
    obtain ⟨M, hM⟩ := hbdd0
    refine ⟨M, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hM _ _
  let toFun : (ℤ → X) → (ℤ →ᵇ X) := fun x =>
    BoundedContinuousFunction.mkOfDiscrete x C (fun _ _ => hC (Set.mem_univ _) (Set.mem_univ _))
  let invFun : (ℤ →ᵇ X) → (ℤ → X) := fun f => f
  have hleft : Function.LeftInverse invFun toFun := fun x => rfl
  have hright : Function.RightInverse invFun toFun := fun f => by
    ext k
    rfl
  have huc_to : @UniformContinuous (ℤ → X) (ℤ →ᵇ X)
      (shiftMetric D₀ hD₀).toUniformSpace inferInstance toFun := by
    rw [@Metric.uniformContinuous_iff (ℤ → X) (ℤ →ᵇ X) (shiftMetric D₀ hD₀).toPseudoMetricSpace _]
    intro ε hε
    have heval0_cont : @Continuous (ℤ → X) X D₀.toUniformSpace.toTopologicalSpace _
        (fun u : ℤ → X => u 0) := by
      rw [hD₀]
      exact continuous_apply 0
    have heval0_uc : @UniformContinuous (ℤ → X) X D₀.toUniformSpace _ (fun u : ℤ → X => u 0) :=
      @CompactSpace.uniformContinuous_of_continuous (ℤ → X) X D₀.toUniformSpace _ hcomp0 _ heval0_cont
    obtain ⟨δ, hδ, hδ_spec⟩ :=
      (@Metric.uniformContinuous_iff (ℤ → X) X D₀.toPseudoMetricSpace _).mp heval0_uc (ε / 2)
        (half_pos hε)
    refine ⟨δ, hδ, fun {x y} hxy => ?_⟩
    have hle : dist (toFun x) (toFun y) ≤ ε / 2 := by
      rw [BoundedContinuousFunction.dist_le (half_pos hε).le]
      intro n
      have hshift_lt : @dist (ℤ → X) D₀.toDist (leftShift n x) (leftShift n y) < δ :=
        lt_of_le_of_lt (le_csSup (hBddAbove x y) ⟨n, rfl⟩) hxy
      have h0 := hδ_spec hshift_lt
      have hx0 : leftShift n x 0 = x n := by simp [leftShift]
      have hy0 : leftShift n y 0 = y n := by simp [leftShift]
      rw [hx0, hy0] at h0
      exact h0.le
    linarith
  have huc_inv : @UniformContinuous (ℤ →ᵇ X) (ℤ → X)
      inferInstance (shiftMetric D₀ hD₀).toUniformSpace invFun := by
    rw [@Metric.uniformContinuous_iff (ℤ →ᵇ X) (ℤ → X) _ (shiftMetric D₀ hD₀).toPseudoMetricSpace]
    intro ε hε
    have hunif_eq : D₀.toUniformSpace = Pi.uniformSpace (fun _ : ℤ => X) :=
      @unique_uniformity_of_compact (ℤ → X) Pi.topologicalSpace Pi.compactSpace
        D₀.toUniformSpace (Pi.uniformSpace (fun _ : ℤ => X)) hD₀ rfl
    have hinv_uc0 : @UniformContinuous (ℤ →ᵇ X) (ℤ → X) inferInstance D₀.toUniformSpace invFun := by
      rw [hunif_eq, uniformContinuous_pi]
      intro k
      rw [Metric.uniformContinuous_iff]
      intro η hη
      refine ⟨η, hη, fun {f g} hfg => ?_⟩
      exact lt_of_le_of_lt (BoundedContinuousFunction.dist_coe_le_dist k) hfg
    obtain ⟨δ, hδ, hδ_spec⟩ :=
      (@Metric.uniformContinuous_iff (ℤ →ᵇ X) (ℤ → X) _ D₀.toPseudoMetricSpace).mp hinv_uc0
        (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun {f g} hfg => ?_⟩
    have hle : shiftDist D₀ (invFun f) (invFun g) ≤ ε / 2 := by
      unfold shiftDist
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨n, rfl⟩
      let f' : ℤ →ᵇ X := toFun (leftShift n (invFun f))
      let g' : ℤ →ᵇ X := toFun (leftShift n (invFun g))
      have hdist_fg' : dist f' g' ≤ dist f g := by
        rw [BoundedContinuousFunction.dist_le dist_nonneg]
        intro k
        exact BoundedContinuousFunction.dist_coe_le_dist (k + n)
      have hlt : dist f' g' < δ := lt_of_le_of_lt hdist_fg' hfg
      exact (hδ_spec hlt).le
    exact lt_of_le_of_lt hle (half_lt_self hε)
  exact ⟨@UniformEquiv.mk (ℤ → X) (ℤ →ᵇ X) (shiftMetric D₀ hD₀).toUniformSpace inferInstance
    { toFun := toFun, invFun := invFun, left_inv := hleft, right_inv := hright }
    huc_to huc_inv⟩

theorem part3 :
    ∀ (X : Type) [MetricSpace X] [CompactSpace X]
      (D₀ : MetricSpace (ℤ → X))
      (hD₀ : D₀.toUniformSpace.toTopologicalSpace = Pi.topologicalSpace),
      @ConnectedSpace (ℤ → X) (shiftMetric D₀ hD₀).toUniformSpace.toTopologicalSpace ↔
        ConnectedSpace X := by
  intro X _ _ D₀ hD₀
  obtain ⟨e⟩ := part2 X D₀ hD₀
  let h : @Homeomorph (ℤ → X) (ℤ →ᵇ X)
      (shiftMetric D₀ hD₀).toUniformSpace.toTopologicalSpace inferInstance :=
    @UniformEquiv.toHomeomorph (ℤ → X) (ℤ →ᵇ X) (shiftMetric D₀ hD₀).toUniformSpace inferInstance e
  have hiff : @ConnectedSpace (ℤ → X) (shiftMetric D₀ hD₀).toUniformSpace.toTopologicalSpace ↔
      ConnectedSpace (ℤ →ᵇ X) := by
    let _ : TopologicalSpace (ℤ → X) := (shiftMetric D₀ hD₀).toUniformSpace.toTopologicalSpace
    exact ⟨fun _ => h.surjective.connectedSpace h.continuous,
      fun _ => h.symm.surjective.connectedSpace h.symm.continuous⟩
  exact hiff.trans (part1 X)

section WeightedMetric

private lemma summable_half_pow_natAbs : Summable (fun n : ℤ => (1 / 2 : ℝ) ^ n.natAbs) := by
  rw [summable_int_iff_summable_nat_and_neg]
  have hg : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  exact ⟨by simpa using hg, by simpa using hg⟩

private lemma summable_weighted_term {X : Type} [MetricSpace X] [CompactSpace X] (x y : ℤ → X) :
    Summable (fun n : ℤ => (1 / 2 : ℝ) ^ n.natAbs * dist (x n) (y n)) := by
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp (isCompact_univ (X := X)).isBounded
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    (summable_half_pow_natAbs.mul_right (max C 0))
  exact mul_le_mul_of_nonneg_left
    ((hC (Set.mem_univ _) (Set.mem_univ _)).trans (le_max_left C 0)) (by positivity)

private noncomputable def weightedDist {X : Type} [MetricSpace X] (x y : ℤ → X) : ℝ :=
  ∑' n : ℤ, (1 / 2 : ℝ) ^ n.natAbs * dist (x n) (y n)

private noncomputable abbrev weightedMetric {X : Type} [MetricSpace X] [CompactSpace X] :
    MetricSpace (ℤ → X) where
  dist := weightedDist
  dist_self x := by
    simp [weightedDist]
  dist_comm x y := by
    unfold weightedDist
    congr 1
    funext n
    rw [dist_comm]
  dist_triangle x y z := by
    unfold weightedDist
    have h1 := summable_weighted_term x y
    have h2 := summable_weighted_term y z
    have h3 := summable_weighted_term x z
    calc
      (∑' n : ℤ, (1 / 2 : ℝ) ^ n.natAbs * dist (x n) (z n))
          ≤ ∑' n : ℤ, ((1 / 2 : ℝ) ^ n.natAbs * dist (x n) (y n) +
              (1 / 2 : ℝ) ^ n.natAbs * dist (y n) (z n)) := by
        refine h3.tsum_le_tsum (fun n => ?_) (h1.add h2)
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (dist_triangle _ _ _) (by positivity)
      _ = (∑' n : ℤ, (1 / 2 : ℝ) ^ n.natAbs * dist (x n) (y n)) +
            (∑' n : ℤ, (1 / 2 : ℝ) ^ n.natAbs * dist (y n) (z n)) := h1.tsum_add h2
  eq_of_dist_eq_zero {x y} h0 := by
    funext n
    have hle : (1 / 2 : ℝ) ^ n.natAbs * dist (x n) (y n) ≤ 0 := by
      rw [← h0]
      exact (summable_weighted_term x y).le_tsum n (fun k _ => by positivity)
    have hnn : 0 ≤ (1 / 2 : ℝ) ^ n.natAbs * dist (x n) (y n) := by positivity
    have hn : (1 / 2 : ℝ) ^ n.natAbs * dist (x n) (y n) = 0 := le_antisymm hle hnn
    have hpow : (1 / 2 : ℝ) ^ n.natAbs ≠ 0 := by positivity
    exact eq_of_dist_eq_zero ((mul_eq_zero.mp hn).resolve_left hpow)

theorem part4 :
    ∀ (X : Type) [MetricSpace X] [CompactSpace X],
      ∃ D₀ : MetricSpace (ℤ → X),
        (∀ x y : ℤ → X,
          @dist (ℤ → X) D₀.toDist x y =
            ∑' n : ℤ, (1 / 2 : ℝ) ^ n.natAbs * dist (x n) (y n)) ∧
        D₀.toUniformSpace.toTopologicalSpace = Pi.topologicalSpace := by
  intro X _ _
  refine ⟨weightedMetric, fun _ _ => rfl, ?_⟩
  apply le_antisymm
  · rw [← continuous_id_iff_le]
    rw [@continuous_pi_iff (ℤ → X) ℤ (fun _ => X) weightedMetric.toUniformSpace.toTopologicalSpace _]
    intro n
    rw [@Metric.continuous_iff (ℤ → X) X weightedMetric.toPseudoMetricSpace _]
    intro x ε hε
    refine ⟨(1 / 2 : ℝ) ^ n.natAbs * ε, by positivity, fun y hy => ?_⟩
    have hterm : (1 / 2 : ℝ) ^ n.natAbs * dist (y n) (x n) ≤ weightedDist y x :=
      (summable_weighted_term y x).le_tsum n (fun k _ => by positivity)
    have hlt : (1 / 2 : ℝ) ^ n.natAbs * dist (y n) (x n) < (1 / 2 : ℝ) ^ n.natAbs * ε :=
      lt_of_le_of_lt hterm hy
    exact (mul_lt_mul_iff_right₀ (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ n.natAbs)).mp hlt
  · rw [← continuous_id_iff_le]
    obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp (isCompact_univ (X := X)).isBounded
    let M : ℝ := max C 1
    have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
    have hCM : ∀ a b : X, dist a b ≤ M := fun a b =>
      (hC (Set.mem_univ a) (Set.mem_univ b)).trans (le_max_left C 1)
    have hsumM : Summable (fun n : ℤ => (1 / 2 : ℝ) ^ n.natAbs * M) :=
      summable_half_pow_natAbs.mul_right M
    rw [@continuous_iff_continuousAt (ℤ → X) (ℤ → X) Pi.topologicalSpace
      weightedMetric.toUniformSpace.toTopologicalSpace]
    intro x
    change Filter.Tendsto id (@nhds (ℤ → X) Pi.topologicalSpace x)
      (@nhds (ℤ → X) weightedMetric.toUniformSpace.toTopologicalSpace x)
    rw [@Metric.tendsto_nhds (ℤ → X) (ℤ → X) weightedMetric.toPseudoMetricSpace]
    intro ε hε
    have hhas : Filter.Tendsto (fun s : Finset ℤ => ∑ n ∈ s, (1 / 2 : ℝ) ^ n.natAbs * M)
        Filter.atTop (nhds (∑' n : ℤ, (1 / 2 : ℝ) ^ n.natAbs * M)) := hsumM.hasSum
    rw [Metric.tendsto_atTop] at hhas
    obtain ⟨s, hs⟩ := hhas (ε / 2) (half_pos hε)
    have htail_lt : (∑' n : ↥(s : Set ℤ)ᶜ, (1 / 2 : ℝ) ^ (n : ℤ).natAbs * M) < ε / 2 := by
      have hdist := hs s (Finset.Subset.refl s)
      rw [Real.dist_eq] at hdist
      have hsplit := hsumM.sum_add_tsum_compl (s := s)
      have hnonneg : 0 ≤ ∑' n : ↥(s : Set ℤ)ᶜ, (1 / 2 : ℝ) ^ (n : ℤ).natAbs * M :=
        tsum_nonneg fun _ => by positivity
      have heq : (∑ n ∈ s, (1 / 2 : ℝ) ^ n.natAbs * M) -
          (∑' n : ℤ, (1 / 2 : ℝ) ^ n.natAbs * M) =
          -(∑' n : ↥(s : Set ℤ)ᶜ, (1 / 2 : ℝ) ^ (n : ℤ).natAbs * M) := by linarith
      rw [heq, abs_neg, abs_of_nonneg hnonneg] at hdist
      exact hdist
    let η : ℝ := ε / (2 * ((s.card : ℝ) + 1))
    have hη : 0 < η := by positivity
    let W : Set (ℤ → X) := ⋂ n ∈ s, (fun y : ℤ → X => y n) ⁻¹' Metric.ball (x n) η
    have hWopen : @IsOpen (ℤ → X) Pi.topologicalSpace W :=
      isOpen_biInter_finset fun n _ => Metric.isOpen_ball.preimage (continuous_apply n)
    have hxW : x ∈ W := by
      simp only [W, Set.mem_iInter, Set.mem_preimage, Metric.mem_ball, dist_self]
      intro _ _
      exact hη
    filter_upwards [hWopen.mem_nhds hxW] with y hy
    change weightedDist y x < ε
    have hsplit_y := (summable_weighted_term y x).sum_add_tsum_compl (s := s)
    unfold weightedDist
    rw [← hsplit_y]
    have hhead : (∑ n ∈ s, (1 / 2 : ℝ) ^ n.natAbs * dist (y n) (x n)) < ε / 2 := by
      have hle1 : (∑ n ∈ s, (1 / 2 : ℝ) ^ n.natAbs * dist (y n) (x n)) ≤
          ∑ _n ∈ s, η := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hyn : dist (y n) (x n) < η := by
          have := Set.mem_iInter₂.mp hy n hn
          simpa [Metric.mem_ball] using this
        have hpow1 : (1 / 2 : ℝ) ^ n.natAbs ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        calc
          (1 / 2 : ℝ) ^ n.natAbs * dist (y n) (x n) ≤ 1 * dist (y n) (x n) :=
            mul_le_mul_of_nonneg_right hpow1 dist_nonneg
          _ = dist (y n) (x n) := one_mul _
          _ ≤ η := hyn.le
      have hle2 : (∑ _n ∈ s, η) < ε / 2 := by
        simp only [Finset.sum_const, nsmul_eq_mul, η]
        have hden : (0 : ℝ) < 2 * ((s.card : ℝ) + 1) := by positivity
        rw [mul_div_assoc', div_lt_iff₀ hden]
        nlinarith
      exact lt_of_le_of_lt hle1 hle2
    have htail : (∑' n : ↥(s : Set ℤ)ᶜ, (1 / 2 : ℝ) ^ (n : ℤ).natAbs * dist (y n) (x n)) ≤
        ∑' n : ↥(s : Set ℤ)ᶜ, (1 / 2 : ℝ) ^ (n : ℤ).natAbs * M := by
      refine Summable.tsum_le_tsum (fun n => ?_)
        ((summable_weighted_term y x).subtype _) (hsumM.subtype _)
      exact mul_le_mul_of_nonneg_left (hCM _ _) (by positivity)
    linarith

end WeightedMetric

end OMA.P332191_c2

theorem OMA.solution : type_of% @OMA.S_mo_332191_c2.main :=
  ⟨OMA.P332191_c2.part1, OMA.P332191_c2.part2, OMA.P332191_c2.part3, OMA.P332191_c2.part4⟩
