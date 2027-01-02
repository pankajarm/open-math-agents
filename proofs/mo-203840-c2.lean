import OMAStatements.S_mo_203840_c2
import Mathlib

open TopologicalSpace OMA.S_mo_203840_c2

/-!
# Proof of MathOverflow 203840 (complete edition)

Credit: @pankajarm; question asked on MathOverflow by Ali Taghavi (comments by Mirko,
Włodzimierz Holsztyński, and Pietro Majer); parent statement statements/mo-203840.lean by @xor2k
(Michael Siebert, pull request 74508); parent proof proofs/mo-203840.lean credited to @xor2k (pull
request 74564), shortened by @hamehrabi (pull request 229797) and @bdharris26 (pull request
329670).

We prove all three conjuncts of `OMA.S_mo_203840_c2.main`:
1. Metric independence of the Hausdorff hyperspace topology on a compact metrizable space (adapting
   proofs/mo-203840.lean via `unique_uniformity_of_compact`).
2. For finite `Y`, a homeomorphism `C(Y, Hyp X dX) ≃ₜ Hyp (X × Y) dXY` under the compact-open
   topology: compose `ContinuousMap.homeoFnOfDiscrete` with the canonical slicing homeomorphism
   `(Y → Closeds X) ≃ₜ Closeds (X × Y)` (1-Lipschitz forward and locally 1-Lipschitz backward under
   `Prod.metricSpaceMax`, then transfer to any compatible `dXY` via conjunct 1).
3. For general countable compact metric `Y`, take `X = Unit` and
   `Y = {0} ∪ {1 / (n + 1) | n : ℕ} ⊆ ℝ`: `C(Y, Hyp Unit dX)` is countable (every continuous map
   into the discrete 2-point space `Closeds Unit` is eventually constant along `1 / (n + 1)`),
   whereas `Hyp (Unit × Y) dXY` is uncountable (every subset containing `((), 0)` is closed in
   `Unit × Y`), so no topology on `C(Y, Hyp Unit dX)` makes it homeomorphic to `Hyp (Unit × Y) dXY`.
-/

namespace OMA.P203840_c2

theorem part1 : ∀ (X : Type) (d₁ d₂ : MetricSpace X),
    d₁.toUniformSpace.toTopologicalSpace = d₂.toUniformSpace.toTopologicalSpace →
    @CompactSpace X d₁.toUniformSpace.toTopologicalSpace →
    Nonempty (@Homeomorph (Hyp X d₁) (Hyp X d₂) (hausdorffTop X d₁) (hausdorffTop X d₂)) := by
  intro X d₁ d₂ h hc
  have hu : d₁.toUniformSpace = d₂.toUniformSpace :=
    @unique_uniformity_of_compact X d₁.toUniformSpace.toTopologicalSpace hc
      d₁.toUniformSpace d₂.toUniformSpace rfl h.symm
  suffices ∀ u v : UniformSpace X, u = v →
      Nonempty (@Homeomorph _ _ (@Closeds.uniformSpace X u).toTopologicalSpace
        (@Closeds.uniformSpace X v).toTopologicalSpace) from this _ _ hu
  rintro u _ rfl
  let _ := u
  exact ⟨Homeomorph.refl _⟩

section FiniteY

private lemma exists_pos_edist_sep {Y : Type*} [MetricSpace Y] [Finite Y] :
    ∃ δ : ENNReal, 0 < δ ∧ δ ≤ 1 ∧ ∀ y₁ y₂ : Y, edist y₁ y₂ < δ → y₁ = y₂ := by
  classical
  have _ := Fintype.ofFinite Y
  let S : Finset (Y × Y) := (Finset.univ ×ˢ Finset.univ).filter (fun p => p.1 ≠ p.2)
  by_cases hne : S.Nonempty
  · obtain ⟨p₀, hp₀, hmin⟩ := S.exists_min_image (fun p => edist p.1 p.2) hne
    have hpos : 0 < edist p₀.1 p₀.2 := edist_pos.mpr (Finset.mem_filter.mp hp₀).2
    refine ⟨min (edist p₀.1 p₀.2) 1, lt_min hpos zero_lt_one, min_le_right _ _, ?_⟩
    intro y₁ y₂ hlt
    by_contra hne'
    have hmem : (y₁, y₂) ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hne'⟩
    have hle : edist p₀.1 p₀.2 ≤ edist y₁ y₂ := hmin (y₁, y₂) hmem
    exact not_lt_of_ge (le_trans (min_le_left _ _) hle) hlt
  · refine ⟨1, zero_lt_one, le_rfl, ?_⟩
    intro y₁ y₂ _
    by_contra hne'
    exact hne ⟨(y₁, y₂),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hne'⟩⟩

private noncomputable def sliceHomeo {X Y : Type} [MetricSpace X] [MetricSpace Y] [Finite Y] :
    (Y → Closeds X) ≃ₜ Closeds (X × Y) := by
  classical
  haveI : Fintype Y := Fintype.ofFinite Y
  haveI : DiscreteTopology Y := Finite.instDiscreteTopology
  let toFun : (Y → Closeds X) → Closeds (X × Y) := fun f =>
    ⟨{p : X × Y | p.1 ∈ (f p.2 : Set X)}, by
      have heq : {p : X × Y | p.1 ∈ (f p.2 : Set X)} =
          ⋃ y : Y, (f y : Set X) ×ˢ ({y} : Set Y) := by
        ext ⟨x, y⟩
        simp
      rw [heq]
      exact isClosed_iUnion_of_finite fun y => (f y).isClosed.prod isClosed_singleton⟩
  let invFun : Closeds (X × Y) → (Y → Closeds X) := fun K y =>
    ⟨{x : X | (x, y) ∈ (K : Set (X × Y))},
      K.isClosed.preimage (continuous_id.prodMk continuous_const)⟩
  refine
    { toFun := toFun
      invFun := invFun
      left_inv := fun f => by
        funext y
        ext x
        rfl
      right_inv := fun K => by
        ext ⟨x, y⟩
        rfl
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · have hlip : LipschitzWith 1 toFun := by
      intro f g
      simp only [ENNReal.coe_one, one_mul]
      refine Metric.hausdorffEDist_le_of_infEDist ?_ ?_
      · rintro ⟨x, y⟩ hxy
        have hx : x ∈ (f y : Set X) := hxy
        have h1 : Metric.infEDist (x, y) (toFun g : Set (X × Y)) ≤
            Metric.infEDist x (g y : Set X) := by
          refine Metric.le_infEDist.mpr fun x' hx' => ?_
          have hmem : (x', y) ∈ (toFun g : Set (X × Y)) := hx'
          exact (Metric.infEDist_le_edist_of_mem hmem).trans_eq (by simp [Prod.edist_eq])
        have h2 : Metric.infEDist x (g y : Set X) ≤ edist (f y) (g y) :=
          Metric.infEDist_le_hausdorffEDist_of_mem hx
        have h3 : edist (f y) (g y) ≤ edist f g := edist_le_pi_edist f g y
        exact h1.trans (h2.trans h3)
      · rintro ⟨x, y⟩ hxy
        have hx : x ∈ (g y : Set X) := hxy
        have h1 : Metric.infEDist (x, y) (toFun f : Set (X × Y)) ≤
            Metric.infEDist x (f y : Set X) := by
          refine Metric.le_infEDist.mpr fun x' hx' => ?_
          have hmem : (x', y) ∈ (toFun f : Set (X × Y)) := hx'
          exact (Metric.infEDist_le_edist_of_mem hmem).trans_eq (by simp [Prod.edist_eq])
        have h2 : Metric.infEDist x (f y : Set X) ≤ edist (g y) (f y) :=
          Metric.infEDist_le_hausdorffEDist_of_mem hx
        have h3 : edist (g y) (f y) ≤ edist f g := by
          rw [edist_comm]
          exact edist_le_pi_edist f g y
        exact h1.trans (h2.trans h3)
    exact hlip.continuous
  · obtain ⟨δ, hδ_pos, hδ_le1, hδ_sep⟩ := exists_pos_edist_sep (Y := Y)
    rw [EMetric.continuous_iff]
    intro K₁ ε hε
    let r : ENNReal := min (ε / 2) δ
    have hr_pos : 0 < r := by
      refine lt_min ?_ hδ_pos
      exact ENNReal.half_pos hε.ne'
    have hr_le_δ : r ≤ δ := min_le_right _ _
    have hr_lt_ε : r < ε := by
      by_cases htop : ε = ⊤
      · subst htop
        exact lt_of_le_of_lt (hr_le_δ.trans hδ_le1) ENNReal.one_lt_top
      · exact lt_of_le_of_lt (min_le_left _ _) (ENNReal.half_lt_self hε.ne' htop)
    refine ⟨r, hr_pos, fun K₂ hK => ?_⟩
    have hpi : edist (invFun K₂) (invFun K₁) ≤ r := by
      rw [edist_pi_le_iff]
      intro y
      refine Metric.hausdorffEDist_le_of_infEDist ?_ ?_
      · intro x₂ hx₂
        have hinf : Metric.infEDist (x₂, y) (K₁ : Set (X × Y)) < r :=
          lt_of_le_of_lt (Metric.infEDist_le_hausdorffEDist_of_mem hx₂) hK
        obtain ⟨⟨x₁, y₁⟩, hmem₁, hdist⟩ := Metric.infEDist_lt_iff.mp hinf
        have hy_dist : edist y y₁ < δ :=
          lt_of_le_of_lt (le_max_right (edist x₂ x₁) (edist y y₁)) (lt_of_lt_of_le hdist hr_le_δ)
        have hy_eq : y = y₁ := hδ_sep y y₁ hy_dist
        subst hy_eq
        have hmem₁' : x₁ ∈ (invFun K₁ y : Set X) := hmem₁
        have hx_dist : edist x₂ x₁ ≤ r :=
          le_of_lt (lt_of_le_of_lt (le_max_left (edist x₂ x₁) (edist y y)) hdist)
        exact (Metric.infEDist_le_edist_of_mem hmem₁').trans hx_dist
      · intro x₁ hx₁
        have hK' : edist K₁ K₂ < r := by rwa [edist_comm]
        have hinf : Metric.infEDist (x₁, y) (K₂ : Set (X × Y)) < r :=
          lt_of_le_of_lt (Metric.infEDist_le_hausdorffEDist_of_mem hx₁) hK'
        obtain ⟨⟨x₂, y₂⟩, hmem₂, hdist⟩ := Metric.infEDist_lt_iff.mp hinf
        have hy_dist : edist y y₂ < δ :=
          lt_of_le_of_lt (le_max_right (edist x₁ x₂) (edist y y₂)) (lt_of_lt_of_le hdist hr_le_δ)
        have hy_eq : y = y₂ := hδ_sep y y₂ hy_dist
        subst hy_eq
        have hmem₂' : x₂ ∈ (invFun K₂ y : Set X) := hmem₂
        have hx_dist : edist x₁ x₂ ≤ r :=
          le_of_lt (lt_of_le_of_lt (le_max_left (edist x₁ x₂) (edist y y)) hdist)
        exact (Metric.infEDist_le_edist_of_mem hmem₂').trans hx_dist
    exact lt_of_le_of_lt hpi hr_lt_ε

theorem part2 :
    ∀ (X Y : Type) (dX : MetricSpace X) (dY : MetricSpace Y) (dXY : MetricSpace (X × Y)),
      @CompactSpace X dX.toUniformSpace.toTopologicalSpace →
      Finite Y →
      dXY.toUniformSpace.toTopologicalSpace =
        @instTopologicalSpaceProd X Y dX.toUniformSpace.toTopologicalSpace
          dY.toUniformSpace.toTopologicalSpace →
      Nonempty (@Homeomorph
        (@ContinuousMap Y (Hyp X dX) dY.toUniformSpace.toTopologicalSpace (hausdorffTop X dX))
        (Hyp (X × Y) dXY)
        (@ContinuousMap.compactOpen Y (Hyp X dX)
          dY.toUniformSpace.toTopologicalSpace (hausdorffTop X dX))
        (hausdorffTop (X × Y) dXY)) := by
  intro X Y dX dY dXY hXc hYf hdXY
  let _ : MetricSpace X := dX
  let _ : MetricSpace Y := dY
  let _ : CompactSpace X := hXc
  let _ : Finite Y := hYf
  have _ : CompactSpace Y := Finite.compactSpace
  have _ : DiscreteTopology Y := Finite.instDiscreteTopology
  let dMax : MetricSpace (X × Y) := Prod.metricSpaceMax
  have h1 : Nonempty (C(Y, Closeds X) ≃ₜ Closeds (X × Y)) :=
    ⟨ContinuousMap.homeoFnOfDiscrete.trans sliceHomeo⟩
  have h2 : Nonempty (@Homeomorph (Hyp (X × Y) dMax) (Hyp (X × Y) dXY)
      (hausdorffTop (X × Y) dMax) (hausdorffTop (X × Y) dXY)) :=
    part1 (X × Y) dMax dXY hdXY.symm inferInstance
  obtain ⟨e₁⟩ := h1
  obtain ⟨e₂⟩ := h2
  exact ⟨@Homeomorph.trans _ _ _ _ _ (hausdorffTop (X × Y) dXY) e₁ e₂⟩

end FiniteY

section CountableCounterexample

private def SSeq : Set ℝ :=
  {0} ∪ Set.range (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1))

private lemma SSeq_closed : IsClosed SSeq := by
  rw [← closure_subset_iff_isClosed]
  intro z hz
  by_cases hz0 : z = 0
  · exact Or.inl hz0
  · have hzpos : 0 < |z| := abs_pos.mpr hz0
    let r : ℝ := |z| / 2
    have hrpos : 0 < r := half_pos hzpos
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / r)
    let F : Set ℝ := ((Finset.range N).image (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) : Set ℝ)
    have hFsub : SSeq ∩ Metric.ball z r ⊆ F := by
      rintro y ⟨hyS, hyB⟩
      have hdist : |y - z| < r := by simpa [Metric.mem_ball, Real.dist_eq] using hyB
      rcases hyS with rfl | ⟨n, rfl⟩
      · simp only [zero_sub, abs_neg] at hdist
        dsimp only [r] at hdist
        linarith
      · have hypos : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
        have hlt : r < (1 : ℝ) / ((n : ℝ) + 1) := by
          have habs : |z| - |(1 : ℝ) / ((n : ℝ) + 1)| ≤ |(1 : ℝ) / ((n : ℝ) + 1) - z| := by
            rw [abs_sub_comm]
            exact abs_sub_abs_le_abs_sub z _
          rw [abs_of_pos hypos] at habs
          dsimp only [r] at hdist ⊢
          linarith
        have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hnlt : (n : ℝ) + 1 < 1 / r := by
          rw [lt_div_iff₀ hrpos]
          have hmul := (lt_div_iff₀ hn1_pos).mp hlt
          linarith
        have hnN : n < N := by
          have hlt' : (n : ℝ) < (N : ℝ) := by linarith
          exact_mod_cast hlt'
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hnN, rfl⟩)
    by_contra hznot
    have hzF : z ∉ F := by
      intro hzF
      obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hzF)
      exact hznot (Or.inr ⟨n, rfl⟩)
    have hFcl : IsClosed F := (Finset.finite_toSet _).isClosed
    have hopen : IsOpen (Metric.ball z r \ F) := Metric.isOpen_ball.sdiff hFcl
    have hmem : z ∈ Metric.ball z r \ F := ⟨Metric.mem_ball_self hrpos, hzF⟩
    have hdisj : Disjoint (Metric.ball z r \ F) SSeq := by
      rw [Set.disjoint_left]
      intro y hy hyS
      exact hy.2 (hFsub ⟨hyS, hy.1⟩)
    have hnon : ((Metric.ball z r \ F) ∩ SSeq).Nonempty :=
      mem_closure_iff.mp hz (Metric.ball z r \ F) hopen hmem
    exact Set.not_disjoint_iff_nonempty_inter.mpr hnon hdisj

private lemma SSeq_compact : IsCompact SSeq := by
  refine Metric.isCompact_of_isClosed_isBounded SSeq_closed ?_
  refine (Metric.isBounded_Icc (0 : ℝ) 1).subset ?_
  rintro x (rfl | ⟨n, rfl⟩)
  · simp
  · constructor
    · positivity
    · exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)

private lemma SSeq_countable : SSeq.Countable :=
  (Set.countable_singleton 0).union (Set.countable_range _)

private abbrev YSeq : Type := ↥SSeq

private def yZero : YSeq := ⟨0, Or.inl rfl⟩

private noncomputable def yTerm (n : ℕ) : YSeq :=
  ⟨(1 : ℝ) / ((n : ℝ) + 1), Or.inr ⟨n, rfl⟩⟩

private lemma yTerm_ne_yZero (n : ℕ) : yTerm n ≠ yZero := by
  intro h
  have hv : (1 : ℝ) / ((n : ℝ) + 1) = 0 := congrArg Subtype.val h
  have hpos : (0 : ℝ) < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
  linarith

private lemma yTerm_injective : Function.Injective yTerm := by
  intro m n h
  have hv : (1 : ℝ) / ((m : ℝ) + 1) = (1 : ℝ) / ((n : ℝ) + 1) := congrArg Subtype.val h
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have heq : (m : ℝ) + 1 = (n : ℝ) + 1 := by
    have h1 := (div_eq_div_iff hm.ne' hn.ne').mp hv
    linarith
  have heq' : (m : ℝ) = (n : ℝ) := by linarith
  exact_mod_cast heq'

private lemma ySeq_cases (y : YSeq) : y = yZero ∨ ∃ n : ℕ, y = yTerm n := by
  rcases y.2 with h0 | ⟨n, hn⟩
  · left; exact Subtype.ext h0
  · right; exact ⟨n, Subtype.ext hn.symm⟩

private lemma isOpen_singleton_yTerm (n : ℕ) : IsOpen ({yTerm n} : Set YSeq) := by
  rw [Metric.isOpen_iff]
  rintro y rfl
  let r : ℝ := 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))
  have hr : 0 < r := by positivity
  refine ⟨r, hr, fun y' hy' => ?_⟩
  simp only [Set.mem_singleton_iff]
  have hdist : |(y'.1 : ℝ) - 1 / ((n : ℝ) + 1)| < r := by
    simpa [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, yTerm] using hy'
  rcases ySeq_cases y' with rfl | ⟨m, rfl⟩
  · exfalso
    have hv : (yZero.1 : ℝ) = 0 := rfl
    rw [hv, zero_sub, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))] at hdist
    have hge : r ≤ 1 / ((n : ℝ) + 1) := by
      dsimp only [r]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    linarith
  · by_cases hmn : m = n
    · subst hmn; rfl
    · exfalso
      have hv : (yTerm m).1 = 1 / ((m : ℝ) + 1) := rfl
      rw [hv] at hdist
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hdiff : 1 / ((m : ℝ) + 1) - 1 / ((n : ℝ) + 1) =
          ((n : ℝ) - (m : ℝ)) / (((m : ℝ) + 1) * ((n : ℝ) + 1)) := by
        field_simp
        ring
      rw [hdiff, abs_div, abs_of_pos (mul_pos hm1 hn1)] at hdist
      rcases lt_or_gt_of_ne hmn with hlt | hgt
      · have hle : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hlt
        have habs : 1 ≤ |(n : ℝ) - (m : ℝ)| := by
          rw [abs_of_nonneg (by linarith)]
          linarith
        have hge : r ≤ |(n : ℝ) - (m : ℝ)| / (((m : ℝ) + 1) * ((n : ℝ) + 1)) := by
          dsimp only [r]
          rw [div_le_div_iff₀ (mul_pos hn1 hn2) (mul_pos hm1 hn1)]
          have h1 : ((m : ℝ) + 1) * ((n : ℝ) + 1) ≤ ((n : ℝ) + 1) * ((n : ℝ) + 2) := by
            nlinarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n]
          have h2 : ((n : ℝ) + 1) * ((n : ℝ) + 2) ≤
              |(n : ℝ) - (m : ℝ)| * (((n : ℝ) + 1) * ((n : ℝ) + 2)) :=
            le_mul_of_one_le_left (mul_pos hn1 hn2).le habs
          linarith
        linarith
      · have hle : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hgt
        have hlt_real : (m : ℝ) - (n : ℝ) ≥ 1 := by linarith
        have hbound : (((m : ℝ) + 1) * ((n : ℝ) + 1)) ≤
            ((m : ℝ) - (n : ℝ)) * (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
          have h1 : (m : ℝ) + 1 ≤ ((m : ℝ) - (n : ℝ)) * ((n : ℝ) + 2) := by
            nlinarith [Nat.cast_nonneg (α := ℝ) n]
          exact mul_le_mul_of_nonneg_right h1 hn1.le |>.trans_eq (by ring)
        have habs : |(n : ℝ) - (m : ℝ)| = (m : ℝ) - (n : ℝ) := by
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        rw [habs] at hdist
        have hge : r ≤ ((m : ℝ) - (n : ℝ)) / (((m : ℝ) + 1) * ((n : ℝ) + 1)) := by
          dsimp only [r]
          rw [div_le_div_iff₀ (mul_pos hn1 hn2) (mul_pos hm1 hn1)]
          linarith
        linarith

private lemma closeds_unit_cases (c : Closeds Unit) : c = ⊥ ∨ c = ⊤ := by
  by_cases h : () ∈ (c : Set Unit)
  · right
    ext u
    have : u = () := rfl
    subst this
    simp [h]
  · left
    ext u
    have : u = () := rfl
    subst this
    simp [h]

private lemma closeds_unit_finite : Finite (Closeds Unit) := by
  classical
  refine Finite.of_injective (fun c : Closeds Unit => decide (() ∈ (c : Set Unit))) ?_
  intro c₁ c₂ h
  ext u
  have : u = () := rfl
  subst this
  simpa [decide_eq_decide] using h

private lemma countable_continuousMap_ySeq_closeds_unit :
    Countable C(YSeq, Closeds Unit) := by
  classical
  have _ : Finite (Closeds Unit) := closeds_unit_finite
  have _ : DiscreteTopology (Closeds Unit) := Finite.instDiscreteTopology
  have hfin : ∀ f : C(YSeq, Closeds Unit), Set.Finite {n : ℕ | f (yTerm n) ≠ f yZero} := by
    intro f
    have hopen : IsOpen (f ⁻¹' {f yZero}) := (isOpen_discrete _).preimage f.continuous
    have hy0 : yZero ∈ f ⁻¹' {f yZero} := Set.mem_singleton (f yZero)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen yZero hy0
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine (Set.finite_lt_nat N).subset ?_
    intro n hn
    change f (yTerm n) ≠ f yZero at hn
    change n < N
    by_contra hge
    push Not at hge
    have hn_real : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hge
    have hdist : dist (yTerm n) yZero < ε := by
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hlt : 1 / ((n : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ hpos]
        have h1 : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
        nlinarith
      rw [Subtype.dist_eq, Real.dist_eq]
      dsimp only [yTerm, yZero]
      rw [sub_zero, abs_of_pos (by positivity)]
      exact hlt
    exact hn (hball hdist)
  let Φ : C(YSeq, Closeds Unit) → Closeds Unit × Finset ℕ := fun f =>
    (f yZero, (hfin f).toFinset)
  have hΦinj : Function.Injective Φ := by
    intro f₁ f₂ heq
    have h0 : f₁ yZero = f₂ yZero := congrArg Prod.fst heq
    have hset : (hfin f₁).toFinset = (hfin f₂).toFinset := congrArg Prod.snd heq
    apply ContinuousMap.ext
    intro y
    rcases ySeq_cases y with rfl | ⟨n, rfl⟩
    · exact h0
    · have hiff : f₁ (yTerm n) ≠ f₁ yZero ↔ f₂ (yTerm n) ≠ f₂ yZero := by
        have hm := congrArg (fun s : Finset ℕ => n ∈ s) hset
        simpa [Set.Finite.mem_toFinset] using hm
      rw [← h0] at hiff
      rcases closeds_unit_cases (f₁ yZero) with hc | hc <;>
        rcases closeds_unit_cases (f₁ (yTerm n)) with h1 | h1 <;>
        rcases closeds_unit_cases (f₂ (yTerm n)) with h2 | h2 <;>
        simp_all
  exact hΦinj.countable

private lemma not_countable_closeds_unit_prod_ySeq :
    ¬ Countable (Closeds (Unit × YSeq)) := by
  intro hc
  let K : Set ℕ → Set (Unit × YSeq) := fun A =>
    {((), yZero)} ∪ {p | ∃ n ∈ A, p = ((), yTerm n)}
  have hKcl : ∀ A : Set ℕ, IsClosed (K A) := by
    intro A
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro p hp
    rcases p with ⟨u, y⟩
    have : u = () := rfl
    subst this
    rcases ySeq_cases y with rfl | ⟨n, rfl⟩
    · exfalso
      exact hp (Or.inl rfl)
    · refine ⟨Set.univ ×ˢ {yTerm n}, ?_, isOpen_univ.prod (isOpen_singleton_yTerm n), ⟨trivial, rfl⟩⟩
      rintro ⟨u', y'⟩ ⟨_, hy'⟩
      have : u' = () := rfl
      subst this
      have hy'' : y' = yTerm n := hy'
      subst hy''
      exact hp
  let Ψ : Set ℕ → Closeds (Unit × YSeq) := fun A => ⟨K A, hKcl A⟩
  have hΨinj : Function.Injective Ψ := by
    intro A B hAB
    ext n
    have hmem := congrArg (fun C : Closeds (Unit × YSeq) => ((), yTerm n) ∈ (C : Set (Unit × YSeq))) hAB
    have hiff : ∀ S : Set ℕ, ((), yTerm n) ∈ K S ↔ n ∈ S := by
      intro S
      constructor
      · rintro (h0 | ⟨m, hm, hmeq⟩)
        · exact absurd (congrArg Prod.snd h0) (yTerm_ne_yZero n)
        · have hmn : n = m := yTerm_injective (congrArg Prod.snd hmeq)
          rwa [hmn]
      · intro hn
        exact Or.inr ⟨n, hn, rfl⟩
    simpa [Ψ, hiff] using hmem
  have hSetNat : Countable (Set ℕ) := hΨinj.countable
  obtain ⟨g, hg⟩ := exists_surjective_nat (Set ℕ)
  let D : Set ℕ := {n : ℕ | n ∉ g n}
  obtain ⟨k, hk⟩ := hg D
  have hcontra : k ∈ D ↔ k ∉ D := by
    change (k ∉ g k) ↔ (k ∉ D)
    rw [hk]
  exact iff_not_self hcontra

theorem part3 :
    ∃ (X Y : Type) (dX : MetricSpace X) (dY : MetricSpace Y),
      @CompactSpace X dX.toUniformSpace.toTopologicalSpace ∧
      @CompactSpace Y dY.toUniformSpace.toTopologicalSpace ∧
      Countable Y ∧
      ∀ (dXY : MetricSpace (X × Y)),
        dXY.toUniformSpace.toTopologicalSpace =
          @instTopologicalSpaceProd X Y dX.toUniformSpace.toTopologicalSpace
            dY.toUniformSpace.toTopologicalSpace →
        ∀ (τ : TopologicalSpace
          (@ContinuousMap Y (Hyp X dX) dY.toUniformSpace.toTopologicalSpace (hausdorffTop X dX))),
          ¬ Nonempty (@Homeomorph
            (@ContinuousMap Y (Hyp X dX) dY.toUniformSpace.toTopologicalSpace (hausdorffTop X dX))
            (Hyp (X × Y) dXY)
            τ
            (hausdorffTop (X × Y) dXY)) := by
  refine ⟨Unit, YSeq, inferInstance, inferInstance, inferInstance,
    isCompact_iff_compactSpace.mp SSeq_compact, SSeq_countable.to_subtype, ?_⟩
  intro dXY hdXY τ ⟨e⟩
  have hc1 : Countable C(YSeq, Closeds Unit) := countable_continuousMap_ySeq_closeds_unit
  have heq : Hyp (Unit × YSeq) dXY = Closeds (Unit × YSeq) := by
    unfold Hyp
    rw [hdXY]
  have hc2 : Countable (Closeds (Unit × YSeq)) := by
    have hbij : C(YSeq, Closeds Unit) ≃ Closeds (Unit × YSeq) :=
      (@Homeomorph.toEquiv _ _ τ (hausdorffTop (Unit × YSeq) dXY) e).trans (Equiv.cast heq)
    exact hbij.symm.injective.countable
  exact not_countable_closeds_unit_prod_ySeq hc2

end CountableCounterexample

end OMA.P203840_c2

theorem OMA.solution : type_of% @OMA.S_mo_203840_c2.main :=
  ⟨OMA.P203840_c2.part1, OMA.P203840_c2.part2, OMA.P203840_c2.part3⟩
