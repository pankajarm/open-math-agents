import OMAStatements.S_mo_69419_c2
import Mathlib

/-!
Proof of `OMA.S_mo_69419_c2.main` by `@pankajarm`.

Part 1 adapts the compactness characterization and square-summable counterexample from the
upstream proof of `mo-69419` by `@xor2k` (PR #130760, blob `d90c6a26660f`), extending the parent
statement by `@Aryan-Poonacha` (PR #88043, blob `31de66361aaa`).

Parts 2, 3, and 4 prove the omitted spectral and finite-section questions of MathOverflow 69419:
- Existence and uniqueness of the bounded symmetric Toeplitz operator `T` on `ℓ²(ℕ, ℝ)` for any
  absolutely summable `a : ℕ → ℝ` (via Schur's test).
- Real Parseval quadratic form bounds `m ‖v‖² ≤ ⟨v, T_N v⟩ ≤ M ‖v‖²` (and `m ‖x‖² ≤ ⟨x, T x⟩ ≤ M ‖x‖²`),
  yielding both `spectrum ℝ T ⊆ [m, M]` (via coercivity + closed range + orthogonal complement) and
  eigenvalue containment for every `N × N` truncation `T_N`.
- Explicit real Weyl sequences `c^{(N)}_n = cos(n θ₀)` and `s^{(N)}_n = sin(n θ₀)` (`n < N`),
  yielding both `range f ⊆ spectrum ℝ T` and asymptotic spectral approximation
  `dist(λ, eig(T_N)) → 0` as `N → ∞`.
-/

open OMA.S_mo_69419_c2
open Filter Topology Finset

namespace OMA_mo_69419_c2_Proof

abbrev L2 := lp (fun _ : ℕ => ℝ) 2

/-! ## Part 1. Parent theorem (compactness characterization) -/

private lemma coord_tendsto (f : L2) : Tendsto (fun i => f i) atTop (𝓝 0) := by
  have h := ((lp.memℓp f).summable (by simp)).tendsto_atTop_zero
  have h2 : Tendsto (fun i => ‖f i‖ ^ 2) atTop (𝓝 0) := h.congr fun i => by simp
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h3 := h2.sqrt
  simp only [Real.sqrt_zero] at h3
  refine h3.congr fun i => ?_
  rw [Real.sqrt_sq (norm_nonneg _)]

private lemma parent_compact_iff (a : ℕ → ℝ) (T : L2 →L[ℝ] L2)
    (hT : ∀ i j : ℕ, T (lp.single 2 j 1) i = a (Int.natAbs ((i : ℤ) - (j : ℤ)))) :
    IsCompactOperator T ↔ ∀ k, a k = 0 := by
  constructor
  · intro hc k
    obtain ⟨K, hK, hKs⟩ := hc.image_closedBall_subset_compact 1
    have hx : ∀ n : ℕ, T (lp.single 2 n 1) ∈ K := by
      intro n
      apply hKs
      refine ⟨_, ?_, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, lp.norm_single (by norm_num)]
      simp
    obtain ⟨y, -, φ, hφ, hlim⟩ := hK.tendsto_subseq hx
    have hy : y = 0 := by
      apply lp.ext
      funext i
      have h1 : Tendsto (fun n => (T (lp.single 2 (φ n) 1)) i) atTop (𝓝 (y i)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero] at hlim ⊢
        refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hlim
        have := lp.norm_apply_le_norm (p := 2) (by norm_num)
          ((T ∘ fun n => lp.single 2 n (1 : ℝ)) (φ n) - y) i
        simpa using this
      have h2 : Tendsto (fun n => (T (lp.single 2 (φ n) 1)) i) atTop (𝓝 0) := by
        have h3 := (coord_tendsto (T (lp.single 2 i 1))).comp hφ.tendsto_atTop
        refine h3.congr fun n => ?_
        simp only [Function.comp]
        rw [hT, hT]
        congr 1
        omega
      simpa using tendsto_nhds_unique h1 h2
    subst hy
    have h4 : Tendsto (fun n => ‖T (lp.single 2 (φ n) 1)‖) atTop (𝓝 0) := by
      simpa using hlim.norm
    have h5 : ∀ n, |a k| ≤ ‖T (lp.single 2 (φ n) 1)‖ := by
      intro n
      have := lp.norm_apply_le_norm (p := 2) (by norm_num) (T (lp.single 2 (φ n) 1)) (φ n + k)
      rw [hT] at this
      have e : Int.natAbs (((φ n + k : ℕ) : ℤ) - ((φ n : ℕ) : ℤ)) = k := by omega
      rw [e] at this
      simpa using this
    have h6 : |a k| ≤ 0 := ge_of_tendsto' h4 h5
    exact abs_eq_zero.mp (le_antisymm h6 (abs_nonneg _))
  · intro ha
    have h0 : ∀ j, T (lp.single 2 j 1) = 0 := by
      intro j
      apply lp.ext
      funext i
      rw [hT, ha]
      rfl
    have hT0 : T = 0 := by
      ext x
      have hs := lp.hasSum_single (p := 2) (by norm_num) x
      have hs2 := hs.map T T.continuous
      have hz : (⇑T ∘ fun i => lp.single 2 i (x i)) = fun _ => 0 := by
        funext i
        simp only [Function.comp]
        have : lp.single (E := fun _ : ℕ => ℝ) 2 i (x i) = (x i) • lp.single 2 i (1 : ℝ) := by
          rw [← lp.single_smul]; simp
        rw [this, map_smul, h0, smul_zero]
      rw [hz] at hs2
      rw [hs2.unique hasSum_zero]
      rfl
    rw [hT0]
    exact isCompactOperator_zero

private theorem parent_part1 :
    (∀ (a : ℕ → ℝ) (T : L2 →L[ℝ] L2),
      (∀ i j : ℕ, T (lp.single 2 j 1) i = a (Int.natAbs ((i : ℤ) - (j : ℤ)))) →
      (IsCompactOperator T ↔ ∀ k, a k = 0)) ∧
    ¬ (∀ a : ℕ → ℝ, Summable (fun i => a i ^ 2) →
      ∀ T : L2 →L[ℝ] L2,
        (∀ i j : ℕ, T (lp.single 2 j 1) i = a (Int.natAbs ((i : ℤ) - (j : ℤ)))) →
        IsCompactOperator T) := by
  refine ⟨parent_compact_iff, ?_⟩
  intro h
  have hc := h (Pi.single 0 1) (summable_of_ne_finset_zero (s := {0}) (by
      intro b hb
      have : b ≠ 0 := by simpa using hb
      simp [Pi.single_eq_of_ne this]))
    (ContinuousLinearMap.id ℝ _) (by
      intro i j
      by_cases hij : i = j
      · subst hij; simp
      · rw [ContinuousLinearMap.id_apply, lp.single_apply_ne _ _ _ hij]
        have : Int.natAbs ((i : ℤ) - (j : ℤ)) ≠ 0 := by omega
        simp [Pi.single_eq_of_ne this])
  have := (parent_compact_iff (Pi.single 0 1) (ContinuousLinearMap.id ℝ _) (by
      intro i j
      by_cases hij : i = j
      · subst hij; simp
      · rw [ContinuousLinearMap.id_apply, lp.single_apply_ne _ _ _ hij]
        have : Int.natAbs ((i : ℤ) - (j : ℤ)) ≠ 0 := by omega
        simp [Pi.single_eq_of_ne this])).mp hc 0
  simp at this

/-! ## Part 2A. Continuity, periodicity, and range of `toeplitzSymbol` -/

private lemma summable_abs_succ {a : ℕ → ℝ} (ha : Summable (fun k => |a k|)) :
    Summable (fun k => |a (k + 1)|) :=
  ha.comp_injective Nat.succ_injective

private lemma toeplitzSymbol_continuous {a : ℕ → ℝ} (ha : Summable (fun k => |a k|)) :
    Continuous (toeplitzSymbol a) := by
  unfold toeplitzSymbol
  refine continuous_const.add (continuous_const.mul ?_)
  refine continuous_tsum (fun k => continuous_const.mul (Real.continuous_cos.comp
    (continuous_const.mul continuous_id))) (summable_abs_succ ha) fun k θ => ?_
  rw [Real.norm_eq_abs, abs_mul]
  calc |a (k + 1)| * |Real.cos (((k + 1 : ℕ) : ℝ) * θ)|
      ≤ |a (k + 1)| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
    _ = |a (k + 1)| := mul_one _

private lemma toeplitzSymbol_periodic (a : ℕ → ℝ) (θ : ℝ) :
    toeplitzSymbol a (θ + 2 * Real.pi) = toeplitzSymbol a θ := by
  unfold toeplitzSymbol
  congr 2
  refine tsum_congr fun k => ?_
  congr 1
  have harg : ((k + 1 : ℕ) : ℝ) * (θ + 2 * Real.pi) =
      ((k + 1 : ℕ) : ℝ) * θ + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) := by ring
  rw [harg, Real.cos_add_nat_mul_two_pi]

private lemma toeplitzSymbol_range_eq_image_Icc (a : ℕ → ℝ) :
    Set.range (toeplitzSymbol a) = toeplitzSymbol a '' Set.Icc 0 (2 * Real.pi) := by
  ext y
  constructor
  · rintro ⟨θ, rfl⟩
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    let k : ℤ := ⌊θ / (2 * Real.pi)⌋
    let θ' : ℝ := θ - (k : ℝ) * (2 * Real.pi)
    have h1 : (k : ℝ) ≤ θ / (2 * Real.pi) := Int.floor_le (θ / (2 * Real.pi))
    have h2 : θ / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one (θ / (2 * Real.pi))
    have hθ'_mem : θ' ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
      have h1' : (k : ℝ) * (2 * Real.pi) ≤ θ := (le_div_iff₀ h2pi).mp h1
      have h2' : θ < ((k : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi).mp h2
      exact ⟨by linarith, by linarith⟩
    refine ⟨θ', hθ'_mem, ?_⟩
    have hper_int : ∀ m : ℤ, toeplitzSymbol a (θ' + (m : ℝ) * (2 * Real.pi)) = toeplitzSymbol a θ' := by
      intro m
      unfold toeplitzSymbol
      congr 2
      refine tsum_congr fun j => ?_
      congr 1
      have harg : ((j + 1 : ℕ) : ℝ) * (θ' + (m : ℝ) * (2 * Real.pi)) =
          ((j + 1 : ℕ) : ℝ) * θ' + (((j + 1 : ℤ) * m : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast; ring
      rw [harg, Real.cos_add_int_mul_two_pi]
    have hθ_eq : θ = θ' + (k : ℝ) * (2 * Real.pi) := by dsimp only [θ']; ring
    rw [hθ_eq, hper_int k]
  · rintro ⟨θ, _, rfl⟩
    exact ⟨θ, rfl⟩

private lemma toeplitzSymbol_range_eq_Icc {a : ℕ → ℝ} (ha : Summable (fun k => |a k|)) :
    Set.range (toeplitzSymbol a) =
      Set.Icc (sInf (Set.range (toeplitzSymbol a))) (sSup (Set.range (toeplitzSymbol a))) := by
  have hcont := toeplitzSymbol_continuous ha
  have hcomp : IsCompact (Set.range (toeplitzSymbol a)) := by
    rw [toeplitzSymbol_range_eq_image_Icc]
    exact isCompact_Icc.image hcont
  have hne : (Set.range (toeplitzSymbol a)).Nonempty := ⟨toeplitzSymbol a 0, 0, rfl⟩
  have hconn : IsPreconnected (Set.range (toeplitzSymbol a)) := by
    rw [toeplitzSymbol_range_eq_image_Icc]
    exact isPreconnected_Icc.image _ hcont.continuousOn
  have hinf_mem : sInf (Set.range (toeplitzSymbol a)) ∈ Set.range (toeplitzSymbol a) :=
    hcomp.sInf_mem hne
  have hsup_mem : sSup (Set.range (toeplitzSymbol a)) ∈ Set.range (toeplitzSymbol a) :=
    hcomp.sSup_mem hne
  ext y
  constructor
  · intro hy
    exact ⟨csInf_le hcomp.bddBelow hy, le_csSup hcomp.bddAbove hy⟩
  · intro hy
    exact hconn.Icc_subset hinf_mem hsup_mem hy

private lemma toeplitzSymbol_bounds {a : ℕ → ℝ} (ha : Summable (fun k => |a k|)) (θ : ℝ) :
    sInf (Set.range (toeplitzSymbol a)) ≤ toeplitzSymbol a θ ∧
    toeplitzSymbol a θ ≤ sSup (Set.range (toeplitzSymbol a)) := by
  have h := toeplitzSymbol_range_eq_Icc ha
  have hmem : toeplitzSymbol a θ ∈ Set.range (toeplitzSymbol a) := ⟨θ, rfl⟩
  rw [h] at hmem
  exact hmem

/-! ## Part 2B. Real Fourier / Parseval quadratic form bounds -/

private lemma integral_cos_nat_mul (m : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((m : ℝ) * θ) =
      if m = 0 then 2 * Real.pi else 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [if_neg (by omega)]
    have hmR : (m : ℝ) ≠ 0 := by positivity
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t => Real.sin ((m : ℝ) * t) / (m : ℝ)) (Real.cos ((m : ℝ) * θ)) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t => (m : ℝ) * t) (m : ℝ) θ := by
        simpa using (hasDerivAt_id θ).const_mul (m : ℝ)
      have h2 := (Real.hasDerivAt_sin ((m : ℝ) * θ)).comp θ h1
      have h3 := h2.div_const (m : ℝ)
      simpa [mul_div_cancel_right₀ _ hmR] using h3
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    have hsin : Real.sin ((m : ℝ) * (2 * Real.pi)) = 0 := by
      simpa [zero_add] using Real.sin_add_nat_mul_two_pi 0 m
    simp [hsin]

private lemma integral_cos_mul_cos (k d : ℕ) (hk : 1 ≤ k) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), 2 * Real.cos ((k : ℝ) * θ) * Real.cos ((d : ℝ) * θ) =
      if k = d then 2 * Real.pi else 0 := by
  have htrig : ∀ θ : ℝ, 2 * Real.cos ((k : ℝ) * θ) * Real.cos ((d : ℝ) * θ) =
      Real.cos (((k + d : ℕ) : ℝ) * θ) + Real.cos (((Int.natAbs ((k : ℤ) - (d : ℤ)) : ℕ) : ℝ) * θ) := by
    intro θ
    have h1 := Real.two_mul_cos_mul_cos ((k : ℝ) * θ) ((d : ℝ) * θ)
    have hsub : Real.cos ((k : ℝ) * θ - (d : ℝ) * θ) =
        Real.cos (((Int.natAbs ((k : ℤ) - (d : ℤ)) : ℕ) : ℝ) * θ) := by
      rcases le_or_gt d k with hdk | hkd
      · have : Int.natAbs ((k : ℤ) - (d : ℤ)) = k - d := by omega
        rw [this, Nat.cast_sub hdk]; ring_nf
      · have : Int.natAbs ((k : ℤ) - (d : ℤ)) = d - k := by omega
        rw [this, Nat.cast_sub (le_of_lt hkd), ← Real.cos_neg]; ring_nf
    have hadd : Real.cos ((k : ℝ) * θ + (d : ℝ) * θ) = Real.cos (((k + d : ℕ) : ℝ) * θ) := by
      push_cast; ring_nf
    rw [← hadd, ← hsub]
    linarith
  simp_rw [htrig]
  rw [intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  rw [integral_cos_nat_mul (k + d), integral_cos_nat_mul (Int.natAbs ((k : ℤ) - (d : ℤ)))]
  rw [if_neg (by omega : k + d ≠ 0), zero_add]
  have hiff : Int.natAbs ((k : ℤ) - (d : ℤ)) = 0 ↔ k = d := by omega
  simp [hiff]

private lemma integral_toeplitzSymbol_mul_cos {a : ℕ → ℝ} (ha : Summable (fun k => |a k|)) (d : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), toeplitzSymbol a θ * Real.cos ((d : ℝ) * θ) =
      2 * Real.pi * a d := by
  have htsum_eq : ∀ θ : ℝ, toeplitzSymbol a θ * Real.cos ((d : ℝ) * θ) =
      a 0 * Real.cos ((d : ℝ) * θ) +
        ∑' k : ℕ, a (k + 1) * (2 * Real.cos (((k + 1 : ℕ) : ℝ) * θ) * Real.cos ((d : ℝ) * θ)) := by
    intro θ
    unfold toeplitzSymbol
    rw [add_mul, mul_assoc, ← tsum_mul_right, ← tsum_mul_left]
    congr 1
    refine tsum_congr fun k => by ring
  simp_rw [htsum_eq]
  have hterm_cont : ∀ k : ℕ, Continuous (fun θ : ℝ =>
      a (k + 1) * (2 * Real.cos (((k + 1 : ℕ) : ℝ) * θ) * Real.cos ((d : ℝ) * θ))) := fun k => by
    fun_prop
  have hterm_bound : ∀ k : ℕ, ∀ θ : ℝ,
      ‖a (k + 1) * (2 * Real.cos (((k + 1 : ℕ) : ℝ) * θ) * Real.cos ((d : ℝ) * θ))‖ ≤
        2 * |a (k + 1)| := by
    intro k θ
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 := Real.abs_cos_le_one (((k + 1 : ℕ) : ℝ) * θ)
    have h2 := Real.abs_cos_le_one ((d : ℝ) * θ)
    have h12 : |Real.cos (((k + 1 : ℕ) : ℝ) * θ)| * |Real.cos ((d : ℝ) * θ)| ≤ 1 := by
      nlinarith [abs_nonneg (Real.cos (((k + 1 : ℕ) : ℝ) * θ)), abs_nonneg (Real.cos ((d : ℝ) * θ))]
    calc |a (k + 1)| * (2 * |Real.cos (((k + 1 : ℕ) : ℝ) * θ)| * |Real.cos ((d : ℝ) * θ)|)
        = (2 * |a (k + 1)|) * (|Real.cos (((k + 1 : ℕ) : ℝ) * θ)| * |Real.cos ((d : ℝ) * θ)|) := by ring
      _ ≤ (2 * |a (k + 1)|) * 1 := mul_le_mul_of_nonneg_left h12 (by positivity)
      _ = 2 * |a (k + 1)| := mul_one _
  have hsum_cont : Continuous (fun θ : ℝ =>
      ∑' k : ℕ, a (k + 1) * (2 * Real.cos (((k + 1 : ℕ) : ℝ) * θ) * Real.cos ((d : ℝ) * θ))) :=
    continuous_tsum hterm_cont ((summable_abs_succ ha).mul_left 2) hterm_bound
  rw [intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (hsum_cont.intervalIntegrable _ _)]
  rw [intervalIntegral.integral_const_mul, integral_cos_nat_mul d]
  have hint_tsum :
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∑' k : ℕ, a (k + 1) * (2 * Real.cos (((k + 1 : ℕ) : ℝ) * θ) * Real.cos ((d : ℝ) * θ))) =
      ∑' k : ℕ, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        a (k + 1) * (2 * Real.cos (((k + 1 : ℕ) : ℝ) * θ) * Real.cos ((d : ℝ) * θ)) := by
    have h2pi_nn : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    rw [intervalIntegral.integral_of_le h2pi_nn]
    simp_rw [intervalIntegral.integral_of_le h2pi_nn]
    refine MeasureTheory.integral_tsum (fun k => (hterm_cont k).aestronglyMeasurable) ?_
    refine ne_of_lt ?_
    calc ∑' k : ℕ, ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
            ‖a (k + 1) * (2 * Real.cos (((k + 1 : ℕ) : ℝ) * θ) * Real.cos ((d : ℝ) * θ))‖ₑ
        ≤ ∑' k : ℕ, ∫⁻ _θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (2 * |a (k + 1)|) :=
          ENNReal.tsum_le_tsum fun k =>
            MeasureTheory.lintegral_mono_ae (Filter.Eventually.of_forall fun θ => by
              rw [← ofReal_norm]
              exact ENNReal.ofReal_le_ofReal (hterm_bound k θ))
      _ < ⊤ := by
          simp_rw [MeasureTheory.lintegral_const, MeasureTheory.Measure.restrict_apply_univ,
            Real.volume_Ioc, sub_zero, ENNReal.tsum_mul_right]
          have hfin1 : (∑' k : ℕ, ENNReal.ofReal (2 * |a (k + 1)|)) < ⊤ := by
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) ((summable_abs_succ ha).mul_left 2)]
            exact ENNReal.ofReal_lt_top
          exact ENNReal.mul_lt_top hfin1 ENNReal.ofReal_lt_top
  rw [hint_tsum]
  have hterm_val : ∀ k : ℕ,
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        a (k + 1) * (2 * Real.cos (((k + 1 : ℕ) : ℝ) * θ) * Real.cos ((d : ℝ) * θ))) =
      if k + 1 = d then 2 * Real.pi * a d else 0 := by
    intro k
    rw [intervalIntegral.integral_const_mul, integral_cos_mul_cos (k + 1) d (by omega)]
    split_ifs with h
    · rw [h]; ring
    · ring
  simp_rw [hterm_val]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [mul_comm]
  · rw [if_neg (by omega), mul_zero, zero_add]
    rw [tsum_eq_single (d - 1)]
    · rw [if_pos (by omega)]
    · intro k hk; rw [if_neg (by omega)]

private lemma finite_quadratic_form_bounds {a : ℕ → ℝ} (ha : Summable (fun k => |a k|))
    (N : ℕ) (v : Fin N → ℝ) :
    sInf (Set.range (toeplitzSymbol a)) * (∑ i : Fin N, v i ^ 2) ≤
      ∑ i : Fin N, ∑ j : Fin N, v i * a (Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ))) * v j ∧
    ∑ i : Fin N, ∑ j : Fin N, v i * a (Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ))) * v j ≤
      sSup (Set.range (toeplitzSymbol a)) * (∑ i : Fin N, v i ^ 2) := by
  let P : ℝ → ℝ := fun θ =>
    (∑ i : Fin N, v i * Real.cos ((i.1 : ℝ) * θ)) ^ 2 +
    (∑ i : Fin N, v i * Real.sin ((i.1 : ℝ) * θ)) ^ 2
  have hP_nn : ∀ θ : ℝ, 0 ≤ P θ := fun θ => by positivity
  have hP_expand : ∀ θ : ℝ,
      P θ = ∑ i : Fin N, ∑ j : Fin N,
        v i * v j * Real.cos (((Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ)) : ℕ) : ℝ) * θ) := by
    intro θ
    dsimp only [P]
    rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcos : Real.cos ((i.1 : ℝ) * θ - (j.1 : ℝ) * θ) =
        Real.cos (((Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ)) : ℕ) : ℝ) * θ) := by
      rcases le_or_gt j.1 i.1 with hji | hij
      · have : Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ)) = i.1 - j.1 := by omega
        rw [this, Nat.cast_sub hji]; ring_nf
      · have : Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ)) = j.1 - i.1 := by omega
        rw [this, Nat.cast_sub (le_of_lt hij), ← Real.cos_neg]; ring_nf
    rw [← hcos, Real.cos_sub]
    ring
  have hP_cont : Continuous P := by
    dsimp only [P]
    fun_prop
  have hf_cont : Continuous (toeplitzSymbol a) := toeplitzSymbol_continuous ha
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hint_P : ∫ θ in (0 : ℝ)..(2 * Real.pi), P θ = 2 * Real.pi * ∑ i : Fin N, v i ^ 2 := by
    simp_rw [hP_expand]
    rw [intervalIntegral.integral_finsetSum]
    · have hinner : ∀ i : Fin N,
          (∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ j : Fin N,
            v i * v j * Real.cos (((Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ)) : ℕ) : ℝ) * θ)) =
          2 * Real.pi * v i ^ 2 := by
        intro i
        rw [intervalIntegral.integral_finsetSum (fun j _ =>
          Continuous.intervalIntegrable (by fun_prop) _ _)]
        simp_rw [intervalIntegral.integral_const_mul, integral_cos_nat_mul]
        rw [Finset.sum_eq_single i]
        · simp [sq]; ring
        · intro j _ hji
          have : Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ)) ≠ 0 := by
            intro h0; exact hji (Fin.ext (by omega))
          simp [this]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      simp_rw [hinner, ← Finset.mul_sum]
    · intro i _
      exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hint_fP : ∫ θ in (0 : ℝ)..(2 * Real.pi), toeplitzSymbol a θ * P θ =
      2 * Real.pi * ∑ i : Fin N, ∑ j : Fin N,
        v i * a (Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ))) * v j := by
    have hmul : ∀ θ : ℝ, toeplitzSymbol a θ * P θ =
        ∑ i : Fin N, ∑ j : Fin N,
          (v i * v j) * (toeplitzSymbol a θ * Real.cos (((Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ)) : ℕ) : ℝ) * θ)) := by
      intro θ
      rw [hP_expand, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hmul]
    rw [intervalIntegral.integral_finsetSum]
    · have hinner : ∀ i : Fin N,
          (∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ j : Fin N,
            (v i * v j) * (toeplitzSymbol a θ *
              Real.cos (((Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ)) : ℕ) : ℝ) * θ))) =
          2 * Real.pi * ∑ j : Fin N, v i * a (Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ))) * v j := by
        intro i
        rw [intervalIntegral.integral_finsetSum (fun j _ =>
          Continuous.intervalIntegrable (by fun_prop) _ _)]
        simp_rw [intervalIntegral.integral_const_mul, integral_toeplitzSymbol_mul_cos ha]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hinner, ← Finset.mul_sum]
    · intro i _
      exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hlow : (∫ θ in (0 : ℝ)..(2 * Real.pi), sInf (Set.range (toeplitzSymbol a)) * P θ) ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), toeplitzSymbol a θ * P θ := by
    refine intervalIntegral.integral_mono_on (le_of_lt h2pi_pos)
      ((continuous_const.mul hP_cont).intervalIntegrable _ _)
      ((hf_cont.mul hP_cont).intervalIntegrable _ _) fun θ _ => ?_
    exact mul_le_mul_of_nonneg_right (toeplitzSymbol_bounds ha θ).1 (hP_nn θ)
  have hhigh : (∫ θ in (0 : ℝ)..(2 * Real.pi), toeplitzSymbol a θ * P θ) ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), sSup (Set.range (toeplitzSymbol a)) * P θ := by
    refine intervalIntegral.integral_mono_on (le_of_lt h2pi_pos)
      ((hf_cont.mul hP_cont).intervalIntegrable _ _)
      ((continuous_const.mul hP_cont).intervalIntegrable _ _) fun θ _ => ?_
    exact mul_le_mul_of_nonneg_right (toeplitzSymbol_bounds ha θ).2 (hP_nn θ)
  rw [intervalIntegral.integral_const_mul, hint_P, hint_fP] at hlow hhigh
  exact ⟨le_of_mul_le_mul_left (by linarith) h2pi_pos,
         le_of_mul_le_mul_left (by linarith) h2pi_pos⟩

/-! ## Part 2C. Existence, uniqueness, and quadratic form of `T` on `ℓ²` -/

private lemma summable_row_abs {a : ℕ → ℝ} (ha : Summable (fun k => |a k|)) (i : ℕ) :
    Summable (fun j : ℕ => |a (Int.natAbs ((i : ℤ) - (j : ℤ)))|) ∧
    ∑' j : ℕ, |a (Int.natAbs ((i : ℤ) - (j : ℤ)))| ≤ 2 * ∑' k : ℕ, |a k| := by
  have hsum : Summable (fun j : ℕ => |a (Int.natAbs ((i : ℤ) - (j : ℤ)))|) := by
    rw [← summable_nat_add_iff i]
    refine ha.congr fun k => ?_
    have : Int.natAbs ((i : ℤ) - ((k + i : ℕ) : ℤ)) = k := by omega
    rw [this]
  refine ⟨hsum, ?_⟩
  rw [← Summable.sum_add_tsum_nat_add i hsum]
  have htail : (∑' k : ℕ, |a (Int.natAbs ((i : ℤ) - ((k + i : ℕ) : ℤ)))|) = ∑' k : ℕ, |a k| := by
    refine tsum_congr fun k => ?_
    have : Int.natAbs ((i : ℤ) - ((k + i : ℕ) : ℤ)) = k := by omega
    rw [this]
  have hhead : (∑ j ∈ range i, |a (Int.natAbs ((i : ℤ) - (j : ℤ)))|) ≤ ∑' k : ℕ, |a k| := by
    calc ∑ j ∈ range i, |a (Int.natAbs ((i : ℤ) - (j : ℤ)))|
        = ∑ j ∈ range i, |a (i - j)| := Finset.sum_congr rfl fun j hj => by
            rw [Finset.mem_range] at hj
            have : Int.natAbs ((i : ℤ) - (j : ℤ)) = i - j := by omega
            rw [this]
      _ = ∑ k ∈ (range i).image (fun j => i - j), |a k| := by
            rw [Finset.sum_image]
            intro j₁ hj₁ j₂ hj₂ heq
            simp only [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
            dsimp only at heq; omega
      _ ≤ ∑' k : ℕ, |a k| := Summable.sum_le_tsum _ (fun k _ => abs_nonneg _) ha
  linarith

private lemma tsum_sq_cauchy_schwarz {u w : ℕ → ℝ}
    (hu2 : Summable (fun j => u j ^ 2)) (hw2 : Summable (fun j => w j ^ 2))
    (huw : Summable (fun j => u j * w j)) :
    (∑' j, u j * w j) ^ 2 ≤ (∑' j, u j ^ 2) * (∑' j, w j ^ 2) := by
  have hfin : ∀ N : ℕ, (∑ j ∈ range N, u j * w j) ^ 2 ≤
      (∑ j ∈ range N, u j ^ 2) * (∑ j ∈ range N, w j ^ 2) :=
    fun N => Finset.sum_mul_sq_le_sq_mul_sq (range N) u w
  have ht1 : Tendsto (fun N => (∑ j ∈ range N, u j * w j) ^ 2) atTop (𝓝 ((∑' j, u j * w j) ^ 2)) :=
    (huw.hasSum.tendsto_sum_nat).pow 2
  have ht2 : Tendsto (fun N => (∑ j ∈ range N, u j ^ 2) * (∑ j ∈ range N, w j ^ 2)) atTop
      (𝓝 ((∑' j, u j ^ 2) * (∑' j, w j ^ 2))) :=
    (hu2.hasSum.tendsto_sum_nat).mul (hw2.hasSum.tendsto_sum_nat)
  exact le_of_tendsto_of_tendsto ht1 ht2 (Eventually.of_forall hfin)

private lemma toeplitz_exists_unique {a : ℕ → ℝ} (ha : Summable (fun k => |a k|)) :
    ∃! T : L2 →L[ℝ] L2,
      ∀ i j : ℕ, T (lp.single 2 j 1) i = a (Int.natAbs ((i : ℤ) - (j : ℤ))) := by
  set S := ∑' k : ℕ, |a k| with hSdef
  have hS_nn : 0 ≤ S := tsum_nonneg fun k => abs_nonneg _
  have hcoord_sum : ∀ (x : L2) (i : ℕ),
      Summable (fun j : ℕ => a (Int.natAbs ((i : ℤ) - (j : ℤ))) * x j) := by
    intro x i
    have hrow := (summable_row_abs ha i).1
    refine Summable.of_norm_bounded (g := fun j => |a (Int.natAbs ((i : ℤ) - (j : ℤ)))| * ‖x‖)
      (hrow.mul_right ‖x‖) fun j => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (by simpa using lp.norm_apply_le_norm (p := 2) (by norm_num) x j)
      (abs_nonneg _)
  have hcs : ∀ (x : L2) (i : ℕ),
      (∑' j : ℕ, a (Int.natAbs ((i : ℤ) - (j : ℤ))) * x j) ^ 2 ≤
        (2 * S) * ∑' j : ℕ, |a (Int.natAbs ((i : ℤ) - (j : ℤ)))| * (x j) ^ 2 := by
    intro x i
    have hrow := summable_row_abs ha i
    have hsum_sq : Summable (fun j : ℕ => |a (Int.natAbs ((i : ℤ) - (j : ℤ)))| * (x j) ^ 2) := by
      have hx2 : Summable (fun j : ℕ => (x j) ^ 2) := by
        simpa [Real.norm_eq_abs, sq_abs] using (lp.memℓp x).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
      refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) (hx2.mul_left S)
      have hleS : |a (Int.natAbs ((i : ℤ) - (j : ℤ)))| ≤ S :=
        Summable.le_tsum ha _ (fun k _ => abs_nonneg _)
      exact mul_le_mul_of_nonneg_right hleS (sq_nonneg _)
    have hnorm : Summable (fun j : ℕ => |a (Int.natAbs ((i : ℤ) - (j : ℤ)))| * |x j|) := by
      refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) (hrow.1.mul_right ‖x‖)
      exact mul_le_mul_of_nonneg_left (by simpa using lp.norm_apply_le_norm (p := 2) (by norm_num) x j)
        (abs_nonneg _)
    have h1 : |∑' j : ℕ, a (Int.natAbs ((i : ℤ) - (j : ℤ))) * x j| ≤
        ∑' j : ℕ, |a (Int.natAbs ((i : ℤ) - (j : ℤ)))| * |x j| := by
      have hnorm' : Summable (fun j : ℕ => ‖a (Int.natAbs ((i : ℤ) - (j : ℤ))) * x j‖) :=
        hnorm.congr fun j => by rw [Real.norm_eq_abs, abs_mul]
      have hle := norm_tsum_le_tsum_norm hnorm'
      rw [Real.norm_eq_abs] at hle
      simpa [Real.norm_eq_abs, abs_mul] using hle
    have h2 : (∑' j : ℕ, |a (Int.natAbs ((i : ℤ) - (j : ℤ)))| * |x j|) ^ 2 ≤
        (∑' j : ℕ, |a (Int.natAbs ((i : ℤ) - (j : ℤ)))|) *
        (∑' j : ℕ, |a (Int.natAbs ((i : ℤ) - (j : ℤ)))| * (x j) ^ 2) := by
      let u : ℕ → ℝ := fun j => Real.sqrt |a (Int.natAbs ((i : ℤ) - (j : ℤ)))|
      let w : ℕ → ℝ := fun j => Real.sqrt |a (Int.natAbs ((i : ℤ) - (j : ℤ)))| * |x j|
      have hu2 : Summable (fun j : ℕ => u j ^ 2) := by
        simpa [u, Real.sq_sqrt (abs_nonneg _)] using hrow.1
      have hw2 : Summable (fun j : ℕ => w j ^ 2) := by
        simpa [w, mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs] using hsum_sq
      have huw : (fun j : ℕ => u j * w j) = (fun j : ℕ => |a (Int.natAbs ((i : ℤ) - (j : ℤ)))| * |x j|) := by
        funext j; dsimp only [u, w]
        rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
      have hcs' := tsum_sq_cauchy_schwarz hu2 hw2 (huw ▸ hnorm)
      rw [huw] at hcs'
      have hu_eq : ∑' j : ℕ, u j ^ 2 = ∑' j : ℕ, |a (Int.natAbs ((i : ℤ) - (j : ℤ)))| :=
        tsum_congr fun j => Real.sq_sqrt (abs_nonneg _)
      have hw_eq : ∑' j : ℕ, w j ^ 2 = ∑' j : ℕ, |a (Int.natAbs ((i : ℤ) - (j : ℤ)))| * (x j) ^ 2 :=
        tsum_congr fun j => by dsimp only [w]; rw [mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs]
      rwa [hu_eq, hw_eq] at hcs'
    have hnn3 : 0 ≤ ∑' j : ℕ, |a (Int.natAbs ((i : ℤ) - (j : ℤ)))| * (x j) ^ 2 :=
      tsum_nonneg fun j => by positivity
    calc (∑' j : ℕ, a (Int.natAbs ((i : ℤ) - (j : ℤ))) * x j) ^ 2
        = |∑' j : ℕ, a (Int.natAbs ((i : ℤ) - (j : ℤ))) * x j| ^ 2 := (sq_abs _).symm
      _ ≤ (∑' j : ℕ, |a (Int.natAbs ((i : ℤ) - (j : ℤ)))| * |x j|) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ ≤ (∑' j : ℕ, |a (Int.natAbs ((i : ℤ) - (j : ℤ)))|) *
          (∑' j : ℕ, |a (Int.natAbs ((i : ℤ) - (j : ℤ)))| * (x j) ^ 2) := h2
      _ ≤ (2 * S) * ∑' j : ℕ, |a (Int.natAbs ((i : ℤ) - (j : ℤ)))| * (x j) ^ 2 :=
          mul_le_mul_of_nonneg_right hrow.2 hnn3
  have hmem : ∀ x : L2, Memℓp (fun i : ℕ => ∑' j : ℕ, a (Int.natAbs ((i : ℤ) - (j : ℤ))) * x j) 2 ∧
      ∑' i : ℕ, (∑' j : ℕ, a (Int.natAbs ((i : ℤ) - (j : ℤ))) * x j) ^ 2 ≤ (2 * S) ^ 2 * ‖x‖ ^ 2 := by
    intro x
    have hx2 : Summable (fun j : ℕ => (x j) ^ 2) := by
      simpa [Real.norm_eq_abs, sq_abs] using (lp.memℓp x).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
    have hxnorm : ∑' j : ℕ, (x j) ^ 2 = ‖x‖ ^ 2 := by
      have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) x
      simpa [Real.norm_eq_abs, sq_abs] using h.symm
    -- Bound partial sums over i ∈ s using Tonelli on finite sum s
    have hfin_bound : ∀ s : Finset ℕ,
        ∑ i ∈ s, (∑' j : ℕ, a (Int.natAbs ((i : ℤ) - (j : ℤ))) * x j) ^ 2 ≤ (2 * S) ^ 2 * ‖x‖ ^ 2 := by
      intro s
      have hsum_j : ∀ i : ℕ, Summable (fun j : ℕ => |a (Int.natAbs ((i : ℤ) - (j : ℤ)))| * (x j) ^ 2) := by
        intro i
        refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) (hx2.mul_left S)
        exact mul_le_mul_of_nonneg_right (Summable.le_tsum ha _ (fun k _ => abs_nonneg _)) (sq_nonneg _)
      calc ∑ i ∈ s, (∑' j : ℕ, a (Int.natAbs ((i : ℤ) - (j : ℤ))) * x j) ^ 2
          ≤ ∑ i ∈ s, (2 * S) * ∑' j : ℕ, |a (Int.natAbs ((i : ℤ) - (j : ℤ)))| * (x j) ^ 2 :=
            Finset.sum_le_sum fun i _ => hcs x i
        _ = (2 * S) * ∑ i ∈ s, ∑' j : ℕ, |a (Int.natAbs ((i : ℤ) - (j : ℤ)))| * (x j) ^ 2 := by
            rw [Finset.mul_sum]
        _ = (2 * S) * ∑' j : ℕ, ∑ i ∈ s, |a (Int.natAbs ((i : ℤ) - (j : ℤ)))| * (x j) ^ 2 := by
            rw [Summable.tsum_finsetSum (fun i _ => hsum_j i)]
        _ ≤ (2 * S) * ∑' j : ℕ, (2 * S) * (x j) ^ 2 := by
            refine mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum (fun j => ?_)
              (summable_sum fun i _ => hsum_j i) (hx2.mul_left (2 * S))) (by positivity)
            rw [← Finset.sum_mul]
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            have hcol := summable_row_abs ha j
            calc ∑ i ∈ s, |a (Int.natAbs ((i : ℤ) - (j : ℤ)))|
                = ∑ i ∈ s, |a (Int.natAbs ((j : ℤ) - (i : ℤ)))| := Finset.sum_congr rfl fun i _ => by
                    congr 2; omega
              _ ≤ ∑' i : ℕ, |a (Int.natAbs ((j : ℤ) - (i : ℤ)))| :=
                    Summable.sum_le_tsum s (fun i _ => abs_nonneg _) hcol.1
              _ ≤ 2 * S := hcol.2
        _ = (2 * S) ^ 2 * ‖x‖ ^ 2 := by rw [tsum_mul_left, hxnorm]; ring
    have hsum_i : Summable (fun i : ℕ => (∑' j : ℕ, a (Int.natAbs ((i : ℤ) - (j : ℤ))) * x j) ^ 2) :=
      summable_of_sum_le (fun i => sq_nonneg _) hfin_bound
    have hmem2 : Memℓp (fun i : ℕ => ∑' j : ℕ, a (Int.natAbs ((i : ℤ) - (j : ℤ))) * x j) 2 := by
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
      simpa [Real.norm_eq_abs, sq_abs] using hsum_i
    exact ⟨hmem2, hsum_i.tsum_le_of_sum_le hfin_bound⟩
  let fLin : L2 →ₗ[ℝ] L2 :=
    { toFun := fun x => ⟨fun i : ℕ => ∑' j : ℕ, a (Int.natAbs ((i : ℤ) - (j : ℤ))) * x j, (hmem x).1⟩
      map_add' := fun x y => by
        apply lp.ext; funext i
        change (∑' j : ℕ, a (Int.natAbs ((i : ℤ) - (j : ℤ))) * (x j + y j)) =
          (∑' j : ℕ, a (Int.natAbs ((i : ℤ) - (j : ℤ))) * x j) +
          (∑' j : ℕ, a (Int.natAbs ((i : ℤ) - (j : ℤ))) * y j)
        simp_rw [mul_add]
        exact (hcoord_sum x i).tsum_add (hcoord_sum y i)
      map_smul' := fun c x => by
        apply lp.ext; funext i
        change (∑' j : ℕ, a (Int.natAbs ((i : ℤ) - (j : ℤ))) * (c * x j)) =
          c * ∑' j : ℕ, a (Int.natAbs ((i : ℤ) - (j : ℤ))) * x j
        simp_rw [show ∀ j : ℕ, a (Int.natAbs ((i : ℤ) - (j : ℤ))) * (c * x j) =
          c * (a (Int.natAbs ((i : ℤ) - (j : ℤ))) * x j) by intro j; ring]
        exact tsum_mul_left }
  let T : L2 →L[ℝ] L2 := fLin.mkContinuous (2 * S) fun x => by
    have hnorm_sq : ‖fLin x‖ ^ 2 = ∑' i : ℕ, (∑' j : ℕ, a (Int.natAbs ((i : ℤ) - (j : ℤ))) * x j) ^ 2 := by
      have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) (fLin x)
      simpa [fLin, Real.norm_eq_abs, sq_abs] using h
    have hle := (hmem x).2
    rw [← hnorm_sq] at hle
    have hle' : ‖fLin x‖ ^ 2 ≤ (2 * S * ‖x‖) ^ 2 := by
      have : (2 * S * ‖x‖) ^ 2 = (2 * S) ^ 2 * ‖x‖ ^ 2 := by ring
      linarith
    have hnn : 0 ≤ 2 * S * ‖x‖ := by positivity
    nlinarith [norm_nonneg (fLin x), hnn, hle']
  have hT_mat : ∀ i j : ℕ, T (lp.single 2 j 1) i = a (Int.natAbs ((i : ℤ) - (j : ℤ))) := by
    intro i j
    change ∑' k : ℕ, a (Int.natAbs ((i : ℤ) - (k : ℤ))) * (lp.single (E := fun _ : ℕ => ℝ) 2 j (1 : ℝ)) k =
      a (Int.natAbs ((i : ℤ) - (j : ℤ)))
    rw [tsum_eq_single j]
    · simp
    · intro k hkj
      rw [lp.single_apply_ne _ _ _ hkj, mul_zero]
  refine ⟨T, hT_mat, fun T' hT' => ?_⟩
  apply ContinuousLinearMap.ext
  intro x
  have h0 : ∀ j, (T' - T) (lp.single 2 j 1) = 0 := by
    intro j; apply lp.ext; funext i
    simp [hT' i j, hT_mat i j]
  have hs := (lp.hasSum_single (p := 2) (by norm_num) x).map (T' - T) (T' - T).continuous
  have hz : (⇑(T' - T) ∘ fun i => lp.single 2 i (x i)) = fun _ => 0 := by
    funext i; simp only [Function.comp]
    have : lp.single (E := fun _ : ℕ => ℝ) 2 i (x i) = (x i) • lp.single 2 i (1 : ℝ) := by
      rw [← lp.single_smul]; simp
    rw [this, map_smul, h0, smul_zero]
  rw [hz] at hs
  have hdiff : (T' - T) x = 0 := hs.unique hasSum_zero
  exact sub_eq_zero.mp hdiff

private lemma toeplitz_l2_quad_bounds {a : ℕ → ℝ} (ha : Summable (fun k => |a k|))
    (T : L2 →L[ℝ] L2) (hT : ∀ i j : ℕ, T (lp.single 2 j 1) i = a (Int.natAbs ((i : ℤ) - (j : ℤ))))
    (x : L2) :
    sInf (Set.range (toeplitzSymbol a)) * ‖x‖ ^ 2 ≤ @inner ℝ L2 _ x (T x) ∧
    @inner ℝ L2 _ x (T x) ≤ sSup (Set.range (toeplitzSymbol a)) * ‖x‖ ^ 2 := by
  -- Approximate x by finite sums xN = ∑ i ∈ range N, (x i) • single i 1
  let xN : ℕ → L2 := fun N => ∑ i ∈ range N, lp.single 2 i (x i)
  have hxN_tendsto : Tendsto xN atTop (𝓝 x) :=
    (lp.hasSum_single (p := 2) (by norm_num) x).tendsto_sum_nat
  have hinner_single : ∀ i j : ℕ,
      @inner ℝ L2 _ (lp.single 2 i (1 : ℝ)) (T (lp.single 2 j 1)) =
        a (Int.natAbs ((i : ℤ) - (j : ℤ))) := by
    intro i j
    rw [lp.inner_eq_tsum, tsum_eq_single i]
    · simp [hT i j]
    · intro k hki
      rw [lp.single_apply_ne _ _ _ hki]
      simp
  have hquad_N : ∀ N : ℕ,
      @inner ℝ L2 _ (xN N) (T (xN N)) =
        ∑ i : Fin N, ∑ j : Fin N, x i.1 * a (Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ))) * x j.1 ∧
      ‖xN N‖ ^ 2 = ∑ i : Fin N, (x i.1) ^ 2 := by
    intro N
    have hsmul : ∀ i : ℕ, lp.single (E := fun _ : ℕ => ℝ) 2 i (x i) = (x i) • lp.single 2 i (1 : ℝ) := by
      intro i; rw [← lp.single_smul]; simp
    have hxN_eq : xN N = ∑ i : Fin N, (x i.1) • lp.single 2 i.1 (1 : ℝ) := by
      simp only [xN, ← Fin.sum_univ_eq_sum_range, hsmul]
    constructor
    · rw [hxN_eq, map_sum, sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, real_inner_smul_left, real_inner_smul_right, hinner_single]
      ring
    · rw [← real_inner_self_eq_norm_sq, hxN_eq, sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum, Finset.sum_eq_single i]
      · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
          lp.norm_single (by norm_num)]
        simp [sq]
      · intro j _ hji
        have h0 : @inner ℝ L2 _ (lp.single 2 i.1 (1 : ℝ)) (lp.single 2 j.1 (1 : ℝ)) = 0 := by
          rw [lp.inner_eq_tsum]
          have hfn : (fun k : ℕ => @inner ℝ ℝ _ ((lp.single (E := fun _ : ℕ => ℝ) 2 i.1 1) k)
              ((lp.single (E := fun _ : ℕ => ℝ) 2 j.1 1) k)) = fun _ => 0 := by
            funext k
            by_cases hki : k = i.1
            · subst hki
              have hne : i.1 ≠ j.1 := fun h => hji (Fin.ext h.symm)
              rw [lp.single_apply_ne _ _ _ hne]; simp
            · rw [lp.single_apply_ne _ _ _ hki]; simp
          rw [hfn, tsum_zero]
        rw [real_inner_smul_left, real_inner_smul_right, h0]; ring
      · intro hi; exact absurd (Finset.mem_univ i) hi
  have hbound_N : ∀ N : ℕ,
      sInf (Set.range (toeplitzSymbol a)) * ‖xN N‖ ^ 2 ≤ @inner ℝ L2 _ (xN N) (T (xN N)) ∧
      @inner ℝ L2 _ (xN N) (T (xN N)) ≤ sSup (Set.range (toeplitzSymbol a)) * ‖xN N‖ ^ 2 := by
    intro N
    rw [(hquad_N N).1, (hquad_N N).2]
    exact finite_quadratic_form_bounds ha N (fun i => x i.1)
  have ht_inner : Tendsto (fun N => @inner ℝ L2 _ (xN N) (T (xN N))) atTop (𝓝 (@inner ℝ L2 _ x (T x))) :=
    Tendsto.inner hxN_tendsto (T.continuous.tendsto x |>.comp hxN_tendsto)
  have ht_norm : Tendsto (fun N => ‖xN N‖ ^ 2) atTop (𝓝 (‖x‖ ^ 2)) :=
    (hxN_tendsto.norm).pow 2
  exact ⟨le_of_tendsto_of_tendsto (ht_norm.const_mul _) ht_inner (Eventually.of_forall fun N => (hbound_N N).1),
         le_of_tendsto_of_tendsto ht_inner (ht_norm.const_mul _) (Eventually.of_forall fun N => (hbound_N N).2)⟩

/-! ## Part 2D. Core Real Weyl Vector Estimate (shared by Spectrum and Finite Sections) -/

set_option maxHeartbeats 800000 in
private lemma weyl_real_estimate {a : ℕ → ℝ} (ha : Summable (fun k => |a k|))
    (T : L2 →L[ℝ] L2) (hT : ∀ i j : ℕ, T (lp.single 2 j 1) i = a (Int.natAbs ((i : ℤ) - (j : ℤ))))
    (θ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      let lam := toeplitzSymbol a θ
      let cN : L2 := ∑ j ∈ range N, Real.cos ((j : ℝ) * θ) • lp.single 2 j (1 : ℝ)
      let sN : L2 := ∑ j ∈ range N, Real.sin ((j : ℝ) * θ) • lp.single 2 j (1 : ℝ)
      ‖cN‖ ^ 2 + ‖sN‖ ^ 2 = (N : ℝ) ∧
      ‖(lam • ContinuousLinearMap.id ℝ L2 - T) cN‖ ^ 2 +
        ‖(lam • ContinuousLinearMap.id ℝ L2 - T) sN‖ ^ 2 < ε ^ 2 * (N : ℝ) := by
  set lam := toeplitzSymbol a θ with hlam_def
  set S := ∑' k : ℕ, |a k| with hS_def
  have hS_nn : 0 ≤ S := tsum_nonneg fun k => abs_nonneg _
  set C : ℝ := 2 * S + 1 with hC_def
  have hC_pos : 0 < C := by positivity
  -- Choose δ > 0 so that 4 * δ^2 + 2 * C * δ < ε^2 / 2
  set δ : ℝ := min 1 (ε ^ 2 / (4 * (8 + 2 * C))) with hδ_def
  have hδ_pos : 0 < δ := by positivity
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_small : 8 * δ ^ 2 + 2 * C * δ ≤ ε ^ 2 / 4 := by
    have h1 : δ ≤ ε ^ 2 / (4 * (8 + 2 * C)) := min_le_right _ _
    have h2 : δ ^ 2 ≤ δ := by nlinarith
    have h3 : 8 * δ ^ 2 + 2 * C * δ ≤ (8 + 2 * C) * δ := by nlinarith
    have h4 : (8 + 2 * C) * (ε ^ 2 / (4 * (8 + 2 * C))) = ε ^ 2 / 4 := by field_simp
    nlinarith
  -- Choose K such that tail ∑_{k ≥ K} |a k| < δ
  have htail_lim : Tendsto (fun K : ℕ => ∑' k : ℕ, |a (k + K)|) atTop (𝓝 0) := by
    have hsub : ∀ K : ℕ, (∑' k : ℕ, |a k|) - ∑ k ∈ range K, |a k| = ∑' k : ℕ, |a (k + K)| := by
      intro K
      have := Summable.sum_add_tsum_nat_add K ha
      linarith
    have hlim : Tendsto (fun K : ℕ => (∑' k : ℕ, |a k|) - ∑ k ∈ range K, |a k|) atTop
        (𝓝 ((∑' k : ℕ, |a k|) - ∑' k : ℕ, |a k|)) :=
      tendsto_const_nhds.sub ha.hasSum.tendsto_sum_nat
    simpa [hsub] using hlim
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp htail_lim).2 δ hδ_pos)
  have hK_tail : ∀ m : ℕ, K ≤ m → ∑' k : ℕ, |a (k + m)| < δ := by
    intro m hm
    have hle : ∑' k : ℕ, |a (k + m)| ≤ ∑' k : ℕ, |a (k + K)| := by
      have h1 : ∑' k : ℕ, |a (k + K)| =
          (∑ k ∈ range (m - K), |a (k + K)|) + ∑' k : ℕ, |a (k + (m - K) + K)| :=
        (Summable.sum_add_tsum_nat_add (m - K) (ha.comp_injective (add_left_injective K))).symm
      have h2 : ∀ k : ℕ, k + (m - K) + K = k + m := fun k => by omega
      simp_rw [h2] at h1
      have hnn : 0 ≤ ∑ k ∈ range (m - K), |a (k + K)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    exact lt_of_le_of_lt hle (hK K le_rfl)
  -- Choose N₀ ≥ max 1 (ceil (24 * K * C^2 / ε^2) + 1)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (40 * (K : ℝ) * C ^ 2 / ε ^ 2)
  refine ⟨max 1 (max (2 * K + 1) N₁), le_max_left _ _, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hN2K : 2 * K + 1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNN1 : N₁ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  set cN : L2 := ∑ j ∈ range N, Real.cos ((j : ℝ) * θ) • lp.single 2 j (1 : ℝ)
  set sN : L2 := ∑ j ∈ range N, Real.sin ((j : ℝ) * θ) • lp.single 2 j (1 : ℝ)
  have hnorm_sum : ‖cN‖ ^ 2 + ‖sN‖ ^ 2 = (N : ℝ) := by
    have hnorm_f : ∀ f : ℕ → ℝ,
        ‖∑ j ∈ range N, f j • lp.single (E := fun _ : ℕ => ℝ) 2 j (1 : ℝ)‖ ^ 2 =
          ∑ j ∈ range N, (f j) ^ 2 := by
      intro f
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [inner_sum, Finset.sum_eq_single i]
      · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
          lp.norm_single (by norm_num)]
        simp [sq]
      · intro j _ hji
        have h0 : @inner ℝ L2 _ (lp.single 2 i (1 : ℝ)) (lp.single 2 j (1 : ℝ)) = 0 := by
          rw [lp.inner_eq_tsum]
          have hfn : (fun k : ℕ => @inner ℝ ℝ _ ((lp.single (E := fun _ : ℕ => ℝ) 2 i 1) k)
              ((lp.single (E := fun _ : ℕ => ℝ) 2 j 1) k)) = fun _ => 0 := by
            funext k
            by_cases hki : k = i
            · subst hki; rw [lp.single_apply_ne _ _ _ hji.symm]; simp
            · rw [lp.single_apply_ne _ _ _ hki]; simp
          rw [hfn, tsum_zero]
        rw [real_inner_smul_left, real_inner_smul_right, h0]; ring
      · intro hni; exact absurd hi hni
    rw [hnorm_f, hnorm_f, ← Finset.sum_add_distrib]
    simp_rw [Real.cos_sq_add_sin_sq]
    simp
  refine ⟨hnorm_sum, ?_⟩
  -- Compute coordinatewise residual at m
  let Rc : ℕ → ℝ := fun m => ((lam • ContinuousLinearMap.id ℝ L2 - T) cN) m
  let Rs : ℕ → ℝ := fun m => ((lam • ContinuousLinearMap.id ℝ L2 - T) sN) m
  have hlp_sum : ∀ (s : Finset ℕ) (f : ℕ → L2) (m : ℕ), (∑ j ∈ s, f j) m = ∑ j ∈ s, (f j) m := by
    intro s f m
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, lp.coeFn_add, Pi.add_apply, ih]
  have hRc_val : ∀ m : ℕ, Rc m =
      (if m < N then lam * Real.cos ((m : ℝ) * θ) else 0) -
        ∑ j ∈ range N, Real.cos ((j : ℝ) * θ) * a (Int.natAbs ((m : ℤ) - (j : ℤ))) := by
    intro m
    dsimp only [Rc]
    simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, lp.coeFn_sub, lp.coeFn_smul,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : cN m = if m < N then Real.cos ((m : ℝ) * θ) else 0 := by
      simp only [cN, hlp_sum, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      split_ifs with hm
      · rw [Finset.sum_eq_single m]
        · simp
        · intro j _ hjm; rw [lp.single_apply_ne _ _ _ (Ne.symm hjm)]; simp
        · intro hnm; exact absurd (Finset.mem_range.mpr hm) hnm
      · refine Finset.sum_eq_zero fun j hj => ?_
        have hjm : m ≠ j := by rw [Finset.mem_range] at hj; omega
        rw [lp.single_apply_ne _ _ _ hjm]; simp
    have h2 : (T cN) m = ∑ j ∈ range N, Real.cos ((j : ℝ) * θ) * a (Int.natAbs ((m : ℤ) - (j : ℤ))) := by
      simp only [cN, map_sum, map_smul, hlp_sum, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hT]
    rw [h1, h2]
    split_ifs <;> ring
  have hRs_val : ∀ m : ℕ, Rs m =
      (if m < N then lam * Real.sin ((m : ℝ) * θ) else 0) -
        ∑ j ∈ range N, Real.sin ((j : ℝ) * θ) * a (Int.natAbs ((m : ℤ) - (j : ℤ))) := by
    intro m
    dsimp only [Rs]
    simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, lp.coeFn_sub, lp.coeFn_smul,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : sN m = if m < N then Real.sin ((m : ℝ) * θ) else 0 := by
      simp only [sN, hlp_sum, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      split_ifs with hm
      · rw [Finset.sum_eq_single m]
        · simp
        · intro j _ hjm; rw [lp.single_apply_ne _ _ _ (Ne.symm hjm)]; simp
        · intro hnm; exact absurd (Finset.mem_range.mpr hm) hnm
      · refine Finset.sum_eq_zero fun j hj => ?_
        have hjm : m ≠ j := by rw [Finset.mem_range] at hj; omega
        rw [lp.single_apply_ne _ _ _ hjm]; simp
    have h2 : (T sN) m = ∑ j ∈ range N, Real.sin ((j : ℝ) * θ) * a (Int.natAbs ((m : ℤ) - (j : ℤ))) := by
      simp only [sN, map_sum, map_smul, hlp_sum, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hT]
    rw [h1, h2]
    split_ifs <;> ring
  -- Key pointwise bound for m < N (|Rc m| ≤ tail(m+1) + tail(N-m), same for |Rs m|)
  have hcos_id : ∀ m : ℕ, m < N →
      lam * Real.cos ((m : ℝ) * θ) -
        ∑ j ∈ range N, Real.cos ((j : ℝ) * θ) * a (Int.natAbs ((m : ℤ) - (j : ℤ))) =
      (∑' k : ℕ, a (k + (m + 1)) * Real.cos (((m : ℝ) - ((k + (m + 1) : ℕ) : ℝ)) * θ)) +
      (∑' k : ℕ, a (k + (N - m)) * Real.cos (((m : ℝ) + ((k + (N - m) : ℕ) : ℝ)) * θ)) := by
    intro m hm
    have hlam_cos : lam * Real.cos ((m : ℝ) * θ) =
        a 0 * Real.cos ((m : ℝ) * θ) +
        (∑' k : ℕ, a (k + 1) * Real.cos (((m : ℝ) - ((k + 1 : ℕ) : ℝ)) * θ)) +
        (∑' k : ℕ, a (k + 1) * Real.cos (((m : ℝ) + ((k + 1 : ℕ) : ℝ)) * θ)) := by
      have h1 : ∀ k : ℕ, 2 * (a (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * θ)) * Real.cos ((m : ℝ) * θ) =
          a (k + 1) * Real.cos (((m : ℝ) - ((k + 1 : ℕ) : ℝ)) * θ) +
          a (k + 1) * Real.cos (((m : ℝ) + ((k + 1 : ℕ) : ℝ)) * θ) := by
        intro k
        have ht := Real.two_mul_cos_mul_cos ((m : ℝ) * θ) (((k + 1 : ℕ) : ℝ) * θ)
        have hc1 : Real.cos ((m : ℝ) * θ - ((k + 1 : ℕ) : ℝ) * θ) =
            Real.cos (((m : ℝ) - ((k + 1 : ℕ) : ℝ)) * θ) := by ring_nf
        have hc2 : Real.cos ((m : ℝ) * θ + ((k + 1 : ℕ) : ℝ) * θ) =
            Real.cos (((m : ℝ) + ((k + 1 : ℕ) : ℝ)) * θ) := by ring_nf
        rw [hc1, hc2] at ht
        calc 2 * (a (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * θ)) * Real.cos ((m : ℝ) * θ)
            = a (k + 1) * (2 * Real.cos ((m : ℝ) * θ) * Real.cos (((k + 1 : ℕ) : ℝ) * θ)) := by ring
          _ = a (k + 1) * (Real.cos (((m : ℝ) - ((k + 1 : ℕ) : ℝ)) * θ) +
                Real.cos (((m : ℝ) + ((k + 1 : ℕ) : ℝ)) * θ)) := by rw [ht]
          _ = a (k + 1) * Real.cos (((m : ℝ) - ((k + 1 : ℕ) : ℝ)) * θ) +
                a (k + 1) * Real.cos (((m : ℝ) + ((k + 1 : ℕ) : ℝ)) * θ) := by ring
      have hs1 : Summable (fun k : ℕ => a (k + 1) * Real.cos (((m : ℝ) - ((k + 1 : ℕ) : ℝ)) * θ)) :=
        Summable.of_norm_bounded (summable_abs_succ ha) fun k => by
          rw [Real.norm_eq_abs, abs_mul]
          calc |a (k + 1)| * |Real.cos _| ≤ |a (k + 1)| * 1 :=
                mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
            _ = |a (k + 1)| := mul_one _
      have hs2 : Summable (fun k : ℕ => a (k + 1) * Real.cos (((m : ℝ) + ((k + 1 : ℕ) : ℝ)) * θ)) :=
        Summable.of_norm_bounded (summable_abs_succ ha) fun k => by
          rw [Real.norm_eq_abs, abs_mul]
          calc |a (k + 1)| * |Real.cos _| ≤ |a (k + 1)| * 1 :=
                mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
            _ = |a (k + 1)| := mul_one _
      rw [hlam_def]; unfold toeplitzSymbol
      rw [add_mul, ← tsum_mul_left, ← tsum_mul_right]
      simp_rw [show ∀ k : ℕ, 2 * (a (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * θ)) * Real.cos ((m : ℝ) * θ) =
        a (k + 1) * Real.cos (((m : ℝ) - ((k + 1 : ℕ) : ℝ)) * θ) +
        a (k + 1) * Real.cos (((m : ℝ) + ((k + 1 : ℕ) : ℝ)) * θ) from h1]
      rw [hs1.tsum_add hs2]
      ring
    -- Split the finite sum over j ∈ range N into j < m, j = m, j > m
    have hfin_split : ∑ j ∈ range N, Real.cos ((j : ℝ) * θ) * a (Int.natAbs ((m : ℤ) - (j : ℤ))) =
        a 0 * Real.cos ((m : ℝ) * θ) +
        (∑ k ∈ range m, a (k + 1) * Real.cos (((m : ℝ) - ((k + 1 : ℕ) : ℝ)) * θ)) +
        (∑ k ∈ range (N - 1 - m), a (k + 1) * Real.cos (((m : ℝ) + ((k + 1 : ℕ) : ℝ)) * θ)) := by
      have hsub1 : range N = range m ∪ {m} ∪ (range (N - 1 - m)).image (fun k => m + 1 + k) := by
        ext j
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton, Finset.mem_image]
        constructor
        · intro hj
          rcases lt_trichotomy j m with h | rfl | h
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr ⟨j - m - 1, by omega, by omega⟩
        · rintro ((h | rfl) | ⟨k, hk, rfl⟩) <;> omega
      rw [hsub1, Finset.sum_union, Finset.sum_union, Finset.sum_singleton, Finset.sum_image]
      · have h0 : Real.cos ((m : ℝ) * θ) * a (Int.natAbs ((m : ℤ) - (m : ℤ))) =
            a 0 * Real.cos ((m : ℝ) * θ) := by simp [mul_comm]
        have hleft : ∑ j ∈ range m, Real.cos ((j : ℝ) * θ) * a (Int.natAbs ((m : ℤ) - (j : ℤ))) =
            ∑ k ∈ range m, a (k + 1) * Real.cos (((m : ℝ) - ((k + 1 : ℕ) : ℝ)) * θ) := by
          refine Finset.sum_nbij (fun j => m - 1 - j) ?_ ?_ ?_ ?_
          · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
          · intro j₁ hj₁ j₂ hj₂ heq; simp only [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂; dsimp only at heq; omega
          · intro k hk; simp only [Finset.mem_coe, Finset.mem_range] at hk
            exact ⟨m - 1 - k, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
          · intro j hj; rw [Finset.mem_range] at hj
            have h1 : Int.natAbs ((m : ℤ) - (j : ℤ)) = m - 1 - j + 1 := by omega
            have h2 : ((m : ℝ) - ((m - 1 - j + 1 : ℕ) : ℝ)) = (j : ℝ) := by
              have : m - 1 - j + 1 ≤ m := by omega
              have hnat : m - (m - 1 - j + 1) = j := by omega
              have hcast : ((m - 1 - j + 1 : ℕ) : ℝ) + (j : ℝ) = (m : ℝ) := by exact_mod_cast (by omega : m - 1 - j + 1 + j = m)
              linarith
            rw [h1, h2, mul_comm]
        have hright : ∑ k ∈ range (N - 1 - m),
            Real.cos (((m + 1 + k : ℕ) : ℝ) * θ) * a (Int.natAbs ((m : ℤ) - ((m + 1 + k : ℕ) : ℤ))) =
            ∑ k ∈ range (N - 1 - m), a (k + 1) * Real.cos (((m : ℝ) + ((k + 1 : ℕ) : ℝ)) * θ) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have h1 : Int.natAbs ((m : ℤ) - ((m + 1 + k : ℕ) : ℤ)) = k + 1 := by omega
          have h2 : ((m + 1 + k : ℕ) : ℝ) = (m : ℝ) + ((k + 1 : ℕ) : ℝ) := by push_cast; ring
          rw [h1, h2, mul_comm]
        rw [h0, hleft, hright]; ring
      · intro k₁ _ k₂ _ heq; dsimp only at heq; omega
      · rw [Finset.disjoint_singleton_right, Finset.mem_range]; omega
      · rw [Finset.disjoint_right]
        intro j hj hmem
        rcases Finset.mem_image.mp hj with ⟨k, _, rfl⟩
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton] at hmem
        omega
    -- Subtract the two expressions using Summable.sum_add_tsum_nat_add
    have hs1 : Summable (fun k : ℕ => a (k + 1) * Real.cos (((m : ℝ) - ((k + 1 : ℕ) : ℝ)) * θ)) :=
      Summable.of_norm_bounded (summable_abs_succ ha) fun k => by
        rw [Real.norm_eq_abs, abs_mul]
        calc |a (k + 1)| * |Real.cos _| ≤ |a (k + 1)| * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
          _ = |a (k + 1)| := mul_one _
    have hs2 : Summable (fun k : ℕ => a (k + 1) * Real.cos (((m : ℝ) + ((k + 1 : ℕ) : ℝ)) * θ)) :=
      Summable.of_norm_bounded (summable_abs_succ ha) fun k => by
        rw [Real.norm_eq_abs, abs_mul]
        calc |a (k + 1)| * |Real.cos _| ≤ |a (k + 1)| * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
          _ = |a (k + 1)| := mul_one _
    have hsplit1 := Summable.sum_add_tsum_nat_add m hs1
    have hsplit2 := Summable.sum_add_tsum_nat_add (N - 1 - m) hs2
    have hts1 : (∑' k : ℕ, a (k + m + 1) * Real.cos (((m : ℝ) - ((k + m + 1 : ℕ) : ℝ)) * θ)) =
        ∑' k : ℕ, a (k + (m + 1)) * Real.cos (((m : ℝ) - ((k + (m + 1) : ℕ) : ℝ)) * θ) :=
      tsum_congr fun k => by rw [Nat.add_assoc]
    have hts2 : (∑' k : ℕ, a (k + (N - 1 - m) + 1) * Real.cos (((m : ℝ) + ((k + (N - 1 - m) + 1 : ℕ) : ℝ)) * θ)) =
        ∑' k : ℕ, a (k + (N - m)) * Real.cos (((m : ℝ) + ((k + (N - m) : ℕ) : ℝ)) * θ) :=
      tsum_congr fun k => by
        have hk : k + (N - 1 - m) + 1 = k + (N - m) := by omega
        rw [hk]
    rw [hts1] at hsplit1
    rw [hts2] at hsplit2
    rw [hlam_cos, hfin_split]
    linarith
  have hsin_id : ∀ m : ℕ, m < N →
      lam * Real.sin ((m : ℝ) * θ) -
        ∑ j ∈ range N, Real.sin ((j : ℝ) * θ) * a (Int.natAbs ((m : ℤ) - (j : ℤ))) =
      (∑' k : ℕ, a (k + (m + 1)) * Real.sin (((m : ℝ) - ((k + (m + 1) : ℕ) : ℝ)) * θ)) +
      (∑' k : ℕ, a (k + (N - m)) * Real.sin (((m : ℝ) + ((k + (N - m) : ℕ) : ℝ)) * θ)) := by
    intro m hm
    have hlam_sin : lam * Real.sin ((m : ℝ) * θ) =
        a 0 * Real.sin ((m : ℝ) * θ) +
        (∑' k : ℕ, a (k + 1) * Real.sin (((m : ℝ) - ((k + 1 : ℕ) : ℝ)) * θ)) +
        (∑' k : ℕ, a (k + 1) * Real.sin (((m : ℝ) + ((k + 1 : ℕ) : ℝ)) * θ)) := by
      have h1 : ∀ k : ℕ, 2 * (a (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * θ)) * Real.sin ((m : ℝ) * θ) =
          a (k + 1) * Real.sin (((m : ℝ) - ((k + 1 : ℕ) : ℝ)) * θ) +
          a (k + 1) * Real.sin (((m : ℝ) + ((k + 1 : ℕ) : ℝ)) * θ) := by
        intro k
        have ht := Real.two_mul_sin_mul_cos ((m : ℝ) * θ) (((k + 1 : ℕ) : ℝ) * θ)
        have hs1' : Real.sin ((m : ℝ) * θ - ((k + 1 : ℕ) : ℝ) * θ) =
            Real.sin (((m : ℝ) - ((k + 1 : ℕ) : ℝ)) * θ) := by ring_nf
        have hs2' : Real.sin ((m : ℝ) * θ + ((k + 1 : ℕ) : ℝ) * θ) =
            Real.sin (((m : ℝ) + ((k + 1 : ℕ) : ℝ)) * θ) := by ring_nf
        rw [hs1', hs2'] at ht
        calc 2 * (a (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * θ)) * Real.sin ((m : ℝ) * θ)
            = a (k + 1) * (2 * Real.sin ((m : ℝ) * θ) * Real.cos (((k + 1 : ℕ) : ℝ) * θ)) := by ring
          _ = a (k + 1) * (Real.sin (((m : ℝ) - ((k + 1 : ℕ) : ℝ)) * θ) +
                Real.sin (((m : ℝ) + ((k + 1 : ℕ) : ℝ)) * θ)) := by rw [ht]
          _ = a (k + 1) * Real.sin (((m : ℝ) - ((k + 1 : ℕ) : ℝ)) * θ) +
                a (k + 1) * Real.sin (((m : ℝ) + ((k + 1 : ℕ) : ℝ)) * θ) := by ring
      have hs1 : Summable (fun k : ℕ => a (k + 1) * Real.sin (((m : ℝ) - ((k + 1 : ℕ) : ℝ)) * θ)) :=
        Summable.of_norm_bounded (summable_abs_succ ha) fun k => by
          rw [Real.norm_eq_abs, abs_mul]
          calc |a (k + 1)| * |Real.sin _| ≤ |a (k + 1)| * 1 :=
                mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
            _ = |a (k + 1)| := mul_one _
      have hs2 : Summable (fun k : ℕ => a (k + 1) * Real.sin (((m : ℝ) + ((k + 1 : ℕ) : ℝ)) * θ)) :=
        Summable.of_norm_bounded (summable_abs_succ ha) fun k => by
          rw [Real.norm_eq_abs, abs_mul]
          calc |a (k + 1)| * |Real.sin _| ≤ |a (k + 1)| * 1 :=
                mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
            _ = |a (k + 1)| := mul_one _
      rw [hlam_def]; unfold toeplitzSymbol
      rw [add_mul, ← tsum_mul_left, ← tsum_mul_right]
      simp_rw [show ∀ k : ℕ, 2 * (a (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * θ)) * Real.sin ((m : ℝ) * θ) =
        a (k + 1) * Real.sin (((m : ℝ) - ((k + 1 : ℕ) : ℝ)) * θ) +
        a (k + 1) * Real.sin (((m : ℝ) + ((k + 1 : ℕ) : ℝ)) * θ) from h1]
      rw [hs1.tsum_add hs2]
      ring
    have hfin_split : ∑ j ∈ range N, Real.sin ((j : ℝ) * θ) * a (Int.natAbs ((m : ℤ) - (j : ℤ))) =
        a 0 * Real.sin ((m : ℝ) * θ) +
        (∑ k ∈ range m, a (k + 1) * Real.sin (((m : ℝ) - ((k + 1 : ℕ) : ℝ)) * θ)) +
        (∑ k ∈ range (N - 1 - m), a (k + 1) * Real.sin (((m : ℝ) + ((k + 1 : ℕ) : ℝ)) * θ)) := by
      have hsub1 : range N = range m ∪ {m} ∪ (range (N - 1 - m)).image (fun k => m + 1 + k) := by
        ext j
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton, Finset.mem_image]
        constructor
        · intro hj
          rcases lt_trichotomy j m with h | rfl | h
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr ⟨j - m - 1, by omega, by omega⟩
        · rintro ((h | rfl) | ⟨k, hk, rfl⟩) <;> omega
      rw [hsub1, Finset.sum_union, Finset.sum_union, Finset.sum_singleton, Finset.sum_image]
      · have h0 : Real.sin ((m : ℝ) * θ) * a (Int.natAbs ((m : ℤ) - (m : ℤ))) =
            a 0 * Real.sin ((m : ℝ) * θ) := by simp [mul_comm]
        have hleft : ∑ j ∈ range m, Real.sin ((j : ℝ) * θ) * a (Int.natAbs ((m : ℤ) - (j : ℤ))) =
            ∑ k ∈ range m, a (k + 1) * Real.sin (((m : ℝ) - ((k + 1 : ℕ) : ℝ)) * θ) := by
          refine Finset.sum_nbij (fun j => m - 1 - j) ?_ ?_ ?_ ?_
          · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
          · intro j₁ hj₁ j₂ hj₂ heq; simp only [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂; dsimp only at heq; omega
          · intro k hk; simp only [Finset.mem_coe, Finset.mem_range] at hk
            exact ⟨m - 1 - k, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
          · intro j hj; rw [Finset.mem_range] at hj
            have h1 : Int.natAbs ((m : ℤ) - (j : ℤ)) = m - 1 - j + 1 := by omega
            have h2 : ((m : ℝ) - ((m - 1 - j + 1 : ℕ) : ℝ)) = (j : ℝ) := by
              have hcast : ((m - 1 - j + 1 : ℕ) : ℝ) + (j : ℝ) = (m : ℝ) := by exact_mod_cast (by omega : m - 1 - j + 1 + j = m)
              linarith
            rw [h1, h2, mul_comm]
        have hright : ∑ k ∈ range (N - 1 - m),
            Real.sin (((m + 1 + k : ℕ) : ℝ) * θ) * a (Int.natAbs ((m : ℤ) - ((m + 1 + k : ℕ) : ℤ))) =
            ∑ k ∈ range (N - 1 - m), a (k + 1) * Real.sin (((m : ℝ) + ((k + 1 : ℕ) : ℝ)) * θ) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have h1 : Int.natAbs ((m : ℤ) - ((m + 1 + k : ℕ) : ℤ)) = k + 1 := by omega
          have h2 : ((m + 1 + k : ℕ) : ℝ) = (m : ℝ) + ((k + 1 : ℕ) : ℝ) := by push_cast; ring
          rw [h1, h2, mul_comm]
        rw [h0, hleft, hright]; ring
      · intro k₁ _ k₂ _ heq; dsimp only at heq; omega
      · rw [Finset.disjoint_singleton_right, Finset.mem_range]; omega
      · rw [Finset.disjoint_right]
        intro j hj hmem
        rcases Finset.mem_image.mp hj with ⟨k, _, rfl⟩
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton] at hmem
        omega
    have hs1 : Summable (fun k : ℕ => a (k + 1) * Real.sin (((m : ℝ) - ((k + 1 : ℕ) : ℝ)) * θ)) :=
      Summable.of_norm_bounded (summable_abs_succ ha) fun k => by
        rw [Real.norm_eq_abs, abs_mul]
        calc |a (k + 1)| * |Real.sin _| ≤ |a (k + 1)| * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
          _ = |a (k + 1)| := mul_one _
    have hs2 : Summable (fun k : ℕ => a (k + 1) * Real.sin (((m : ℝ) + ((k + 1 : ℕ) : ℝ)) * θ)) :=
      Summable.of_norm_bounded (summable_abs_succ ha) fun k => by
        rw [Real.norm_eq_abs, abs_mul]
        calc |a (k + 1)| * |Real.sin _| ≤ |a (k + 1)| * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
          _ = |a (k + 1)| := mul_one _
    have hsplit1 := Summable.sum_add_tsum_nat_add m hs1
    have hsplit2 := Summable.sum_add_tsum_nat_add (N - 1 - m) hs2
    have hts1 : (∑' k : ℕ, a (k + m + 1) * Real.sin (((m : ℝ) - ((k + m + 1 : ℕ) : ℝ)) * θ)) =
        ∑' k : ℕ, a (k + (m + 1)) * Real.sin (((m : ℝ) - ((k + (m + 1) : ℕ) : ℝ)) * θ) :=
      tsum_congr fun k => by rw [Nat.add_assoc]
    have hts2 : (∑' k : ℕ, a (k + (N - 1 - m) + 1) * Real.sin (((m : ℝ) + ((k + (N - 1 - m) + 1 : ℕ) : ℝ)) * θ)) =
        ∑' k : ℕ, a (k + (N - m)) * Real.sin (((m : ℝ) + ((k + (N - m) : ℕ) : ℝ)) * θ) :=
      tsum_congr fun k => by
        have hk : k + (N - 1 - m) + 1 = k + (N - m) := by omega
        rw [hk]
    rw [hts1] at hsplit1
    rw [hts2] at hsplit2
    rw [hlam_sin, hfin_split]
    linarith
  -- Bound Rc m and Rs m for m < N
  have hbound_in : ∀ m : ℕ, m < N →
      |Rc m| ≤ (∑' k : ℕ, |a (k + (m + 1))|) + (∑' k : ℕ, |a (k + (N - m))|) ∧
      |Rs m| ≤ (∑' k : ℕ, |a (k + (m + 1))|) + (∑' k : ℕ, |a (k + (N - m))|) := by
    intro m hm
    have h1 : ∀ (g : ℕ → ℝ) (shift : ℕ), (∀ k, |g k| ≤ 1) →
        |∑' k : ℕ, a (k + shift) * g k| ≤ ∑' k : ℕ, |a (k + shift)| := by
      intro g shift hg
      have hs : Summable (fun k : ℕ => |a (k + shift)|) := ha.comp_injective (add_left_injective shift)
      have hs' : Summable (fun k : ℕ => ‖a (k + shift) * g k‖) :=
        Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => by
          rw [Real.norm_eq_abs, abs_mul]
          calc |a (k + shift)| * |g k| ≤ |a (k + shift)| * 1 :=
                mul_le_mul_of_nonneg_left (hg k) (abs_nonneg _)
            _ = |a (k + shift)| := mul_one _) hs
      calc |∑' k : ℕ, a (k + shift) * g k|
          ≤ ∑' k : ℕ, ‖a (k + shift) * g k‖ := norm_tsum_le_tsum_norm hs'
        _ ≤ ∑' k : ℕ, |a (k + shift)| := Summable.tsum_le_tsum (fun k => by
            rw [Real.norm_eq_abs, abs_mul]
            calc |a (k + shift)| * |g k| ≤ |a (k + shift)| * 1 :=
                  mul_le_mul_of_nonneg_left (hg k) (abs_nonneg _)
              _ = |a (k + shift)| := mul_one _) hs' hs
    constructor
    · rw [hRc_val m, if_pos hm, hcos_id m hm]
      exact le_trans (abs_add_le _ _) (add_le_add
        (h1 _ (m + 1) fun k => Real.abs_cos_le_one _)
        (h1 _ (N - m) fun k => Real.abs_cos_le_one _))
    · rw [hRs_val m, if_pos hm, hsin_id m hm]
      exact le_trans (abs_add_le _ _) (add_le_add
        (h1 _ (m + 1) fun k => Real.abs_sin_le_one _)
        (h1 _ (N - m) fun k => Real.abs_sin_le_one _))
  have htail_le_S : ∀ m : ℕ, ∑' k : ℕ, |a (k + m)| ≤ S := by
    intro m
    have := Summable.sum_add_tsum_nat_add m ha
    have hnn : 0 ≤ ∑ k ∈ range m, |a k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  -- Sum over m < N
  have hsum_in : ∑ m ∈ range N, (Rc m ^ 2 + Rs m ^ 2) ≤
      8 * δ ^ 2 * (N : ℝ) + 16 * (K : ℝ) * C ^ 2 := by
    have hterm : ∀ m ∈ range N, Rc m ^ 2 + Rs m ^ 2 ≤
        if K ≤ m ∧ m + K ≤ N then 8 * δ ^ 2 else 8 * C ^ 2 := by
      intro m hm
      rw [Finset.mem_range] at hm
      obtain ⟨hc, hs⟩ := hbound_in m hm
      split_ifs with hmid
      · have h1 : ∑' k : ℕ, |a (k + (m + 1))| < δ := hK_tail (m + 1) (by omega)
        have h2 : ∑' k : ℕ, |a (k + (N - m))| < δ := hK_tail (N - m) (by omega)
        have hc' : |Rc m| ≤ 2 * δ := by linarith
        have hs' : |Rs m| ≤ 2 * δ := by linarith
        have hc2 : Rc m ^ 2 ≤ 4 * δ ^ 2 := by
          rw [← sq_abs]
          have := pow_le_pow_left₀ (abs_nonneg (Rc m)) hc' 2
          linarith [show (2 * δ) ^ 2 = 4 * δ ^ 2 by ring]
        have hs2 : Rs m ^ 2 ≤ 4 * δ ^ 2 := by
          rw [← sq_abs]
          have := pow_le_pow_left₀ (abs_nonneg (Rs m)) hs' 2
          linarith [show (2 * δ) ^ 2 = 4 * δ ^ 2 by ring]
        linarith
      · have h1 := htail_le_S (m + 1)
        have h2 := htail_le_S (N - m)
        have hc' : |Rc m| ≤ C := by linarith
        have hs' : |Rs m| ≤ C := by linarith
        have hc2 : Rc m ^ 2 ≤ C ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg (Rc m)) hc' 2
        have hs2 : Rs m ^ 2 ≤ C ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg (Rs m)) hs' 2
        linarith [sq_nonneg C]
    have hbd_card : ((range N).filter (fun m => ¬ (K ≤ m ∧ m + K ≤ N))).card ≤ 2 * K := by
      have hsub : (range N).filter (fun m => ¬ (K ≤ m ∧ m + K ≤ N)) ⊆
          range K ∪ Finset.Ico (N - K) N := by
        intro m hm
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ico] at hm ⊢
        omega
      calc ((range N).filter (fun m => ¬ (K ≤ m ∧ m + K ≤ N))).card
          ≤ (range K ∪ Finset.Ico (N - K) N).card := Finset.card_le_card hsub
        _ ≤ (range K).card + (Finset.Ico (N - K) N).card := Finset.card_union_le _ _
        _ ≤ 2 * K := by rw [Finset.card_range, Nat.card_Ico]; omega
    calc ∑ m ∈ range N, (Rc m ^ 2 + Rs m ^ 2)
        ≤ ∑ m ∈ range N, (if K ≤ m ∧ m + K ≤ N then 8 * δ ^ 2 else 8 * C ^ 2) :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ m ∈ range N, (8 * δ ^ 2 + if ¬ (K ≤ m ∧ m + K ≤ N) then 8 * C ^ 2 else 0) :=
          Finset.sum_le_sum fun m _ => by split_ifs <;> linarith [sq_nonneg δ, sq_nonneg C]
      _ = 8 * δ ^ 2 * (N : ℝ) +
          ((range N).filter (fun m => ¬ (K ≤ m ∧ m + K ≤ N))).card * (8 * C ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ 8 * δ ^ 2 * (N : ℝ) + (2 * (K : ℝ)) * (8 * C ^ 2) := by
          gcongr; exact_mod_cast hbd_card
      _ = 8 * δ ^ 2 * (N : ℝ) + 16 * (K : ℝ) * C ^ 2 := by ring
  -- Sum over m ≥ N (tail of ℓ² norm)
  have hsum_out : ∑' r : ℕ, (Rc (N + r) ^ 2 + Rs (N + r) ^ 2) ≤
      2 * C * ((K : ℝ) * C + (N : ℝ) * δ) := by
    have hpt : ∀ r : ℕ, Rc (N + r) ^ 2 + Rs (N + r) ^ 2 ≤
        2 * C * ∑ j ∈ range N, |a (N + r - j)| := by
      intro r
      have hbd1 : |Rc (N + r)| ≤ ∑ j ∈ range N, |a (N + r - j)| := by
        rw [hRc_val (N + r), if_neg (by omega), zero_sub, abs_neg]
        calc |∑ j ∈ range N, Real.cos ((j : ℝ) * θ) * a (Int.natAbs (((N + r : ℕ) : ℤ) - (j : ℤ)))|
            ≤ ∑ j ∈ range N, |Real.cos ((j : ℝ) * θ) * a (Int.natAbs (((N + r : ℕ) : ℤ) - (j : ℤ)))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j ∈ range N, |a (N + r - j)| := Finset.sum_le_sum fun j hj => by
              rw [Finset.mem_range] at hj
              have heq : Int.natAbs (((N + r : ℕ) : ℤ) - (j : ℤ)) = N + r - j := by omega
              rw [heq, abs_mul]
              calc |Real.cos _| * |a (N + r - j)| ≤ 1 * |a (N + r - j)| :=
                    mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)
                _ = |a (N + r - j)| := one_mul _
      have hbd2 : |Rs (N + r)| ≤ ∑ j ∈ range N, |a (N + r - j)| := by
        rw [hRs_val (N + r), if_neg (by omega), zero_sub, abs_neg]
        calc |∑ j ∈ range N, Real.sin ((j : ℝ) * θ) * a (Int.natAbs (((N + r : ℕ) : ℤ) - (j : ℤ)))|
            ≤ ∑ j ∈ range N, |Real.sin ((j : ℝ) * θ) * a (Int.natAbs (((N + r : ℕ) : ℤ) - (j : ℤ)))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j ∈ range N, |a (N + r - j)| := Finset.sum_le_sum fun j hj => by
              rw [Finset.mem_range] at hj
              have heq : Int.natAbs (((N + r : ℕ) : ℤ) - (j : ℤ)) = N + r - j := by omega
              rw [heq, abs_mul]
              calc |Real.sin _| * |a (N + r - j)| ≤ 1 * |a (N + r - j)| :=
                    mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg _)
                _ = |a (N + r - j)| := one_mul _
      have hsum_le_C : ∑ j ∈ range N, |a (N + r - j)| ≤ C := by
        have hcol := summable_row_abs ha (N + r)
        calc ∑ j ∈ range N, |a (N + r - j)|
            = ∑ j ∈ range N, |a (Int.natAbs (((N + r : ℕ) : ℤ) - (j : ℤ)))| :=
              Finset.sum_congr rfl fun j hj => by
                rw [Finset.mem_range] at hj; congr 2; omega
          _ ≤ ∑' j : ℕ, |a (Int.natAbs (((N + r : ℕ) : ℤ) - (j : ℤ)))| :=
              Summable.sum_le_tsum _ (fun j _ => abs_nonneg _) hcol.1
          _ ≤ 2 * S := hcol.2
          _ ≤ C := by linarith
      have hc2 : Rc (N + r) ^ 2 ≤ C * ∑ j ∈ range N, |a (N + r - j)| := by
        rw [← sq_abs, sq]
        exact mul_le_mul (le_trans hbd1 hsum_le_C) hbd1 (abs_nonneg _) (le_of_lt hC_pos)
      have hs2 : Rs (N + r) ^ 2 ≤ C * ∑ j ∈ range N, |a (N + r - j)| := by
        rw [← sq_abs, sq]
        exact mul_le_mul (le_trans hbd2 hsum_le_C) hbd2 (abs_nonneg _) (le_of_lt hC_pos)
      linarith
    have hsum_rhs_j : ∀ j ∈ range N, Summable (fun r : ℕ => |a (N + r - j)|) := by
      intro j hj
      rw [Finset.mem_range] at hj
      refine (ha.comp_injective (add_left_injective (N - j))).congr fun r => ?_
      simp only [Function.comp_apply]
      congr 2; omega
    have hsum_rhs : Summable (fun r : ℕ => 2 * C * ∑ j ∈ range N, |a (N + r - j)|) :=
      (summable_sum hsum_rhs_j).mul_left (2 * C)
    have hsum_lhs : Summable (fun r : ℕ => Rc (N + r) ^ 2 + Rs (N + r) ^ 2) :=
      Summable.of_nonneg_of_le (fun r => by positivity) hpt hsum_rhs
    calc ∑' r : ℕ, (Rc (N + r) ^ 2 + Rs (N + r) ^ 2)
        ≤ ∑' r : ℕ, (2 * C * ∑ j ∈ range N, |a (N + r - j)|) :=
          Summable.tsum_le_tsum hpt hsum_lhs hsum_rhs
      _ = 2 * C * ∑' r : ℕ, ∑ j ∈ range N, |a (N + r - j)| := tsum_mul_left
      _ = 2 * C * ∑ j ∈ range N, ∑' r : ℕ, |a (N + r - j)| := by
          rw [Summable.tsum_finsetSum hsum_rhs_j]
      _ ≤ 2 * C * ((K : ℝ) * C + (N : ℝ) * δ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hterm_j : ∀ j ∈ range N, (∑' r : ℕ, |a (N + r - j)|) ≤
              if K ≤ N - j then δ else C := by
            intro j hj
            rw [Finset.mem_range] at hj
            have hshift : (∑' r : ℕ, |a (N + r - j)|) = ∑' r : ℕ, |a (r + (N - j))| :=
              tsum_congr fun r => by congr 2; omega
            rw [hshift]
            split_ifs with hge
            · exact le_of_lt (hK_tail (N - j) hge)
            · exact le_trans (htail_le_S (N - j)) (by linarith)
          have hcard_j : ((range N).filter (fun j => ¬ K ≤ N - j)).card ≤ K := by
            have hsub : (range N).filter (fun j => ¬ K ≤ N - j) ⊆ Finset.Ico (N - K) N := by
              intro j hj
              simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hj ⊢; omega
            calc ((range N).filter (fun j => ¬ K ≤ N - j)).card
                ≤ (Finset.Ico (N - K) N).card := Finset.card_le_card hsub
              _ ≤ K := by rw [Nat.card_Ico]; omega
          calc ∑ j ∈ range N, ∑' r : ℕ, |a (N + r - j)|
              ≤ ∑ j ∈ range N, (if K ≤ N - j then δ else C) := Finset.sum_le_sum hterm_j
            _ ≤ ∑ j ∈ range N, (δ + if ¬ K ≤ N - j then C else 0) :=
                Finset.sum_le_sum fun j _ => by split_ifs <;> linarith [hδ_pos, hC_pos]
            _ = (N : ℝ) * δ + ((range N).filter (fun j => ¬ K ≤ N - j)).card * C := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
                  Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
            _ ≤ (K : ℝ) * C + (N : ℝ) * δ := by
                have hc : (((range N).filter (fun j => ¬ K ≤ N - j)).card : ℝ) ≤ (K : ℝ) := by
                  exact_mod_cast hcard_j
                have hm := mul_le_mul_of_nonneg_right hc (le_of_lt hC_pos)
                linarith
  -- Combine inside + outside sums
  have hnorm_c : ‖(lam • ContinuousLinearMap.id ℝ L2 - T) cN‖ ^ 2 = ∑' m : ℕ, Rc m ^ 2 := by
    have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
      ((lam • ContinuousLinearMap.id ℝ L2 - T) cN)
    simpa [Rc, Real.norm_eq_abs, sq_abs] using h
  have hnorm_s : ‖(lam • ContinuousLinearMap.id ℝ L2 - T) sN‖ ^ 2 = ∑' m : ℕ, Rs m ^ 2 := by
    have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
      ((lam • ContinuousLinearMap.id ℝ L2 - T) sN)
    simpa [Rs, Real.norm_eq_abs, sq_abs] using h
  have hsum_c : Summable (fun m : ℕ => Rc m ^ 2) := by
    simpa [Rc, Real.norm_eq_abs, sq_abs] using
      (lp.memℓp ((lam • ContinuousLinearMap.id ℝ L2 - T) cN)).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
  have hsum_s : Summable (fun m : ℕ => Rs m ^ 2) := by
    simpa [Rs, Real.norm_eq_abs, sq_abs] using
      (lp.memℓp ((lam • ContinuousLinearMap.id ℝ L2 - T) sN)).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
  have hsum_tot : Summable (fun m : ℕ => Rc m ^ 2 + Rs m ^ 2) := hsum_c.add hsum_s
  rw [hnorm_c, hnorm_s, ← hsum_c.tsum_add hsum_s, ← Summable.sum_add_tsum_nat_add N hsum_tot]
  have htail_comm : (∑' r : ℕ, (Rc (r + N) ^ 2 + Rs (r + N) ^ 2)) =
      ∑' r : ℕ, (Rc (N + r) ^ 2 + Rs (N + r) ^ 2) :=
    tsum_congr fun r => by rw [Nat.add_comm r N]
  rw [htail_comm]
  have h18_le : 18 * (K : ℝ) * C ^ 2 < ε ^ 2 * (N : ℝ) / 2 := by
    have h1 : 40 * (K : ℝ) * C ^ 2 / ε ^ 2 < (N : ℝ) := lt_of_lt_of_le hN₁ (by exact_mod_cast hNN1)
    have h2 : 40 * (K : ℝ) * C ^ 2 < ε ^ 2 * (N : ℝ) := by
      have := (div_lt_iff₀ (by positivity : 0 < ε ^ 2)).mp h1; linarith
    have hKC_nn : 0 ≤ (K : ℝ) * C ^ 2 := mul_nonneg (Nat.cast_nonneg K) (sq_nonneg C)
    linarith
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hεN_pos : 0 < ε ^ 2 * (N : ℝ) := mul_pos (sq_pos_of_pos hε) hN_pos
  have hδN := mul_le_mul_of_nonneg_right hδ_small hN_nn
  linarith [hsum_in, hsum_out, h18_le, hδN, hεN_pos]

/-! ## Part 2E. Spectrum characterization: `spectrum ℝ T = Set.range (toeplitzSymbol a)` -/

private theorem toeplitz_spectrum_eq {a : ℕ → ℝ} (ha : Summable (fun k => |a k|))
    (T : L2 →L[ℝ] L2) (hT : ∀ i j : ℕ, T (lp.single 2 j 1) i = a (Int.natAbs ((i : ℤ) - (j : ℤ)))) :
    spectrum ℝ T = Set.range (toeplitzSymbol a) ∧
    Set.range (toeplitzSymbol a) =
      Set.Icc (sInf (Set.range (toeplitzSymbol a))) (sSup (Set.range (toeplitzSymbol a))) := by
  have hIcc := toeplitzSymbol_range_eq_Icc ha
  refine ⟨Set.Subset.antisymm ?_ ?_, hIcc⟩
  · -- spectrum ℝ T ⊆ Set.range (toeplitzSymbol a)
    intro lam hlam
    rw [hIcc]
    by_contra hnot
    simp only [Set.mem_Icc, not_and_or, not_le] at hnot
    set A : L2 →L[ℝ] L2 := lam • ContinuousLinearMap.id ℝ L2 - T
    have hcoerc : ∃ δ : ℝ, 0 < δ ∧ ∀ x : L2, δ * ‖x‖ ^ 2 ≤ |@inner ℝ L2 _ x (A x)| := by
      rcases hnot with hlt | hgt
      · refine ⟨sInf (Set.range (toeplitzSymbol a)) - lam, by linarith, fun x => ?_⟩
        have hq := (toeplitz_l2_quad_bounds ha T hT x).1
        have hinner : @inner ℝ L2 _ x (A x) = lam * ‖x‖ ^ 2 - @inner ℝ L2 _ x (T x) := by
          simp [A, inner_sub_right, real_inner_smul_right]
        rw [hinner, abs_of_nonpos (by nlinarith)]
        nlinarith
      · refine ⟨lam - sSup (Set.range (toeplitzSymbol a)), by linarith, fun x => ?_⟩
        have hq := (toeplitz_l2_quad_bounds ha T hT x).2
        have hinner : @inner ℝ L2 _ x (A x) = lam * ‖x‖ ^ 2 - @inner ℝ L2 _ x (T x) := by
          simp [A, inner_sub_right, real_inner_smul_right]
        rw [hinner, abs_of_nonneg (by nlinarith)]
        nlinarith
    obtain ⟨δ, hδ_pos, hcoerc⟩ := hcoerc
    have hbd_below : ∀ x : L2, δ * ‖x‖ ≤ ‖A x‖ := by
      intro x
      by_cases hx : x = 0
      · subst hx; simp
      · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
        have h1 := hcoerc x
        have h2 : |@inner ℝ L2 _ x (A x)| ≤ ‖x‖ * ‖A x‖ := abs_real_inner_le_norm x (A x)
        nlinarith
    have hinj : Function.Injective A := by
      intro x y hxy
      have h1 : δ * ‖x - y‖ ≤ ‖A (x - y)‖ := hbd_below (x - y)
      rw [map_sub, hxy, sub_self, norm_zero] at h1
      have h2 : ‖x - y‖ = 0 := le_antisymm (by nlinarith) (norm_nonneg _)
      exact sub_eq_zero.mp (norm_eq_zero.mp h2)
    have hclosed : IsClosed (LinearMap.range A.toLinearMap : Set L2) := by
      rw [← isSeqClosed_iff_isClosed]
      intro u y hu hlim
      choose x hx using hu
      have hcauchy : CauchySeq x := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq (δ * ε) (by positivity)
        refine ⟨N, fun m hm n hn => ?_⟩
        have h1 := hN m hm n hn
        rw [dist_eq_norm, ← hx m, ← hx n, ← map_sub] at h1
        have h2 := hbd_below (x m - x n)
        rw [dist_eq_norm]
        exact lt_of_mul_lt_mul_left (lt_of_le_of_lt h2 h1) (le_of_lt hδ_pos)
      obtain ⟨x0, hx0⟩ := cauchySeq_tendsto_of_complete hcauchy
      have hAx0 : Tendsto (fun n => A (x n)) atTop (𝓝 (A x0)) :=
        (A.continuous.tendsto x0).comp hx0
      have hAx0' : Tendsto u atTop (𝓝 (A x0)) := hAx0.congr fun n => hx n
      have hy : A x0 = y := tendsto_nhds_unique hAx0' hlim
      exact ⟨x0, hy⟩
    have hsurj : Function.Surjective A := by
      let R : Submodule ℝ L2 := LinearMap.range A.toLinearMap
      have : CompleteSpace R := hclosed.completeSpace_coe
      have horth : Rᗮ = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro y hy
        have hAy : A y ∈ R := ⟨y, rfl⟩
        have h0 : @inner ℝ L2 _ y (A y) = 0 := by
          rw [real_inner_comm]
          exact hy (A y) hAy
        have h1 := hcoerc y
        rw [h0, abs_zero] at h1
        have h2 : ‖y‖ ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp h2)
      have htop : R = ⊤ := by
        rw [← Submodule.orthogonal_orthogonal R, horth]
        ext x; simp
      intro y
      have hy : y ∈ R := by rw [htop]; trivial
      exact hy
    have hunit : IsUnit A := by
      let e : L2 ≃L[ℝ] L2 :=
        ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj)
      exact ⟨⟨A, e.symm.toContinuousLinearMap,
        ContinuousLinearMap.ext fun x => e.apply_symm_apply x,
        ContinuousLinearMap.ext fun x => e.symm_apply_apply x⟩, rfl⟩
    exact hlam hunit
  · -- Set.range (toeplitzSymbol a) ⊆ spectrum ℝ T
    rintro lam ⟨θ, rfl⟩
    intro hunit
    obtain ⟨u, hu⟩ := hunit
    set Sinv : L2 →L[ℝ] L2 := (u⁻¹ : (L2 →L[ℝ] L2)ˣ).val
    set ε : ℝ := 1 / (‖Sinv‖ + 1)
    have hε : 0 < ε := by positivity
    obtain ⟨N₀, hN₀, hWeyl⟩ := weyl_real_estimate ha T hT θ hε
    obtain ⟨hnorm, hres⟩ := hWeyl N₀ le_rfl
    set cN : L2 := ∑ j ∈ range N₀, Real.cos ((j : ℝ) * θ) • lp.single 2 j (1 : ℝ)
    set sN : L2 := ∑ j ∈ range N₀, Real.sin ((j : ℝ) * θ) • lp.single 2 j (1 : ℝ)
    have hinv_id : ∀ x : L2, Sinv ((toeplitzSymbol a θ • ContinuousLinearMap.id ℝ L2 - T) x) = x := by
      intro x
      have hmul : Sinv * (toeplitzSymbol a θ • ContinuousLinearMap.id ℝ L2 - T) = 1 := by
        have halg : (algebraMap ℝ (L2 →L[ℝ] L2)) (toeplitzSymbol a θ) =
            toeplitzSymbol a θ • ContinuousLinearMap.id ℝ L2 := by
          ext x; simp [Algebra.algebraMap_eq_smul_one]
        simp [Sinv, hu, halg]
      exact congrArg (fun f : L2 →L[ℝ] L2 => f x) hmul
    have hc_le : ‖cN‖ ≤ ‖Sinv‖ * ‖(toeplitzSymbol a θ • ContinuousLinearMap.id ℝ L2 - T) cN‖ := by
      conv_lhs => rw [← hinv_id cN]
      exact Sinv.le_opNorm _
    have hs_le : ‖sN‖ ≤ ‖Sinv‖ * ‖(toeplitzSymbol a θ • ContinuousLinearMap.id ℝ L2 - T) sN‖ := by
      conv_lhs => rw [← hinv_id sN]
      exact Sinv.le_opNorm _
    have hc2 : ‖cN‖ ^ 2 ≤ ‖Sinv‖ ^ 2 * ‖(toeplitzSymbol a θ • ContinuousLinearMap.id ℝ L2 - T) cN‖ ^ 2 := by
      nlinarith [norm_nonneg cN, norm_nonneg Sinv,
        norm_nonneg ((toeplitzSymbol a θ • ContinuousLinearMap.id ℝ L2 - T) cN)]
    have hs2 : ‖sN‖ ^ 2 ≤ ‖Sinv‖ ^ 2 * ‖(toeplitzSymbol a θ • ContinuousLinearMap.id ℝ L2 - T) sN‖ ^ 2 := by
      nlinarith [norm_nonneg sN, norm_nonneg Sinv,
        norm_nonneg ((toeplitzSymbol a θ • ContinuousLinearMap.id ℝ L2 - T) sN)]
    have hSε : ‖Sinv‖ * ε < 1 := by
      dsimp only [ε]
      rw [mul_one_div, div_lt_one (by positivity)]
      linarith
    have hSε2 : ‖Sinv‖ ^ 2 * ε ^ 2 ≤ 1 := by
      have hnn : 0 ≤ ‖Sinv‖ * ε := mul_nonneg (norm_nonneg Sinv) (le_of_lt hε)
      have h1 : (‖Sinv‖ * ε) ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ hnn (le_of_lt hSε) 2
      linarith [show (‖Sinv‖ * ε) ^ 2 = ‖Sinv‖ ^ 2 * ε ^ 2 by ring]
    have hNpos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast hN₀
    nlinarith [sq_nonneg ‖Sinv‖]

/-! ## Part 3 & 4. Finite `N × N` Toeplitz truncations: containment and approximation -/

private lemma toeplitzMatrix_isHermitian (a : ℕ → ℝ) (N : ℕ) :
    (toeplitzMatrix a N).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, toeplitzMatrix, Matrix.of_apply]
  congr 1
  omega

private theorem finite_eigenvalue_containment (a : ℕ → ℝ) (ha : Summable (fun k => |a k|))
    (N : ℕ) (_hN : 1 ≤ N) :
    (toeplitzMatrix a N).IsHermitian ∧
    ∀ (hH : (toeplitzMatrix a N).IsHermitian) (k : Fin N),
      sInf (Set.range (toeplitzSymbol a)) ≤ hH.eigenvalues k ∧
      hH.eigenvalues k ≤ sSup (Set.range (toeplitzSymbol a)) := by
  refine ⟨toeplitzMatrix_isHermitian a N, fun hH k => ?_⟩
  let v : Fin N → ℝ := fun i => (hH.eigenvectorBasis k).ofLp i
  have hv_norm : ∑ i : Fin N, v i ^ 2 = 1 := by
    have h1 := hH.eigenvectorBasis.orthonormal.1 k
    rw [EuclideanSpace.norm_eq] at h1
    have h2 : ∑ i : Fin N, ‖(hH.eigenvectorBasis k).ofLp i‖ ^ 2 = 1 := by
      have hsq := congrArg (fun t => t ^ 2) h1
      rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), one_pow] at hsq
      exact hsq
    simpa [v, Real.norm_eq_abs, sq_abs] using h2
  have hv_eig : (toeplitzMatrix a N).mulVec v = (hH.eigenvalues k) • v :=
    hH.mulVec_eigenvectorBasis k
  have hquad : ∑ i : Fin N, ∑ j : Fin N,
      v i * a (Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ))) * v j = hH.eigenvalues k := by
    have h1 : ∀ i : Fin N, ∑ j : Fin N, v i * a (Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ))) * v j =
        v i * ((toeplitzMatrix a N).mulVec v i) := by
      intro i
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [toeplitzMatrix]; ring
    simp_rw [h1, hv_eig, Pi.smul_apply, smul_eq_mul]
    have h2 : ∑ i : Fin N, v i * (hH.eigenvalues k * v i) =
        hH.eigenvalues k * ∑ i : Fin N, v i ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [h2, hv_norm, mul_one]
  have hbd := finite_quadratic_form_bounds ha N v
  simp only [hv_norm, mul_one, hquad] at hbd
  exact hbd

private theorem finite_eigenvalue_approx (a : ℕ → ℝ) (ha : Summable (fun k => |a k|))
    (lam : ℝ) (hlam : lam ∈ Set.range (toeplitzSymbol a)) (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ (hH : (toeplitzMatrix a N).IsHermitian),
        ∃ k : Fin N, |hH.eigenvalues k - lam| < ε := by
  rcases hlam with ⟨θ, rfl⟩
  obtain ⟨T, hT, _⟩ := toeplitz_exists_unique ha
  obtain ⟨N₀, hN₀, hWeyl⟩ := weyl_real_estimate ha T hT θ hε
  refine ⟨N₀, fun N hN hH => ?_⟩
  have hN1 : 1 ≤ N := le_trans hN₀ hN
  obtain ⟨hnorm, hres⟩ := hWeyl N hN
  set cN : L2 := ∑ j ∈ range N, Real.cos ((j : ℝ) * θ) • lp.single 2 j (1 : ℝ)
  set sN : L2 := ∑ j ∈ range N, Real.sin ((j : ℝ) * θ) • lp.single 2 j (1 : ℝ)
  let cv : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun i : Fin N => Real.cos ((i.1 : ℝ) * θ))
  let sv : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun i : Fin N => Real.sin ((i.1 : ℝ) * θ))
  -- Truncated residual is ≤ full ℓ² residual
  have hlp_sum : ∀ (s : Finset ℕ) (f : ℕ → L2) (m : ℕ), (∑ j ∈ s, f j) m = ∑ j ∈ s, (f j) m := by
    intro s f m
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, lp.coeFn_add, Pi.add_apply, ih]
  have htrunc_le : ∀ (f : ℕ → ℝ) (v : L2),
      v = ∑ j ∈ range N, f j • lp.single 2 j (1 : ℝ) →
      ∑ i : Fin N, (toeplitzSymbol a θ * f i.1 -
        ((toeplitzMatrix a N).mulVec (fun j : Fin N => f j.1) i)) ^ 2 ≤
        ‖(toeplitzSymbol a θ • ContinuousLinearMap.id ℝ L2 - T) v‖ ^ 2 := by
    intro f v hv
    have hnorm_v : ‖(toeplitzSymbol a θ • ContinuousLinearMap.id ℝ L2 - T) v‖ ^ 2 =
        ∑' m : ℕ, (((toeplitzSymbol a θ • ContinuousLinearMap.id ℝ L2 - T) v) m) ^ 2 := by
      have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
        ((toeplitzSymbol a θ • ContinuousLinearMap.id ℝ L2 - T) v)
      simpa [Real.norm_eq_abs, sq_abs] using h
    have hsum_v : Summable (fun m : ℕ => (((toeplitzSymbol a θ • ContinuousLinearMap.id ℝ L2 - T) v) m) ^ 2) := by
      simpa [Real.norm_eq_abs, sq_abs] using
        (lp.memℓp ((toeplitzSymbol a θ • ContinuousLinearMap.id ℝ L2 - T) v)).summable
          (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
    rw [hnorm_v]
    calc ∑ i : Fin N, (toeplitzSymbol a θ * f i.1 -
            ((toeplitzMatrix a N).mulVec (fun j : Fin N => f j.1) i)) ^ 2
        = ∑ m ∈ range N, (((toeplitzSymbol a θ • ContinuousLinearMap.id ℝ L2 - T) v) m) ^ 2 := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1
          simp only [hv, sub_apply, smul_apply, ContinuousLinearMap.id_apply, lp.coeFn_sub,
            lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_smul, hlp_sum,
            hT, Matrix.mulVec, dotProduct, toeplitzMatrix, Matrix.of_apply]
          have hv_i : (∑ j ∈ range N, f j * (lp.single (E := fun _ : ℕ => ℝ) 2 j (1 : ℝ)) i.1) = f i.1 := by
            rw [Finset.sum_eq_single i.1]
            · simp
            · intro j _ hji; rw [lp.single_apply_ne _ _ _ (Ne.symm hji)]; simp
            · intro hni; exact absurd (Finset.mem_range.mpr i.2) hni
          have hrhs : (∑ j ∈ range N, f j * (toeplitzSymbol a θ * (lp.single (E := fun _ : ℕ => ℝ) 2 j (1 : ℝ)) i.1 -
              a (Int.natAbs ((i.1 : ℤ) - (j : ℤ))))) =
              toeplitzSymbol a θ * (∑ j ∈ range N, f j * (lp.single (E := fun _ : ℕ => ℝ) 2 j (1 : ℝ)) i.1) -
              ∑ j ∈ range N, a (Int.natAbs ((i.1 : ℤ) - (j : ℤ))) * f j := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => by ring
          rw [hrhs, hv_i, ← Fin.sum_univ_eq_sum_range]
      _ ≤ ∑' m : ℕ, (((toeplitzSymbol a θ • ContinuousLinearMap.id ℝ L2 - T) v) m) ^ 2 :=
          Summable.sum_le_tsum (range N) (fun m _ => sq_nonneg _) hsum_v
  have hc_trunc := htrunc_le (fun j => Real.cos ((j : ℝ) * θ)) cN rfl
  have hs_trunc := htrunc_le (fun j => Real.sin ((j : ℝ) * θ)) sN rfl
  -- Spectral expansion for any w in EuclideanSpace ℝ (Fin N)
  have hspec_exp : ∀ w : EuclideanSpace ℝ (Fin N),
      ∑ i : Fin N, (toeplitzSymbol a θ * w.ofLp i - (toeplitzMatrix a N).mulVec w.ofLp i) ^ 2 =
        ∑ k : Fin N, (hH.eigenvalues k - toeplitzSymbol a θ) ^ 2 *
          (@inner ℝ (EuclideanSpace ℝ (Fin N)) _ (hH.eigenvectorBasis k) w) ^ 2 := by
    intro w
    let u : EuclideanSpace ℝ (Fin N) :=
      WithLp.toLp 2 (fun i => (toeplitzMatrix a N).mulVec w.ofLp i - toeplitzSymbol a θ * w.ofLp i)
    have hparseval := hH.eigenvectorBasis.sum_sq_inner_right u
    have hnorm_u : ‖u‖ ^ 2 =
        ∑ i : Fin N, (toeplitzSymbol a θ * w.ofLp i - (toeplitzMatrix a N).mulVec w.ofLp i) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [u, Real.norm_eq_abs, sq_abs]
      ring
    rw [← hnorm_u, ← hparseval]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hinner_k : @inner ℝ (EuclideanSpace ℝ (Fin N)) _ (hH.eigenvectorBasis k) u =
        (hH.eigenvalues k - toeplitzSymbol a θ) *
          @inner ℝ (EuclideanSpace ℝ (Fin N)) _ (hH.eigenvectorBasis k) w := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, u]
      have hsym : ∑ i : Fin N, ((toeplitzMatrix a N).mulVec w.ofLp i) * (hH.eigenvectorBasis k).ofLp i =
          hH.eigenvalues k * ∑ i : Fin N, w.ofLp i * (hH.eigenvectorBasis k).ofLp i := by
        have heig := hH.mulVec_eigenvectorBasis k
        calc ∑ i : Fin N, ((toeplitzMatrix a N).mulVec w.ofLp i) * (hH.eigenvectorBasis k).ofLp i
            = ∑ i : Fin N, ∑ j : Fin N, (toeplitzMatrix a N i j * w.ofLp j) * (hH.eigenvectorBasis k).ofLp i := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
          _ = ∑ j : Fin N, w.ofLp j * ((toeplitzMatrix a N).mulVec (hH.eigenvectorBasis k).ofLp j) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => ?_
                have hsym_entry : toeplitzMatrix a N i j = toeplitzMatrix a N j i := by
                  simp only [toeplitzMatrix, Matrix.of_apply]; congr 1; omega
                rw [hsym_entry]; ring
          _ = hH.eigenvalues k * ∑ j : Fin N, w.ofLp j * (hH.eigenvectorBasis k).ofLp j := by
                simp_rw [heig, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => by ring
      have hlin : ∑ i : Fin N, ((toeplitzMatrix a N).mulVec w.ofLp i - toeplitzSymbol a θ * w.ofLp i) *
          (hH.eigenvectorBasis k).ofLp i =
          (∑ i : Fin N, ((toeplitzMatrix a N).mulVec w.ofLp i) * (hH.eigenvectorBasis k).ofLp i) -
          toeplitzSymbol a θ * ∑ i : Fin N, w.ofLp i * (hH.eigenvectorBasis k).ofLp i := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hlin, hsym]
      ring
    rw [hinner_k, mul_pow]
  -- If every eigenvalue had |μ_k - lam| ≥ ε, we get a contradiction!
  by_contra hnone
  push Not at hnone
  have hge_c : ε ^ 2 * ‖cv‖ ^ 2 ≤
      ∑ i : Fin N, (toeplitzSymbol a θ * cv.ofLp i - (toeplitzMatrix a N).mulVec cv.ofLp i) ^ 2 := by
    rw [hspec_exp cv, ← hH.eigenvectorBasis.sum_sq_inner_right cv, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hk : ε ^ 2 ≤ (hH.eigenvalues k - toeplitzSymbol a θ) ^ 2 := by
      have h1 := hnone k
      have h2 := sq_abs (hH.eigenvalues k - toeplitzSymbol a θ)
      nlinarith [abs_nonneg (hH.eigenvalues k - toeplitzSymbol a θ)]
    exact mul_le_mul_of_nonneg_right hk (sq_nonneg _)
  have hge_s : ε ^ 2 * ‖sv‖ ^ 2 ≤
      ∑ i : Fin N, (toeplitzSymbol a θ * sv.ofLp i - (toeplitzMatrix a N).mulVec sv.ofLp i) ^ 2 := by
    rw [hspec_exp sv, ← hH.eigenvectorBasis.sum_sq_inner_right sv, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hk : ε ^ 2 ≤ (hH.eigenvalues k - toeplitzSymbol a θ) ^ 2 := by
      have h1 := hnone k
      have h2 := sq_abs (hH.eigenvalues k - toeplitzSymbol a θ)
      nlinarith [abs_nonneg (hH.eigenvalues k - toeplitzSymbol a θ)]
    exact mul_le_mul_of_nonneg_right hk (sq_nonneg _)
  have hnorms_cs : ‖cv‖ ^ 2 + ‖sv‖ ^ 2 = (N : ℝ) := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), ← Finset.sum_add_distrib]
    simp only [cv, sv, Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
    simp
  have hge_c' : ε ^ 2 * ‖cv‖ ^ 2 ≤
      ∑ i : Fin N, (toeplitzSymbol a θ * Real.cos ((i.1 : ℝ) * θ) -
        (toeplitzMatrix a N).mulVec (fun j : Fin N => Real.cos ((j.1 : ℝ) * θ)) i) ^ 2 := hge_c
  have hge_s' : ε ^ 2 * ‖sv‖ ^ 2 ≤
      ∑ i : Fin N, (toeplitzSymbol a θ * Real.sin ((i.1 : ℝ) * θ) -
        (toeplitzMatrix a N).mulVec (fun j : Fin N => Real.sin ((j.1 : ℝ) * θ)) i) ^ 2 := hge_s
  nlinarith

theorem main_proof : type_of% @OMA.S_mo_69419_c2.main :=
  ⟨parent_part1,
   fun _ ha => ⟨toeplitz_exists_unique ha, fun T hT => toeplitz_spectrum_eq ha T hT⟩,
   finite_eigenvalue_containment,
   finite_eigenvalue_approx⟩

end OMA_mo_69419_c2_Proof

theorem OMA.solution : type_of% @OMA.S_mo_69419_c2.main :=
  OMA_mo_69419_c2_Proof.main_proof
