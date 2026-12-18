import OMAStatements.S_mo_287850

open OMA.S_mo_287850 Filter Topology

namespace OMA.P_mo_287850

private lemma defect_apply_zero {R : Type*} [NormedCommRing R] (a : R) (x : ℕ → R) :
    defect a x 0 = a * x 0 := by
  simp only [defect, rankOne, sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, Pi.sub_apply,
    Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]
  ring

private lemma defect_apply_ne_zero {R : Type*} [NormedCommRing R] (a : R) (x : ℕ → R)
    {n : ℕ} (hn : n ≠ 0) : defect a x n = x n := by
  simp only [defect, rankOne, sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, Pi.sub_apply,
    Pi.smul_apply, Pi.single_eq_of_ne hn, smul_zero, sub_zero]

private lemma continuous_onePoint_of_tendsto {X : Type*} [TopologicalSpace X]
    (f : ℕ → X) (l : X) (hf : Tendsto f atTop (𝓝 l)) :
    Continuous (fun z : OnePoint ℕ => Option.elim' l f z) := by
  rw [OnePoint.continuous_iff_from_nat]
  exact hf

private lemma tendsto_p_pow_zero (p : ℕ) [Fact p.Prime] :
    Tendsto (fun n : ℕ => (p : ℚ_[p]) ^ n) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hp : (1 : ℝ) < (p : ℝ) := by
    exact_mod_cast (Fact.out : p.Prime).one_lt
  have hinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp
  have hinv_nonneg : (0 : ℝ) ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (by linarith)
  have hnorm : (fun n : ℕ => ‖(p : ℚ_[p]) ^ n‖) = fun n : ℕ => ((p : ℝ)⁻¹) ^ n := by
    funext n
    rw [norm_pow, Padic.norm_p]
  rw [hnorm]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one hinv_nonneg hinv_lt

private lemma tendsto_p_two_pow_zero (p : ℕ) [Fact p.Prime] :
    Tendsto (fun n : ℕ => (p : ℚ_[p]) ^ (2 * n)) atTop (𝓝 0) :=
  (tendsto_p_pow_zero p).comp (tendsto_atTop_atTop.mpr fun b => ⟨b, fun _ hn => by omega⟩)

theorem proof : type_of% @OMA.S_mo_287850.main := by
  intro p hp
  constructor
  · -- Part 1: C(OnePoint ℕ, ℚ_[p])
    let a : C(OnePoint ℕ, ℚ_[p]) :=
      ⟨fun z => Option.elim' 0 (fun n => (p : ℚ_[p]) ^ (2 * n)) z,
        continuous_onePoint_of_tendsto _ 0 (tendsto_p_two_pow_zero p)⟩
    refine ⟨a, ?_, ?_⟩
    · -- Injective
      intro x y hxy
      funext n
      by_cases hn : n = 0
      · subst hn
        have h0 := congrFun hxy 0
        rw [defect_apply_zero, defect_apply_zero] at h0
        ext z
        cases z with
        | infty =>
          have hfx : Tendsto (fun k : ℕ => x 0 (some k)) atTop (𝓝 (x 0 none)) :=
            (OnePoint.continuous_iff_from_nat _).mp (x 0).continuous
          have hfy : Tendsto (fun k : ℕ => y 0 (some k)) atTop (𝓝 (y 0 none)) :=
            (OnePoint.continuous_iff_from_nat _).mp (y 0).continuous
          have heq : (fun k : ℕ => x 0 (some k)) = fun k : ℕ => y 0 (some k) := by
            funext k
            have hk := congrArg (fun g : C(OnePoint ℕ, ℚ_[p]) => g (some k)) h0
            change (p : ℚ_[p]) ^ (2 * k) * x 0 (some k) = (p : ℚ_[p]) ^ (2 * k) * y 0 (some k) at hk
            have hp0 : (p : ℚ_[p]) ^ (2 * k) ≠ 0 := by
              apply pow_ne_zero
              exact_mod_cast (Fact.out : p.Prime).ne_zero
            exact mul_left_cancel₀ hp0 hk
          rw [heq] at hfx
          exact tendsto_nhds_unique hfx hfy
        | coe k =>
          have hk := congrArg (fun g : C(OnePoint ℕ, ℚ_[p]) => g (some k)) h0
          change (p : ℚ_[p]) ^ (2 * k) * x 0 (some k) = (p : ℚ_[p]) ^ (2 * k) * y 0 (some k) at hk
          have hp0 : (p : ℚ_[p]) ^ (2 * k) ≠ 0 := by
            apply pow_ne_zero
            exact_mod_cast (Fact.out : p.Prime).ne_zero
          exact mul_left_cancel₀ hp0 hk
      · have h1 := congrFun hxy n
        rw [defect_apply_ne_zero a x hn, defect_apply_ne_zero a y hn] at h1
        exact h1
    · -- ¬ IsClosed (Set.range (defect a))
      intro hclosed
      let b : C(OnePoint ℕ, ℚ_[p]) :=
        ⟨fun z => Option.elim' 0 (fun n => (p : ℚ_[p]) ^ n) z,
          continuous_onePoint_of_tendsto _ 0 (tendsto_p_pow_zero p)⟩
      let target : ℕ → C(OnePoint ℕ, ℚ_[p]) := Pi.single 0 b
      -- Show target ∈ closure (Set.range (defect a))
      have hmem_clos : target ∈ closure (Set.range (defect a)) := by
        -- Define approximating sequence x_N
        let xSeq : ℕ → C(OnePoint ℕ, ℚ_[p]) := fun N =>
          ⟨fun z => Option.elim' 0 (fun n => if n < N then ((p : ℚ_[p]) ^ n)⁻¹ else 0) z,
            continuous_onePoint_of_tendsto _ 0 (by
              apply tendsto_atTop_of_eventually_const (i₀ := N)
              intro n hn
              simp [Nat.not_lt.mpr hn])⟩
        have hconv_coord : Tendsto (fun N => a * xSeq N) atTop (𝓝 b) := by
          rw [tendsto_iff_norm_sub_tendsto_zero]
          have hbound : ∀ N, ‖a * xSeq N - b‖ ≤ ((p : ℝ)⁻¹) ^ N := by
            intro N
            rw [ContinuousMap.norm_le _ (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg p)) N)]
            intro z
            cases z with
            | infty =>
              change ‖(0 : ℚ_[p]) * 0 - 0‖ ≤ _
              simp only [mul_zero, sub_self, norm_zero]
              positivity
            | coe n =>
              change ‖(p : ℚ_[p]) ^ (2 * n) * (if n < N then ((p : ℚ_[p]) ^ n)⁻¹ else 0) - (p : ℚ_[p]) ^ n‖ ≤ _
              by_cases hn : n < N
              · rw [if_pos hn]
                have hmul : (p : ℚ_[p]) ^ (2 * n) * ((p : ℚ_[p]) ^ n)⁻¹ = (p : ℚ_[p]) ^ n := by
                  have h2 : (p : ℚ_[p]) ^ (2 * n) = (p : ℚ_[p]) ^ n * (p : ℚ_[p]) ^ n := by
                    rw [two_mul, pow_add]
                  have hp0 : (p : ℚ_[p]) ^ n ≠ 0 := by
                    apply pow_ne_zero
                    exact_mod_cast (Fact.out : p.Prime).ne_zero
                  rw [h2, mul_inv_cancel_right₀ hp0]
                rw [hmul, sub_self, norm_zero]
                exact pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg p)) N
              · rw [if_neg hn, mul_zero, zero_sub, norm_neg, norm_pow, Padic.norm_p]
                have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
                have hinv_le : (p : ℝ)⁻¹ ≤ 1 := le_of_lt (inv_lt_one_of_one_lt₀ hp1)
                have hinv_nn : (0 : ℝ) ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (by linarith)
                exact pow_le_pow_of_le_one hinv_nn hinv_le (Nat.le_of_not_lt hn)
          have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
          exact squeeze_zero (fun N => norm_nonneg _) hbound
            (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (by linarith)) (inv_lt_one_of_one_lt₀ hp1))
        have hconv : Tendsto (fun N => defect a (Pi.single 0 (xSeq N))) atTop (𝓝 target) := by
          rw [tendsto_pi_nhds]
          intro n
          by_cases hn : n = 0
          · subst hn
            have heq : (fun N => defect a (Pi.single 0 (xSeq N)) 0) = fun N => a * xSeq N := by
              funext N
              rw [defect_apply_zero, Pi.single_eq_same]
            rw [heq]
            simpa [target] using hconv_coord
          · have heq : (fun N => defect a (Pi.single 0 (xSeq N)) n) = fun _ => 0 := by
              funext N
              rw [defect_apply_ne_zero a _ hn, Pi.single_eq_of_ne hn]
            rw [heq]
            simp [target, Pi.single_eq_of_ne hn]
        exact mem_closure_of_tendsto hconv (Eventually.of_forall fun N => ⟨Pi.single 0 (xSeq N), rfl⟩)
      -- Since range is closed, target ∈ Set.range (defect a)
      rw [hclosed.closure_eq] at hmem_clos
      rcases hmem_clos with ⟨x, hx⟩
      have h0 := congrFun hx 0
      rw [defect_apply_zero] at h0
      simp only [target, Pi.single_eq_same] at h0
      -- Evaluate at some k: x 0 (some k) = ((p : ℚ_[p]) ^ k)⁻¹
      have hx_val : ∀ k : ℕ, ‖x 0 (some k)‖ = (p : ℝ) ^ k := by
        intro k
        have hk := congrArg (fun g : C(OnePoint ℕ, ℚ_[p]) => g (some k)) h0
        change (p : ℚ_[p]) ^ (2 * k) * x 0 (some k) = (p : ℚ_[p]) ^ k at hk
        have hnorm := congrArg norm hk
        rw [norm_mul, norm_pow, norm_pow, Padic.norm_p] at hnorm
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
        have h1 : ((p : ℝ)⁻¹) ^ (2 * k) = ((p : ℝ)⁻¹) ^ k * ((p : ℝ)⁻¹) ^ k := by
          rw [two_mul, pow_add]
        rw [h1, mul_assoc] at hnorm
        have hne : ((p : ℝ)⁻¹) ^ k ≠ 0 := pow_ne_zero k (inv_ne_zero (ne_of_gt hp_pos))
        have h2 : ((p : ℝ)⁻¹) ^ k * ‖x 0 (some k)‖ = 1 :=
          mul_left_cancel₀ hne (hnorm.trans (mul_one _).symm)
        rw [inv_pow] at h2
        have hpk_ne : (p : ℝ) ^ k ≠ 0 := pow_ne_zero k (ne_of_gt hp_pos)
        calc ‖x 0 (some k)‖ = (p : ℝ) ^ k * (((p : ℝ) ^ k)⁻¹ * ‖x 0 (some k)‖) := by
              rw [mul_inv_cancel_left₀ hpk_ne]
          _ = (p : ℝ) ^ k := by rw [h2, mul_one]
      -- Contradiction: ‖x 0 (some k)‖ → ‖x 0 none‖, but (p : ℝ) ^ k → ∞
      have htend : Tendsto (fun k : ℕ => ‖x 0 (some k)‖) atTop (𝓝 ‖x 0 none‖) :=
        ((OnePoint.continuous_iff_from_nat _).mp (x 0).continuous).norm
      simp_rw [hx_val] at htend
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
      have hgrow : Tendsto (fun k : ℕ => (p : ℝ) ^ k) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt hp1
      exact not_tendsto_nhds_of_tendsto_atTop hgrow _ htend
  · -- Part 2: ℤ_[p]
    refine ⟨(p : ℤ_[p]), ?_, ?_⟩
    · intro x y hxy
      funext n
      by_cases hn : n = 0
      · subst hn
        have h0 := congrFun hxy 0
        rw [defect_apply_zero, defect_apply_zero] at h0
        have hp0 : (p : ℤ_[p]) ≠ 0 := by
          exact_mod_cast (Fact.out : p.Prime).ne_zero
        exact mul_left_cancel₀ hp0 h0
      · have h1 := congrFun hxy n
        rw [defect_apply_ne_zero _ x hn, defect_apply_ne_zero _ y hn] at h1
        exact h1
    · intro hsurj
      rcases hsurj (Pi.single 0 1) with ⟨x, hx⟩
      have h0 := congrFun hx 0
      rw [defect_apply_zero, Pi.single_eq_same] at h0
      have hnorm := congrArg norm h0
      rw [norm_mul, norm_one, PadicInt.norm_p] at hnorm
      have hx_le : ‖x 0‖ ≤ 1 := PadicInt.norm_le_one (x 0)
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
      have hinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
      have hprod_le : (p : ℝ)⁻¹ * ‖x 0‖ ≤ (p : ℝ)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left hx_le (inv_nonneg.mpr (by linarith))
      linarith

end OMA.P_mo_287850

theorem OMA.solution : type_of% @OMA.S_mo_287850.main :=
  OMA.P_mo_287850.proof
