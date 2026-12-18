import OMAStatements.S_mo_307722

open OMA.S_mo_307722

private abbrev H := lp (fun _ : ℕ => ℝ) 2

private noncomputable def lam (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (n ^ 2)

private lemma lam_pos (n : ℕ) : 0 < lam n := by
  unfold lam
  positivity

private lemma lam_le_one (n : ℕ) : lam n ≤ 1 := by
  unfold lam
  exact pow_le_one₀ (by norm_num) (by norm_num)

private lemma lam_antitone : Antitone lam := by
  intro m n hmn
  unfold lam
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.pow_le_pow_left hmn 2)

private lemma H_summable_sq (x : H) : Summable (fun n => ‖x n‖ ^ (2 : ℝ)) := by
  simpa using (lp.memℓp x).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)

private noncomputable def diagOp (w : ℕ → ℝ) (C : ℝ) (hC0 : 0 ≤ C) (hCw : ∀ n, |w n| ≤ C) :
    H →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := fun x =>
        ⟨fun n => w n * x n, by
          change Memℓp (fun n => w n * x n) 2
          rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
          refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
            ((H_summable_sq x).mul_left (C ^ 2))
          simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, abs_mul, mul_pow]
          have h1 : |w n| ^ 2 ≤ C ^ 2 := by nlinarith [abs_nonneg (w n), hCw n]
          nlinarith [sq_nonneg |x n|]⟩
      map_add' := fun x y => by ext n; exact mul_add (w n) (x n) (y n)
      map_smul' := fun c x => by ext n; exact mul_left_comm (w n) c (x n) }
    C fun x => by
      rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ENNReal).toReal),
          lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ENNReal).toReal)]
      simp only [ENNReal.toReal_ofNat]
      have hsum_x : Summable (fun n => ‖x n‖ ^ (2 : ℝ)) := H_summable_sq x
      have hsum_wx : Summable (fun n => ‖w n * x n‖ ^ (2 : ℝ)) := by
        refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
          (hsum_x.mul_left (C ^ 2))
        simp only [Real.norm_eq_abs, abs_mul, Real.rpow_two, mul_pow]
        have h1 : |w n| ^ 2 ≤ C ^ 2 := by nlinarith [abs_nonneg (w n), hCw n]
        nlinarith [sq_nonneg |x n|]
      have htsum : ∑' n, ‖w n * x n‖ ^ (2 : ℝ) ≤ C ^ 2 * ∑' n, ‖x n‖ ^ (2 : ℝ) := by
        rw [← tsum_mul_left]
        refine hsum_wx.tsum_le_tsum (fun n => ?_) (hsum_x.mul_left (C ^ 2))
        simp only [Real.norm_eq_abs, abs_mul, Real.rpow_two, mul_pow]
        have h1 : |w n| ^ 2 ≤ C ^ 2 := by nlinarith [abs_nonneg (w n), hCw n]
        nlinarith [sq_nonneg |x n|]
      have hnonneg : 0 ≤ ∑' n, ‖x n‖ ^ (2 : ℝ) := tsum_nonneg fun n => by positivity
      calc (∑' n, ‖w n * x n‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
          ≤ (C ^ 2 * ∑' n, ‖x n‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (tsum_nonneg fun n => by positivity) htsum (by norm_num)
        _ = (C ^ 2) ^ (1 / 2 : ℝ) * (∑' n, ‖x n‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
            Real.mul_rpow (sq_nonneg C) hnonneg
        _ = C * (∑' n, ‖x n‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
            rw [show (C ^ 2) ^ (1 / 2 : ℝ) = C by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hC0]; norm_num]

private lemma diagOp_apply (w : ℕ → ℝ) (C : ℝ) (hC0 : 0 ≤ C) (hCw : ∀ n, |w n| ≤ C)
    (x : H) (n : ℕ) : (diagOp w C hC0 hCw x) n = w n * x n := rfl

private noncomputable def jOp : H →L[ℝ] H :=
  diagOp lam 1 (by norm_num) fun n => by rw [abs_of_pos (lam_pos n)]; exact lam_le_one n

private lemma jOp_apply (x : H) (n : ℕ) : (jOp x) n = lam n * x n := rfl

private lemma jOp_injective : Function.Injective jOp := by
  intro x y hxy
  ext n
  have h := congrFun (congrArg Subtype.val hxy) n
  change lam n * x n = lam n * y n at h
  exact mul_left_cancel₀ (ne_of_gt (lam_pos n)) h

private lemma jOp_denseRange : DenseRange jOp := by
  rw [Metric.denseRange_iff]
  intro x ε hε
  have hsum : Summable (fun n => ‖x n‖ ^ (2 : ℝ)) := H_summable_sq x
  have htend : Filter.Tendsto (fun N => ∑ n ∈ Finset.range N, ‖x n‖ ^ (2 : ℝ))
      Filter.atTop (nhds (∑' n, ‖x n‖ ^ (2 : ℝ))) := hsum.hasSum.tendsto_sum_nat
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (ε ^ 2) (sq_pos_of_pos hε)
  have hN' : ∑' n, ‖x n‖ ^ (2 : ℝ) - ∑ n ∈ Finset.range N, ‖x n‖ ^ (2 : ℝ) < ε ^ 2 := by
    have h1 := hN N le_rfl
    rw [Real.dist_eq, abs_lt] at h1
    linarith
  let y : H := ∑ n ∈ Finset.range N, (x n / lam n) • lp.single 2 n (1 : ℝ)
  refine ⟨y, ?_⟩
  rw [dist_eq_norm, lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ENNReal).toReal)]
  simp only [ENNReal.toReal_ofNat]
  have hy_apply : ∀ k : ℕ, (x - jOp y) k = if k < N then 0 else x k := by
    intro k
    have hjy : (jOp y) k = if k < N then x k else 0 := by
      simp only [y, map_sum, map_smul, lp.coeFn_sum, lp.coeFn_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, jOp_apply, lp.single_apply]
      by_cases hk : k < N
      · rw [if_pos hk, Finset.sum_eq_single k]
        · simp [div_mul_cancel₀ _ (ne_of_gt (lam_pos k))]
        · intro b _ hbk; simp [hbk]
        · intro h; exact absurd (Finset.mem_range.mpr hk) h
      · rw [if_neg hk]
        refine Finset.sum_eq_zero fun b hb => ?_
        have hbk : k ≠ b := fun h => hk (h ▸ Finset.mem_range.mp hb)
        simp [hbk]
    simp only [lp.coeFn_sub, Pi.sub_apply, hjy]
    split_ifs <;> simp
  have htsum_eq : ∑' k, ‖(x - jOp y) k‖ ^ (2 : ℝ) =
      ∑' k, ‖x k‖ ^ (2 : ℝ) - ∑ k ∈ Finset.range N, ‖x k‖ ^ (2 : ℝ) := by
    have h1 : ∀ k, ‖(x - jOp y) k‖ ^ (2 : ℝ) +
        (if k < N then ‖x k‖ ^ (2 : ℝ) else 0) = ‖x k‖ ^ (2 : ℝ) := by
      intro k
      rw [hy_apply k]
      split_ifs <;> simp
    have hsum1 : Summable (fun k => ‖(x - jOp y) k‖ ^ (2 : ℝ)) := H_summable_sq (x - jOp y)
    have hsum2 : Summable (fun k => if k < N then ‖x k‖ ^ (2 : ℝ) else 0) :=
      summable_of_ne_finset_zero (s := Finset.range N) fun k hk => by
        simp [Finset.mem_range.not.mp hk]
    have hadd := hsum1.tsum_add hsum2
    simp_rw [h1] at hadd
    have hfin : ∑' k, (if k < N then ‖x k‖ ^ (2 : ℝ) else 0) =
        ∑ k ∈ Finset.range N, ‖x k‖ ^ (2 : ℝ) := by
      rw [tsum_eq_sum (s := Finset.range N)]
      · refine Finset.sum_congr rfl fun k hk => by simp [Finset.mem_range.mp hk]
      · intro k hk; simp [Finset.mem_range.not.mp hk]
    linarith
  rw [htsum_eq]
  have hnonneg : 0 ≤ ∑' k, ‖x k‖ ^ (2 : ℝ) - ∑ k ∈ Finset.range N, ‖x k‖ ^ (2 : ℝ) := by
    rw [← htsum_eq]
    exact tsum_nonneg fun k => by positivity
  calc (∑' k, ‖x k‖ ^ (2 : ℝ) - ∑ k ∈ Finset.range N, ‖x k‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
      < (ε ^ 2) ^ (1 / 2 : ℝ) := Real.rpow_lt_rpow hnonneg hN' (by norm_num)
    _ = ε := by rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hε)]; norm_num

private lemma jOp_isCompact : IsCompactOperator jOp := by
  let jN : ℕ → (H →L[ℝ] H) := fun N =>
    diagOp (fun n => if n < N then lam n else 0) 1 (by norm_num) fun n => by
      split_ifs
      · rw [abs_of_pos (lam_pos n)]; exact lam_le_one n
      · norm_num
  have hcomp : ∀ N, IsCompactOperator (jN N) := by
    intro N
    refine (isCompactOperator_iff_isCompact_closure_image_closedBall (jN N).toLinearMap zero_lt_one).mpr ?_
    let S : Submodule ℝ H :=
      Submodule.span ℝ ((fun k : Fin N => lp.single 2 k.1 (1 : ℝ)) '' Set.univ)
    have : FiniteDimensional ℝ S :=
      Module.Finite.span_of_finite ℝ (Set.finite_univ.image _)
    have hsub : (jN N) '' Metric.closedBall (0 : H) 1 ⊆
        ((↑) : S → H) '' Metric.closedBall (0 : S) ‖jN N‖ := by
      rintro _ ⟨x, hx, rfl⟩
      have hxS : jN N x ∈ S := by
        have heq : jN N x = ∑ k : Fin N, (lam k.1 * x k.1) • lp.single 2 k.1 (1 : ℝ) := by
          ext n
          simp only [jN, diagOp_apply, lp.coeFn_sum, lp.coeFn_smul, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul, lp.single_apply]
          by_cases hn : n < N
          · rw [if_pos hn, Finset.sum_eq_single ⟨n, hn⟩]
            · simp
            · intro b _ hb; simp [show n ≠ b.1 from fun h => hb (Fin.ext h.symm)]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [if_neg hn, zero_mul]
            refine (Finset.sum_eq_zero fun b _ => ?_).symm
            simp [show n ≠ b.1 from fun h => hn (h ▸ b.2)]
        rw [heq]
        exact Submodule.sum_mem S fun k _ =>
          Submodule.smul_mem S _ (Submodule.subset_span ⟨k, trivial, rfl⟩)
      refine ⟨⟨jN N x, hxS⟩, ?_, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
      change ‖jN N x‖ ≤ ‖jN N‖
      calc ‖jN N x‖ ≤ ‖jN N‖ * ‖x‖ := (jN N).le_opNorm x
        _ ≤ ‖jN N‖ * 1 := mul_le_mul_of_nonneg_left hx (norm_nonneg _)
        _ = ‖jN N‖ := mul_one _
    have hKc : IsCompact (((↑) : S → H) '' Metric.closedBall (0 : S) ‖jN N‖) :=
      (isCompact_closedBall (0 : S) ‖jN N‖).image continuous_subtype_val
    exact hKc.of_isClosed_subset isClosed_closure (hKc.isClosed.closure_subset_iff.mpr hsub)
  have htend : Filter.Tendsto jN Filter.atTop (nhds jOp) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hlam : Filter.Tendsto lam Filter.atTop (nhds 0) := by
      have hpow : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      exact hpow.comp (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by nlinarith⟩)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlam) ε hε
    refine ⟨N, fun M hM => ?_⟩
    rw [dist_eq_norm]
    have hnorm : ‖jN M - jOp‖ ≤ lam M := by
      refine ContinuousLinearMap.opNorm_le_bound _ (le_of_lt (lam_pos M)) fun x => ?_
      have hdiff : (jN M - jOp) x =
          diagOp (fun n => if n < M then 0 else -lam n) (lam M) (le_of_lt (lam_pos M))
            (fun n => by
              split_ifs with h
              · simp [le_of_lt (lam_pos M)]
              · rw [abs_neg, abs_of_pos (lam_pos n)]
                exact lam_antitone (Nat.le_of_not_lt h)) x := by
        ext n
        simp only [FunLike.coe_sub, Pi.sub_apply, lp.coeFn_sub,
          jN, jOp_apply, diagOp_apply]
        split_ifs <;> ring
      rw [hdiff]
      exact (diagOp (fun n => if n < M then 0 else -lam n) (lam M) (le_of_lt (lam_pos M)) _).le_opNorm x
        |>.trans (mul_le_mul_of_nonneg_right
          (LinearMap.mkContinuous_norm_le _ (le_of_lt (lam_pos M)) _) (norm_nonneg x))
    have hM' := hN M hM
    rw [Real.dist_eq, sub_zero, abs_of_pos (lam_pos M)] at hM'
    exact lt_of_le_of_lt hnorm hM'
  exact isCompactOperator_of_tendsto htend (Filter.Eventually.of_forall hcomp)

private noncomputable def reflOp : H →L[ℝ] H :=
  diagOp (fun n => if n = 0 then -1 else 1) 1 (by norm_num) fun n => by split_ifs <;> norm_num

private lemma reflOp_apply (x : H) (n : ℕ) :
    (reflOp x) n = (if n = 0 then -1 else 1) * x n := rfl

private lemma reflOp_sq (x : H) : reflOp (reflOp x) = x := by
  ext n
  simp only [reflOp_apply]
  split_ifs <;> ring

private lemma reflOp_isometry : Isometry reflOp := by
  rw [AddMonoidHomClass.isometry_iff_norm]
  intro x
  rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ENNReal).toReal),
      lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ENNReal).toReal)]
  congr 1
  refine tsum_congr fun n => ?_
  simp only [reflOp_apply, Real.norm_eq_abs, abs_mul]
  split_ifs <;> simp

private lemma H_infinite : ¬ FiniteDimensional ℝ H := by
  intro hfin
  let d := Module.finrank ℝ H
  have hli : LinearIndependent ℝ (fun i : Fin (d + 1) => (lp.single 2 i.1 (1 : ℝ) : H)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h := congrFun (congrArg Subtype.val hg) i.1
    change (∑ b : Fin (d + 1), g b • (lp.single 2 b.1 (1 : ℝ) : H)) i.1 = 0 at h
    simp only [lp.coeFn_sum, lp.coeFn_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      lp.single_apply] at h
    rw [Finset.sum_eq_single i] at h
    · simpa using h
    · intro b _ hbi; simp [show i.1 ≠ b.1 from fun he => hbi (Fin.ext he.symm)]
    · intro h'; exact absurd (Finset.mem_univ i) h'
  have hle := hli.fintype_card_le_finrank
  simp only [Fintype.card_fin] at hle
  change d + 1 ≤ d at hle
  omega

private lemma H_separable : TopologicalSpace.SeparableSpace H := by
  refine ⟨⟨Set.range (fun f : ℕ →₀ ℚ => ∑ n ∈ f.support, (f n : ℝ) • lp.single 2 n (1 : ℝ)),
    Set.countable_range _, ?_⟩⟩
  rw [Metric.dense_iff]
  intro x ε hε
  have hsum : Summable (fun n => ‖x n‖ ^ (2 : ℝ)) := H_summable_sq x
  have htend : Filter.Tendsto (fun N => ∑ n ∈ Finset.range N, ‖x n‖ ^ (2 : ℝ))
      Filter.atTop (nhds (∑' n, ‖x n‖ ^ (2 : ℝ))) := hsum.hasSum.tendsto_sum_nat
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend ((ε / 2) ^ 2) (by positivity)
  have hN' : ∑' n, ‖x n‖ ^ (2 : ℝ) - ∑ n ∈ Finset.range N, ‖x n‖ ^ (2 : ℝ) < (ε / 2) ^ 2 := by
    have h1 := hN N le_rfl
    rw [Real.dist_eq, abs_lt] at h1
    linarith
  have hrat : ∀ n : ℕ, ∃ q : ℚ, |x n - (q : ℝ)| < ε / (2 * ((N : ℝ) + 1)) := fun n => by
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x n - ε / (2 * ((N : ℝ) + 1)) < x n + ε / (2 * ((N : ℝ) + 1)) by
      have : 0 < ε / (2 * ((N : ℝ) + 1)) := by positivity
      linarith)
    exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose q hq using hrat
  let f : ℕ →₀ ℚ := Finsupp.onFinset (Finset.range N) (fun n => if n < N then q n else 0)
    (fun n hn => by by_contra h; exact hn (by simp [Finset.mem_range.not.mp h]))
  let z : H := ∑ n ∈ f.support, (f n : ℝ) • lp.single 2 n (1 : ℝ)
  refine ⟨z, ?_, ⟨f, rfl⟩⟩
  rw [Metric.mem_ball, dist_eq_norm]
  let y : H := ∑ n ∈ Finset.range N, (x n) • lp.single 2 n (1 : ℝ)
  have hxy : ‖x - y‖ < ε / 2 := by
    rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ENNReal).toReal)]
    simp only [ENNReal.toReal_ofNat]
    have hy_app : ∀ k, (x - y) k = if k < N then 0 else x k := by
      intro k
      have hyk : y k = if k < N then x k else 0 := by
        simp only [y, lp.coeFn_sum, lp.coeFn_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, lp.single_apply]
        by_cases hk : k < N
        · rw [if_pos hk, Finset.sum_eq_single k]
          · simp
          · intro b _ hbk; simp [hbk]
          · intro h; exact absurd (Finset.mem_range.mpr hk) h
        · rw [if_neg hk]
          refine Finset.sum_eq_zero fun b hb => ?_
          simp [show k ≠ b from fun h => hk (h ▸ Finset.mem_range.mp hb)]
      simp only [lp.coeFn_sub, Pi.sub_apply, hyk]
      split_ifs <;> simp
    have htsum_eq : ∑' k, ‖(x - y) k‖ ^ (2 : ℝ) =
        ∑' k, ‖x k‖ ^ (2 : ℝ) - ∑ k ∈ Finset.range N, ‖x k‖ ^ (2 : ℝ) := by
      have h1 : ∀ k, ‖(x - y) k‖ ^ (2 : ℝ) +
          (if k < N then ‖x k‖ ^ (2 : ℝ) else 0) = ‖x k‖ ^ (2 : ℝ) := by
        intro k; rw [hy_app k]; split_ifs <;> simp
      have hsum1 : Summable (fun k => ‖(x - y) k‖ ^ (2 : ℝ)) := H_summable_sq (x - y)
      have hsum2 : Summable (fun k => if k < N then ‖x k‖ ^ (2 : ℝ) else 0) :=
        summable_of_ne_finset_zero (s := Finset.range N) fun k hk => by
          simp [Finset.mem_range.not.mp hk]
      have hadd := hsum1.tsum_add hsum2
      simp_rw [h1] at hadd
      have hfin : ∑' k, (if k < N then ‖x k‖ ^ (2 : ℝ) else 0) =
          ∑ k ∈ Finset.range N, ‖x k‖ ^ (2 : ℝ) := by
        rw [tsum_eq_sum (s := Finset.range N)]
        · refine Finset.sum_congr rfl fun k hk => by simp [Finset.mem_range.mp hk]
        · intro k hk; simp [Finset.mem_range.not.mp hk]
      linarith
    rw [htsum_eq]
    have hnonneg : 0 ≤ ∑' k, ‖x k‖ ^ (2 : ℝ) - ∑ k ∈ Finset.range N, ‖x k‖ ^ (2 : ℝ) := by
      rw [← htsum_eq]; exact tsum_nonneg fun k => by positivity
    calc (∑' k, ‖x k‖ ^ (2 : ℝ) - ∑ k ∈ Finset.range N, ‖x k‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
        < ((ε / 2) ^ 2) ^ (1 / 2 : ℝ) := Real.rpow_lt_rpow hnonneg hN' (by norm_num)
      _ = ε / 2 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hyz : ‖y - z‖ < ε / 2 := by
    have hz_eq : z = ∑ n ∈ Finset.range N, ((q n : ℝ)) • lp.single 2 n (1 : ℝ) := by
      dsimp only [z]
      rw [Finset.sum_subset (Finsupp.support_onFinset_subset)]
      · refine Finset.sum_congr rfl fun n hn => by
          simp [f, Finset.mem_range.mp hn]
      · intro n _ hn
        have hf0 : f n = 0 := Finsupp.notMem_support_iff.mp hn
        simp [hf0]
    rw [hz_eq]
    have hdiff : y - ∑ n ∈ Finset.range N, ((q n : ℝ)) • lp.single 2 n (1 : ℝ) =
        ∑ n ∈ Finset.range N, (x n - (q n : ℝ)) • lp.single 2 n (1 : ℝ) := by
      simp only [y, ← Finset.sum_sub_distrib, ← sub_smul]
    rw [hdiff]
    have hns : ∀ n : ℕ, ‖(lp.single 2 n (1 : ℝ) : H)‖ = 1 := fun n => by
      rw [lp.norm_single (by norm_num), norm_one]
    calc ‖∑ n ∈ Finset.range N, (x n - (q n : ℝ)) • (lp.single 2 n (1 : ℝ) : H)‖
        ≤ ∑ n ∈ Finset.range N, ‖(x n - (q n : ℝ)) • (lp.single 2 n (1 : ℝ) : H)‖ := norm_sum_le _ _
      _ = ∑ n ∈ Finset.range N, |x n - (q n : ℝ)| := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [norm_smul, hns n, Real.norm_eq_abs, mul_one]
      _ ≤ ∑ _n ∈ Finset.range N, (ε / (2 * ((N : ℝ) + 1))) :=
          Finset.sum_le_sum fun n _ => le_of_lt (hq n)
      _ = (N : ℝ) * (ε / (2 * ((N : ℝ) + 1))) := by simp
      _ < ε / 2 := by
          have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
          rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
  calc ‖z - x‖ = ‖-(x - z)‖ := by rw [neg_sub]
    _ = ‖(x - y) + (y - z)‖ := by rw [norm_neg, sub_add_sub_cancel]
    _ ≤ ‖x - y‖ + ‖y - z‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hxy hyz
    _ = ε := add_halves ε

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_307722.main) := by
  intro hmain
  have : TopologicalSpace.SeparableSpace H := H_separable
  have hpc : PathConnectedSpace (RelativeGroup jOp) :=
    hmain H H H_infinite jOp jOp_injective jOp_denseRange jOp_isCompact
  let g0 : RelativeGroup jOp :=
    ⟨(ContinuousLinearMap.id ℝ H, ContinuousLinearMap.id ℝ H),
      isometry_id, Function.surjective_id, Function.bijective_id, rfl⟩
  let g1 : RelativeGroup jOp :=
    ⟨(reflOp, reflOp),
      reflOp_isometry,
      fun y => ⟨reflOp y, reflOp_sq y⟩,
      ⟨fun x y h => by simpa [reflOp_sq] using congrArg reflOp h,
       fun y => ⟨reflOp y, reflOp_sq y⟩⟩,
      by ext x n; simp only [ContinuousLinearMap.comp_apply, reflOp_apply, jOp_apply]; ring⟩
  have hjoined : Joined g0 g1 := hpc.joined g0 g1
  obtain ⟨γ⟩ := hjoined
  have hB_cont : Continuous (fun t : unitInterval => ‖(γ t).1.2‖) :=
    continuous_norm.comp (continuous_snd.comp (continuous_subtype_val.comp γ.continuous))
  obtain ⟨tMax, _, htMax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hB_cont.continuousOn
  let M : ℝ := max 1 ‖(γ tMax).1.2‖
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hB_le : ∀ t : unitInterval, ‖(γ t).1.2‖ ≤ M := fun t =>
    (htMax (Set.mem_univ t)).trans (le_max_right _ _)
  have htend_ratio : Filter.Tendsto (fun N : ℕ => ((1 / 2 : ℝ) ^ (2 * N - 1)) * M)
      Filter.atTop (nhds 0) := by
    have hpow : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h1 : Filter.Tendsto (fun N : ℕ => (1 / 2 : ℝ) ^ (2 * N - 1)) Filter.atTop (nhds 0) :=
      hpow.comp (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b + 1, fun n hn => by omega⟩)
    simpa using h1.mul_const M
  obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp htend_ratio 1 zero_lt_one
  let N : ℕ := max 1 N0
  have hN_ge : 1 ≤ N := le_max_left _ _
  have hN_lt : ((1 / 2 : ℝ) ^ (2 * N - 1)) * M < 1 := by
    have h1 := hN0 N (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h1
    exact h1
  let mat : unitInterval → Matrix (Fin N) (Fin N) ℝ :=
    fun t k l => ((γ t).1.1 (lp.single 2 l.1 (1 : ℝ))) k.1
  have hdet_ne : ∀ t : unitInterval, (mat t).det ≠ 0 := by
    intro t hdet0
    obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    let x : H := ∑ l : Fin N, v l • lp.single 2 l.1 (1 : ℝ)
    let y : H := ∑ l : Fin N, (v l / lam l.1) • lp.single 2 l.1 (1 : ℝ)
    have hjy : jOp y = x := by
      ext n
      simp only [x, y, map_sum, map_smul, lp.coeFn_sum, lp.coeFn_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, jOp_apply, lp.single_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hnl : n = l.1
      · subst hnl; simp [Pi.single_eq_same, div_mul_cancel₀ _ (ne_of_gt (lam_pos l.1))]
      · simp [Pi.single_eq_of_ne hnl]
    have hAx_zero : ∀ k : Fin N, ((γ t).1.1 x) k.1 = 0 := by
      intro k
      have hk := congrFun hv_mul k
      simp only [Matrix.mulVec, dotProduct, mat, Pi.zero_apply] at hk
      simp only [x, map_sum, map_smul, lp.coeFn_sum, lp.coeFn_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      simpa [mul_comm] using hk
    have hnorm_sq_eq : ∀ z : H, ‖z‖ ^ 2 = ∑' n, (z n) ^ 2 := by
      intro z
      rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ENNReal).toReal)]
      simp only [ENNReal.toReal_ofNat]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (tsum_nonneg fun n => by positivity)]
      norm_num
    have hnorm_x_sq : ‖x‖ ^ 2 = ∑ l : Fin N, (v l) ^ 2 := by
      rw [hnorm_sq_eq x, tsum_eq_sum (s := Finset.range N)]
      · rw [← Fin.sum_univ_eq_sum_range (fun k => (x k) ^ 2) N]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hxk : x k.1 = v k := by
          simp only [x, lp.coeFn_sum, lp.coeFn_smul, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul, lp.single_apply]
          rw [Finset.sum_eq_single k]
          · simp
          · intro b _ hb; simp [show k.1 ≠ b.1 from fun h => hb (Fin.ext h.symm)]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hxk]
      · intro k hk
        have hkN : ¬ k < N := Finset.mem_range.not.mp hk
        have hxk : x k = 0 := by
          simp only [x, lp.coeFn_sum, lp.coeFn_smul, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul, lp.single_apply]
          refine Finset.sum_eq_zero fun b _ => ?_
          simp [show k ≠ b.1 from fun h => hkN (h ▸ b.2)]
        simp [hxk]
    have hx_pos : 0 < ‖x‖ ^ 2 := by
      rw [hnorm_x_sq]
      have hex : ∃ l : Fin N, v l ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hv_ne (funext hall)
      obtain ⟨l₀, hl₀⟩ := hex
      exact Finset.sum_pos' (fun l _ => sq_nonneg (v l)) ⟨l₀, Finset.mem_univ l₀, sq_pos_of_ne_zero hl₀⟩
    have hnorm_y_sq : ‖y‖ ^ 2 ≤ (lam (N - 1))⁻¹ ^ 2 * ‖x‖ ^ 2 := by
      rw [hnorm_sq_eq y, tsum_eq_sum (s := Finset.range N)]
      · rw [hnorm_x_sq, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun k => (y k) ^ 2) N]
        refine Finset.sum_le_sum fun k _ => ?_
        have hyk : y k.1 = v k / lam k.1 := by
          simp only [y, lp.coeFn_sum, lp.coeFn_smul, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul, lp.single_apply]
          rw [Finset.sum_eq_single k]
          · simp
          · intro b _ hb; simp [show k.1 ≠ b.1 from fun h => hb (Fin.ext h.symm)]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hyk, div_eq_mul_inv, mul_pow, mul_comm]
        have hlam_le : (lam k.1)⁻¹ ≤ (lam (N - 1))⁻¹ :=
          inv_anti₀ (lam_pos (N - 1)) (lam_antitone (by omega))
        have hlam_sq : (lam k.1)⁻¹ ^ 2 ≤ (lam (N - 1))⁻¹ ^ 2 := by
          nlinarith [inv_pos.mpr (lam_pos k.1), inv_pos.mpr (lam_pos (N - 1))]
        nlinarith [sq_nonneg (v k)]
      · intro k hk
        have hkN : ¬ k < N := Finset.mem_range.not.mp hk
        have hyk : y k = 0 := by
          simp only [y, lp.coeFn_sum, lp.coeFn_smul, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul, lp.single_apply]
          refine Finset.sum_eq_zero fun b _ => ?_
          simp [show k ≠ b.1 from fun h => hkN (h ▸ b.2)]
        simp [hyk]
    have hAx_eq : (γ t).1.1 x = jOp ((γ t).1.2 y) := by
      have hcomm := congrFun (congrArg DFunLike.coe (γ t).2.2.2.2) y
      simp only [ContinuousLinearMap.comp_apply] at hcomm
      rw [← hjy, hcomm]
    have hnorm_Ax_sq : ‖(γ t).1.1 x‖ ^ 2 ≤ (lam N) ^ 2 * ‖(γ t).1.2 y‖ ^ 2 := by
      rw [hnorm_sq_eq, hnorm_sq_eq, ← tsum_mul_left]
      have hsum_Ax : Summable (fun n => (((γ t).1.1 x) n) ^ 2) := by
        simpa [Real.norm_eq_abs, sq_abs] using H_summable_sq ((γ t).1.1 x)
      have hsum_By : Summable (fun n => (((γ t).1.2 y) n) ^ 2) := by
        simpa [Real.norm_eq_abs, sq_abs] using H_summable_sq ((γ t).1.2 y)
      refine hsum_Ax.tsum_le_tsum (fun n => ?_) (hsum_By.mul_left _)
      by_cases hn : n < N
      · rw [hAx_zero ⟨n, hn⟩, zero_pow (by norm_num)]
        positivity
      · rw [hAx_eq, jOp_apply, mul_pow]
        have h1 : lam n ^ 2 ≤ lam N ^ 2 := by
          nlinarith [lam_pos n, lam_pos N, lam_antitone (Nat.le_of_not_lt hn)]
        nlinarith [sq_nonneg (((γ t).1.2 y) n)]
    have hiso : ‖(γ t).1.1 x‖ = ‖x‖ := by
      have h1 := (γ t).2.1.dist_eq x 0
      simpa [dist_eq_norm] using h1
    have hBy_le : ‖(γ t).1.2 y‖ ^ 2 ≤ M ^ 2 * ‖y‖ ^ 2 := by
      have h1 : ‖(γ t).1.2 y‖ ≤ M * ‖y‖ :=
        ((γ t).1.2.le_opNorm y).trans (mul_le_mul_of_nonneg_right (hB_le t) (norm_nonneg y))
      nlinarith [norm_nonneg ((γ t).1.2 y), norm_nonneg y]
    have hratio : lam N * (lam (N - 1))⁻¹ = (1 / 2 : ℝ) ^ (2 * N - 1) := by
      unfold lam
      have hsq : N ^ 2 = (N - 1) ^ 2 + (2 * N - 1) := by
        zify [hN_ge, show 1 ≤ 2 * N by omega]
        ring
      rw [hsq, pow_add, mul_comm ((1 / 2 : ℝ) ^ ((N - 1) ^ 2)), mul_assoc,
        mul_inv_cancel₀ (by positivity), mul_one]
    have hbound : ‖x‖ ^ 2 ≤ ((1 / 2 : ℝ) ^ (2 * N - 1) * M) ^ 2 * ‖x‖ ^ 2 := by
      calc ‖x‖ ^ 2 = ‖(γ t).1.1 x‖ ^ 2 := by rw [hiso]
        _ ≤ (lam N) ^ 2 * ‖(γ t).1.2 y‖ ^ 2 := hnorm_Ax_sq
        _ ≤ (lam N) ^ 2 * (M ^ 2 * ‖y‖ ^ 2) := by
            nlinarith [sq_nonneg (lam N)]
        _ ≤ (lam N) ^ 2 * (M ^ 2 * ((lam (N - 1))⁻¹ ^ 2 * ‖x‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm_y_sq (sq_nonneg M))
              (sq_nonneg (lam N))
        _ = (lam N * (lam (N - 1))⁻¹ * M) ^ 2 * ‖x‖ ^ 2 := by ring
        _ = ((1 / 2 : ℝ) ^ (2 * N - 1) * M) ^ 2 * ‖x‖ ^ 2 := by rw [hratio]
    have hsq_lt : ((1 / 2 : ℝ) ^ (2 * N - 1) * M) ^ 2 < 1 := by
      nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (2 * N - 1) * M by positivity]
    nlinarith
  have hdet_cont : Continuous (fun t : unitInterval => (mat t).det) := by
    apply Continuous.matrix_det
    refine continuous_matrix fun k l => ?_
    have h1 : Continuous (fun t : unitInterval => (γ t).1.1) :=
      continuous_fst.comp (continuous_subtype_val.comp γ.continuous)
    have h2 : Continuous (fun t : unitInterval => (γ t).1.1 (lp.single 2 l.1 (1 : ℝ))) :=
      h1.clm_apply continuous_const
    have heval : Continuous (fun z : H => z k.1) := by
      refine LipschitzWith.continuous (K := 1) fun x y => ?_
      rw [ENNReal.coe_one, one_mul, edist_dist, edist_dist]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [dist_eq_norm, dist_eq_norm]
      exact lp.norm_apply_le_norm (by norm_num) (x - y) k.1
    exact heval.comp h2
  have hdet0 : (mat 0).det = 1 := by
    have hmat0 : mat 0 = 1 := by
      ext k l
      simp only [mat, γ.source, g0, ContinuousLinearMap.id_apply, lp.single_apply,
        Matrix.one_apply]
      by_cases hkl : k = l
      · subst hkl; simp
      · simp [hkl, show k.1 ≠ l.1 from fun h => hkl (Fin.ext h)]
    rw [hmat0, Matrix.det_one]
  have hdet1 : (mat 1).det = -1 := by
    have hmat1 : mat 1 = Matrix.diagonal (fun k : Fin N => if k.1 = 0 then (-1 : ℝ) else 1) := by
      ext k l
      simp only [mat, γ.target, g1, reflOp_apply, lp.single_apply, Matrix.diagonal_apply]
      by_cases hkl : k = l
      · subst hkl; simp
      · simp [hkl, show k.1 ≠ l.1 from fun h => hkl (Fin.ext h)]
    rw [hmat1, Matrix.det_diagonal]
    rw [Finset.prod_eq_single ⟨0, hN_ge⟩]
    · simp
    · intro b _ hb
      have hb0 : b.1 ≠ 0 := fun h => hb (Fin.ext h)
      simp [hb0]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h0_mem : (0 : ℝ) ∈ Set.Icc ((mat 1).det) ((mat 0).det) := by
    rw [hdet0, hdet1]; norm_num
  have hconn : IsPreconnected (Set.univ : Set unitInterval) := isPreconnected_univ
  have himg := hconn.intermediate_value (Set.mem_univ (1 : unitInterval))
    (Set.mem_univ (0 : unitInterval)) hdet_cont.continuousOn h0_mem
  obtain ⟨t, _, ht⟩ := himg
  exact hdet_ne t ht
