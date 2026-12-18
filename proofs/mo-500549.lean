import OMAStatements.S_mo_500549

open Filter Topology

namespace OMA.S_mo_500549

private noncomputable def evalCoord (k : ℤ) : H →L[ℂ] ℂ :=
  lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 k

private lemma evalCoord_apply (k : ℤ) (x : H) : evalCoord k x = x k := rfl

private lemma summable_half_pow_natAbs : Summable (fun k : ℤ => ((1 / 2 : ℝ) ^ k.natAbs)) := by
  have hnat : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  refine summable_of_sum_le (c := 2 * ∑' n : ℕ, (1 / 2 : ℝ) ^ n) (fun _ => by positivity) fun s => ?_
  let s1 := s.filter (fun k : ℤ => 0 ≤ k)
  let s2 := s.filter (fun k : ℤ => k < 0)
  have hsplit : ∑ k ∈ s, (1 / 2 : ℝ) ^ k.natAbs =
      (∑ k ∈ s1, (1 / 2 : ℝ) ^ k.natAbs) + ∑ k ∈ s2, (1 / 2 : ℝ) ^ k.natAbs := by
    rw [← Finset.sum_filter_add_sum_filter_not s (fun k : ℤ => 0 ≤ k)]
    congr 2; ext k; simp [s2]
  rw [hsplit]
  have hle1 : ∑ k ∈ s1, (1 / 2 : ℝ) ^ k.natAbs ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ n := by
    have hinj : Set.InjOn Int.natAbs (s1 : Set ℤ) := by
      intro a ha b hb hab; simp only [Finset.mem_coe, Finset.mem_filter, s1] at ha hb; omega
    rw [← Finset.sum_image hinj]
    exact hnat.sum_le_tsum _ (fun _ _ => by positivity)
  have hle2 : ∑ k ∈ s2, (1 / 2 : ℝ) ^ k.natAbs ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ n := by
    have hinj : Set.InjOn Int.natAbs (s2 : Set ℤ) := by
      intro a ha b hb hab; simp only [Finset.mem_coe, Finset.mem_filter, s2] at ha hb; omega
    rw [← Finset.sum_image hinj]
    exact hnat.sum_le_tsum _ (fun _ _ => by positivity)
  linarith

private noncomputable def diagMul (c : ℤ → ℂ) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ k, ‖c k‖ ≤ C) :
    H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun x =>
        ⟨fun k => c k * x k, by
          show Memℓp _ 2
          have hx := (lp.memℓp x).summable (by norm_num : 0 < (2 : ENNReal).toReal)
          rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
          simp only [ENNReal.toReal_ofNat] at hx ⊢
          apply Summable.of_nonneg_of_le (fun k => by positivity) _ (hx.mul_left (C ^ (2 : ℝ)))
          intro k
          rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
          exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) (hb k) (by positivity)) (by positivity)⟩
      map_add' := fun x y => by ext k; exact mul_add (c k) (x k) (y k)
      map_smul' := fun r x => by ext k; exact mul_left_comm (c k) r (x k) }
    C
    (fun x => by
      rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ENNReal).toReal),
          lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ENNReal).toReal)]
      simp only [ENNReal.toReal_ofNat]
      have hC_eq : C = (C ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
        rw [← Real.rpow_mul hC]; norm_num
      conv_rhs => rw [hC_eq, ← Real.mul_rpow (by positivity) (tsum_nonneg fun _ => by positivity)]
      apply Real.rpow_le_rpow (tsum_nonneg fun _ => by positivity) _ (by positivity)
      rw [← tsum_mul_left]
      apply Summable.tsum_le_tsum
      · intro k
        change ‖c k * x k‖ ^ (2 : ℝ) ≤ C ^ (2 : ℝ) * ‖x k‖ ^ (2 : ℝ)
        rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) (hb k) (by positivity)) (by positivity)
      · have hx := (lp.memℓp x).summable (by norm_num : 0 < (2 : ENNReal).toReal)
        simp only [ENNReal.toReal_ofNat] at hx
        apply Summable.of_nonneg_of_le (fun k => by positivity) _ (hx.mul_left (C ^ (2 : ℝ)))
        intro k
        change ‖c k * x k‖ ^ (2 : ℝ) ≤ C ^ (2 : ℝ) * ‖x k‖ ^ (2 : ℝ)
        rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) (hb k) (by positivity)) (by positivity)
      · have hx := (lp.memℓp x).summable (by norm_num : 0 < (2 : ENNReal).toReal)
        simp only [ENNReal.toReal_ofNat] at hx
        exact hx.mul_left _)

private lemma diagMul_apply (c : ℤ → ℂ) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ k, ‖c k‖ ≤ C) (x : H) (k : ℤ) :
    diagMul c C hC hb x k = c k * x k := rfl

private noncomputable def shiftR : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun x =>
        ⟨fun k => x (k + 1), by
          show Memℓp _ 2
          have hx := (lp.memℓp x).summable (by norm_num : 0 < (2 : ENNReal).toReal)
          rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
          exact hx.comp_injective (fun a b (h : a + 1 = b + 1) => by omega)⟩
      map_add' := fun x y => by ext k; rfl
      map_smul' := fun r x => by ext k; rfl }
    1
    (fun x => by
      rw [one_mul, lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ENNReal).toReal),
          lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ENNReal).toReal)]
      apply le_of_eq
      congr 1
      exact Equiv.tsum_eq (Equiv.addRight (1 : ℤ)) (fun k => ‖x k‖ ^ (2 : ENNReal).toReal))

private noncomputable def shiftL : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun x =>
        ⟨fun k => x (k - 1), by
          show Memℓp _ 2
          have hx := (lp.memℓp x).summable (by norm_num : 0 < (2 : ENNReal).toReal)
          rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
          exact hx.comp_injective (fun a b (h : a - 1 = b - 1) => by omega)⟩
      map_add' := fun x y => by ext k; rfl
      map_smul' := fun r x => by ext k; rfl }
    1
    (fun x => by
      rw [one_mul, lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ENNReal).toReal),
          lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ENNReal).toReal)]
      apply le_of_eq
      congr 1
      exact Equiv.tsum_eq (Equiv.subRight (1 : ℤ)) (fun k => ‖x k‖ ^ (2 : ENNReal).toReal))

private lemma shiftR_apply (x : H) (k : ℤ) : shiftR x k = x (k + 1) := rfl
private lemma shiftL_apply (x : H) (k : ℤ) : shiftL x k = x (k - 1) := rfl

private noncomputable def opA : H →L[ℂ] H := shiftR + shiftL

private lemma opA_apply (x : H) (k : ℤ) : opA x k = x (k + 1) + x (k - 1) := rfl

private lemma norm_opA_le : ‖opA‖ ≤ 2 := by
  have hR : ‖shiftR‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hL : ‖shiftL‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  calc ‖opA‖ = ‖shiftR + shiftL‖ := rfl
    _ ≤ ‖shiftR‖ + ‖shiftL‖ := norm_add_le _ _
    _ ≤ 1 + 1 := add_le_add hR hL
    _ = 2 := by norm_num

private lemma isSelfAdjoint_opA : IsSelfAdjoint opA := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  have h1 : ∀ k : ℤ, inner ℂ (opA x k) (y k) = inner ℂ (x (k + 1)) (y k) + inner ℂ (x (k - 1)) (y k) := by
    intro k; simp [opA_apply]; ring
  have h2 : ∀ k : ℤ, inner ℂ (x k) (opA y k) = inner ℂ (x k) (y (k + 1)) + inner ℂ (x k) (y (k - 1)) := by
    intro k; simp [opA_apply]; ring
  refine (tsum_congr h1).trans (Eq.trans ?_ (tsum_congr h2).symm)
  have hs1 : Summable (fun k : ℤ => inner ℂ (x (k + 1)) (y k)) :=
    lp.summable_inner (shiftR x) y
  have hs2 : Summable (fun k : ℤ => inner ℂ (x (k - 1)) (y k)) :=
    lp.summable_inner (shiftL x) y
  have hs3 : Summable (fun k : ℤ => inner ℂ (x k) (y (k + 1))) :=
    lp.summable_inner x (shiftR y)
  have hs4 : Summable (fun k : ℤ => inner ℂ (x k) (y (k - 1))) :=
    lp.summable_inner x (shiftL y)
  rw [hs1.tsum_add hs2, hs3.tsum_add hs4]
  have heq1 : ∑' k : ℤ, inner ℂ (x (k + 1)) (y k) = ∑' k : ℤ, inner ℂ (x k) (y (k - 1)) := by
    have := Equiv.tsum_eq (Equiv.addRight (1 : ℤ)) (fun k => inner ℂ (x k) (y (k - 1)))
    simpa using this
  have heq2 : ∑' k : ℤ, inner ℂ (x (k - 1)) (y k) = ∑' k : ℤ, inner ℂ (x k) (y (k + 1)) := by
    have := Equiv.tsum_eq (Equiv.subRight (1 : ℤ)) (fun k => inner ℂ (x k) (y (k + 1)))
    simpa using this
  rw [heq1, heq2, add_comm]

private lemma norm_le_norm_of_mem_spectrum {t : ℝ} (ht : t ∈ spectrum ℝ opA) : ‖t‖ ≤ ‖opA‖ := by
  by_contra hlt
  push Not at hlt
  have ht0 : t ≠ 0 := by
    intro h0; subst h0; simp at hlt; linarith [norm_nonneg opA]
  have hnorm_lt : ‖(t⁻¹ : ℝ) • opA‖ < 1 := by
    rw [norm_smul, norm_inv, inv_mul_lt_iff₀ (norm_pos_iff.mpr ht0), mul_one]
    exact hlt
  have hu1 : IsUnit (1 - (t⁻¹ : ℝ) • opA) := isUnit_one_sub_of_norm_lt_one hnorm_lt
  have hu2 : IsUnit (algebraMap ℝ (H →L[ℂ] H) t * (1 - (t⁻¹ : ℝ) • opA)) :=
    ((isUnit_iff_ne_zero.mpr ht0).map (algebraMap ℝ (H →L[ℂ] H))).mul hu1
  have heq : algebraMap ℝ (H →L[ℂ] H) t * (1 - (t⁻¹ : ℝ) • opA) = algebraMap ℝ (H →L[ℂ] H) t - opA := by
    rw [mul_sub, mul_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      smul_smul, mul_inv_cancel₀ ht0, one_smul]
  rw [heq] at hu2
  exact ht hu2

private lemma five_halves_not_mem_spectrum : (5 / 2 : ℝ) ∉ spectrum ℝ opA := by
  intro hmem
  have h1 : ‖(5 / 2 : ℝ)‖ ≤ ‖opA‖ := norm_le_norm_of_mem_spectrum hmem
  have h2 : ‖(5 / 2 : ℝ)‖ = 5 / 2 := by norm_num
  linarith [norm_opA_le]

private def PhiSub : Submodule ℂ (ℕ → H) where
  carrier := { x | ∀ (n : ℕ) (k : ℤ), x (n + 1) k = (((2 : ℝ) ^ k.natAbs : ℝ) : ℂ) * x n k }
  add_mem' := fun hx hy n k => by
    simp only [Pi.add_apply, lp.coeFn_add, hx n k, hy n k, mul_add]
  zero_mem' := fun n k => by simp
  smul_mem' := fun c x hx n k => by
    simp only [Pi.smul_apply, lp.coeFn_smul, hx n k, smul_eq_mul, mul_left_comm]

private abbrev Phi := PhiSub

private noncomputable def projPhi (n : ℕ) : Phi →L[ℂ] H :=
  (ContinuousLinearMap.proj n).comp PhiSub.subtypeL

private noncomputable def stepB : H →L[ℂ] H :=
  diagMul (fun k : ℤ => (((1 / 2 : ℝ) ^ k.natAbs : ℝ) : ℂ)) 1 zero_le_one (fun k => by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact pow_le_one₀ (by positivity) (by norm_num))

private lemma nuclear_stepB : Nuclear stepB := by
  refine ⟨fun k => (((1 / 2 : ℝ) ^ k.natAbs : ℝ) : ℂ) • evalCoord k,
          fun k => lp.single 2 k (1 : ℂ), ?_, ?_⟩
  · apply Summable.of_nonneg_of_le (fun k => by positivity) _ summable_half_pow_natAbs
    intro k
    have hu : ‖((((1 / 2 : ℝ) ^ k.natAbs : ℝ) : ℂ) • evalCoord k)‖ ≤ (1 / 2 : ℝ) ^ k.natAbs := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have he : ‖evalCoord k‖ ≤ 1 := by
        apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        intro x; rw [one_mul]; exact lp.norm_apply_le_norm (by norm_num) x k
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k.natAbs]
    have hv : ‖(lp.single 2 k (1 : ℂ) : H)‖ = 1 := by simp [lp.norm_single]
    rw [hv, mul_one]
    exact hu
  · intro x
    have hsum := lp.hasSum_single (p := 2) (by norm_num : (2 : ENNReal) ≠ ⊤) (stepB x)
    convert hsum using 1
    ext k j
    by_cases h : j = k <;> simp [h, stepB, diagMul_apply, evalCoord_apply]

private lemma hasNuclearPresentation_Phi : HasNuclearPresentation Phi := by
  refine ⟨projPhi, ?_, ?_, ?_⟩
  · exact Topology.IsEmbedding.subtypeVal
  · have hrange : Set.range (fun (x : Phi) (n : ℕ) => projPhi n x) = PhiSub.carrier := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩; exact y.2
      · intro hx; exact ⟨⟨x, hx⟩, rfl⟩
    rw [hrange]
    have hEq : PhiSub.carrier = ⋂ n : ℕ, ⋂ k : ℤ,
        { x : ℕ → H | evalCoord k (x (n + 1)) = (((2 : ℝ) ^ k.natAbs : ℝ) : ℂ) * evalCoord k (x n) } := by
      ext x; simp [PhiSub, evalCoord_apply]
    rw [hEq]
    refine isClosed_iInter fun n => isClosed_iInter fun k => ?_
    exact isClosed_eq ((evalCoord k).continuous.comp (continuous_apply (n + 1)))
      (continuous_const.mul ((evalCoord k).continuous.comp (continuous_apply n)))
  · intro n
    refine ⟨stepB, nuclear_stepB, ?_⟩
    ext x k
    have hx := x.2 n k
    simp only [ContinuousLinearMap.comp_apply, projPhi, ContinuousLinearMap.proj_apply,
      Submodule.subtypeL_apply, stepB, diagMul_apply, hx]
    rw [← mul_assoc]
    have h1 : (((1 / 2 : ℝ) ^ k.natAbs : ℝ) : ℂ) * (((2 : ℝ) ^ k.natAbs : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← mul_pow]; norm_num
    rw [h1, one_mul]

private lemma projPhi_zero_injective : Function.Injective (projPhi 0) := by
  intro x y hxy
  ext n k
  induction n with
  | zero => exact congrArg (fun z : H => z k) hxy
  | succ n ih =>
    change x.1 (n + 1) k = y.1 (n + 1) k
    rw [x.2 n k, y.2 n k, ih]

private noncomputable def singlePhi (k : ℤ) (c : ℂ) : Phi :=
  ⟨fun n => (((2 : ℝ) ^ (n * k.natAbs) : ℝ) : ℂ) • lp.single 2 k c, by
    intro n j
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hjk : j = k
    · subst hjk
      simp only [lp.single_apply_self]
      rw [← mul_assoc]
      congr 1
      norm_cast
      rw [Nat.succ_mul, pow_add, mul_comm]
    · simp [lp.coeFn_single, Pi.single_eq_of_ne hjk]⟩

private lemma projPhi_zero_singlePhi (k : ℤ) (c : ℂ) :
    projPhi 0 (singlePhi k c) = lp.single 2 k c := by
  ext j
  simp [projPhi, singlePhi]

private lemma projPhi_zero_denseRange : DenseRange (projPhi 0) := by
  have hsub : Set.range (projPhi 0) ⊇ (Submodule.span ℂ (Set.range (fun p : ℤ × ℂ => (lp.single 2 p.1 p.2 : H))) : Set H) := by
    have hrange_eq : Set.range (projPhi 0) = (LinearMap.range (projPhi 0).toLinearMap : Set H) := rfl
    rw [hrange_eq]
    change ((Submodule.span ℂ _ : Submodule ℂ H) : Set H) ⊆ (LinearMap.range (projPhi 0).toLinearMap : Set H)
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    rintro _ ⟨⟨k, c⟩, rfl⟩
    exact ⟨singlePhi k c, projPhi_zero_singlePhi k c⟩
  have hdense : Dense (Submodule.span ℂ (Set.range (fun p : ℤ × ℂ => (lp.single 2 p.1 p.2 : H))) : Set H) := by
    rw [dense_iff_closure_eq]
    ext x
    simp only [Set.mem_univ, iff_true]
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hsum : Tendsto (fun s : Finset ℤ => ∑ k ∈ s, (lp.single 2 k (x k) : H)) atTop (𝓝 x) :=
      lp.hasSum_single (p := 2) (by norm_num : (2 : ENNReal) ≠ ⊤) x
    rw [Metric.tendsto_atTop] at hsum
    obtain ⟨s, hs⟩ := hsum ε hε
    refine ⟨∑ k ∈ s, lp.single 2 k (x k), ?_, ?_⟩
    · exact Submodule.sum_mem _ fun k _ => Submodule.subset_span ⟨(k, x k), rfl⟩
    · rw [dist_comm]; exact hs s Finset.Subset.rfl
  exact hdense.mono hsub

private noncomputable def opAOnLevel (n : ℕ) : H →L[ℂ] H :=
  (diagMul (fun k : ℤ => (((2 : ℝ) ^ ((n * k.natAbs : ℤ) - (n * (k + 1).natAbs : ℤ)) : ℝ) : ℂ))
      ((2 : ℝ) ^ n) (by positivity) (fun k => by
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have hle : (n * k.natAbs : ℤ) - (n * (k + 1).natAbs : ℤ) ≤ (n : ℤ) := by
          have : (k.natAbs : ℤ) - ((k + 1).natAbs : ℤ) ≤ 1 := by omega
          nlinarith
        calc (2 : ℝ) ^ ((n * k.natAbs : ℤ) - (n * (k + 1).natAbs : ℤ))
            ≤ (2 : ℝ) ^ (n : ℤ) := zpow_le_zpow_right₀ (by norm_num) hle
          _ = (2 : ℝ) ^ n := zpow_natCast 2 n)).comp shiftR +
  (diagMul (fun k : ℤ => (((2 : ℝ) ^ ((n * k.natAbs : ℤ) - (n * (k - 1).natAbs : ℤ)) : ℝ) : ℂ))
      ((2 : ℝ) ^ n) (by positivity) (fun k => by
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have hle : (n * k.natAbs : ℤ) - (n * (k - 1).natAbs : ℤ) ≤ (n : ℤ) := by
          have : (k.natAbs : ℤ) - ((k - 1).natAbs : ℤ) ≤ 1 := by omega
          nlinarith
        calc (2 : ℝ) ^ ((n * k.natAbs : ℤ) - (n * (k - 1).natAbs : ℤ))
            ≤ (2 : ℝ) ^ (n : ℤ) := zpow_le_zpow_right₀ (by norm_num) hle
          _ = (2 : ℝ) ^ n := zpow_natCast 2 n)).comp shiftL

private lemma phi_level_eq (x : Phi) (n : ℕ) (k : ℤ) :
    x.1 n k = (((2 : ℝ) ^ (n * k.natAbs) : ℝ) : ℂ) * x.1 0 k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [x.2 n k, ih, ← mul_assoc]
    congr 1
    norm_cast
    rw [Nat.succ_mul, pow_add, mul_comm]

private lemma opAOnLevel_apply (x : Phi) (n : ℕ) (k : ℤ) :
    opAOnLevel n (x.1 n) k = (((2 : ℝ) ^ (n * k.natAbs) : ℝ) : ℂ) * (x.1 0 (k + 1) + x.1 0 (k - 1)) := by
  simp only [opAOnLevel, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    lp.coeFn_add, Pi.add_apply, diagMul_apply, shiftR_apply, shiftL_apply]
  rw [phi_level_eq x n (k + 1), phi_level_eq x n (k - 1)]
  rw [← mul_assoc, ← mul_assoc, mul_add]
  congr 1
  · congr 1
    rw [← Complex.ofReal_mul]
    congr 1
    rw [← zpow_natCast (2 : ℝ) (n * (k + 1).natAbs), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    have hexp : (n * k.natAbs : ℤ) - (n * (k + 1).natAbs : ℤ) + ((n * (k + 1).natAbs : ℕ) : ℤ) = ((n * k.natAbs : ℕ) : ℤ) := by
      push_cast; ring
    rw [hexp, zpow_natCast]
  · congr 1
    rw [← Complex.ofReal_mul]
    congr 1
    rw [← zpow_natCast (2 : ℝ) (n * (k - 1).natAbs), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    have hexp : (n * k.natAbs : ℤ) - (n * (k - 1).natAbs : ℤ) + ((n * (k - 1).natAbs : ℕ) : ℤ) = ((n * k.natAbs : ℕ) : ℤ) := by
      push_cast; ring
    rw [hexp, zpow_natCast]

private noncomputable def opAPhi : Phi →L[ℂ] Phi :=
  { toFun := fun x =>
      ⟨fun n => opAOnLevel n (x.1 n), by
        intro n k
        rw [opAOnLevel_apply, opAOnLevel_apply, ← mul_assoc]
        congr 1
        norm_cast
        rw [Nat.succ_mul, pow_add, mul_comm]⟩
    map_add' := fun x y => by ext n k; simp
    map_smul' := fun c x => by ext n k; simp
    cont := by
      rw [continuous_induced_rng]
      exact continuous_pi fun n => (opAOnLevel n).continuous.comp ((continuous_apply n).comp continuous_subtype_val) }

private lemma projPhi_zero_opAPhi (x : Phi) : projPhi 0 (opAPhi x) = opA (projPhi 0 x) := by
  ext k
  simp [projPhi, opAPhi, opAOnLevel_apply, opA_apply]

private noncomputable def vecV0 : H :=
  ⟨fun k : ℤ => (((2 : ℝ) ^ (k - 2 * (k.natAbs : ℤ)) : ℝ) : ℂ), by
    show Memℓp _ 2
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
    simp only [ENNReal.toReal_ofNat]
    apply Summable.of_nonneg_of_le (fun k => by positivity) _ summable_half_pow_natAbs
    intro k
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hle : k - 2 * (k.natAbs : ℤ) ≤ -(k.natAbs : ℤ) := by omega
    have h1 : (2 : ℝ) ^ (k - 2 * (k.natAbs : ℤ)) ≤ (1 / 2 : ℝ) ^ k.natAbs := by
      calc (2 : ℝ) ^ (k - 2 * (k.natAbs : ℤ))
          ≤ (2 : ℝ) ^ (-(k.natAbs : ℤ)) := zpow_le_zpow_right₀ (by norm_num) hle
        _ = (1 / 2 : ℝ) ^ k.natAbs := by rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    have hle1 : (1 / 2 : ℝ) ^ k.natAbs ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    calc ((2 : ℝ) ^ (k - 2 * (k.natAbs : ℤ))) ^ (2 : ℝ)
        ≤ ((1 / 2 : ℝ) ^ k.natAbs) ^ (2 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
      _ = ((1 / 2 : ℝ) ^ k.natAbs) * ((1 / 2 : ℝ) ^ k.natAbs) := by rw [Real.rpow_two, sq]
      _ ≤ 1 * ((1 / 2 : ℝ) ^ k.natAbs) := mul_le_mul_of_nonneg_right hle1 (by positivity)
      _ = (1 / 2 : ℝ) ^ k.natAbs := one_mul _⟩

private noncomputable def funcEll : Phi →L[ℂ] ℂ :=
  (innerSL ℂ vecV0).comp (projPhi 2)

private lemma funcEll_eq_tsum (x : Phi) :
    funcEll x = ∑' k : ℤ, (((2 : ℝ) ^ k : ℝ) : ℂ) * x.1 0 k := by
  simp only [funcEll, ContinuousLinearMap.comp_apply, innerSL_apply_apply, projPhi,
    ContinuousLinearMap.proj_apply, Submodule.subtypeL_apply, lp.inner_eq_tsum]
  congr 1
  ext k
  rw [phi_level_eq x 2 k]
  simp only [vecV0, RCLike.inner_apply, Complex.conj_ofReal]
  rw [mul_right_comm, ← Complex.ofReal_mul]
  congr 2
  rw [← zpow_natCast (2 : ℝ) (2 * k.natAbs), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 1
  omega

private lemma funcEll_ne_zero : funcEll ≠ 0 := by
  intro h
  have h0 := congrArg (fun f : Phi →L[ℂ] ℂ => f (singlePhi 0 1)) h
  rw [funcEll_eq_tsum] at h0
  simp only [ContinuousLinearMap.zero_apply, singlePhi, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, zero_mul, pow_zero, Complex.ofReal_one, one_mul] at h0
  have htsum : ∑' k : ℤ, (((2 : ℝ) ^ k : ℝ) : ℂ) * (lp.single 2 (0 : ℤ) (1 : ℂ) : H) k = 1 := by
    rw [tsum_eq_single (0 : ℤ)]
    · simp
    · intro k hk; simp [lp.coeFn_single, Pi.single_eq_of_ne hk]
  rw [htsum] at h0
  exact one_ne_zero h0

private lemma funcEll_opAPhi (x : Phi) :
    funcEll (opAPhi x) = ((5 / 2 : ℝ) : ℂ) * funcEll x := by
  have hs : Summable (fun k : ℤ => (((2 : ℝ) ^ k : ℝ) : ℂ) * x.1 0 k) := by
    have h0 := lp.summable_inner (𝕜 := ℂ) vecV0 (x.1 2)
    refine h0.congr fun k => ?_
    rw [phi_level_eq x 2 k]
    simp only [vecV0, RCLike.inner_apply, Complex.conj_ofReal]
    rw [mul_right_comm, ← Complex.ofReal_mul]
    congr 2
    rw [← zpow_natCast (2 : ℝ) (2 * k.natAbs), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1
    omega
  rw [funcEll_eq_tsum, funcEll_eq_tsum]
  have harg : (fun k : ℤ => (((2 : ℝ) ^ k : ℝ) : ℂ) * (opAPhi x).1 0 k) =
      fun k : ℤ => (((2 : ℝ) ^ k : ℝ) : ℂ) * x.1 0 (k + 1) +
        (((2 : ℝ) ^ k : ℝ) : ℂ) * x.1 0 (k - 1) := by
    ext k
    simp [opAPhi, opAOnLevel_apply, mul_add]
  rw [harg]
  have hs1 : Summable (fun k : ℤ => (((2 : ℝ) ^ k : ℝ) : ℂ) * x.1 0 (k + 1)) := by
    have hcomp := hs.comp_injective (fun a b (h : a + 1 = b + 1) => by omega)
    have heq : (fun k : ℤ => (((2 : ℝ) ^ k : ℝ) : ℂ) * x.1 0 (k + 1)) =
        fun k : ℤ => ((1 / 2 : ℝ) : ℂ) * ((((2 : ℝ) ^ (k + 1) : ℝ) : ℂ) * x.1 0 (k + 1)) := by
      ext k
      rw [← mul_assoc]
      congr 1
      norm_cast
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]; ring
    rw [heq]
    exact hcomp.mul_left _
  have hs2 : Summable (fun k : ℤ => (((2 : ℝ) ^ k : ℝ) : ℂ) * x.1 0 (k - 1)) := by
    have hcomp := hs.comp_injective (fun a b (h : a - 1 = b - 1) => by omega)
    have heq : (fun k : ℤ => (((2 : ℝ) ^ k : ℝ) : ℂ) * x.1 0 (k - 1)) =
        fun k : ℤ => ((2 : ℝ) : ℂ) * ((((2 : ℝ) ^ (k - 1) : ℝ) : ℂ) * x.1 0 (k - 1)) := by
      ext k
      rw [← mul_assoc]
      congr 1
      norm_cast
      rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]; ring
    rw [heq]
    exact hcomp.mul_left _
  rw [hs1.tsum_add hs2]
  have ht1 : ∑' k : ℤ, (((2 : ℝ) ^ k : ℝ) : ℂ) * x.1 0 (k + 1) =
      ((1 / 2 : ℝ) : ℂ) * ∑' k : ℤ, (((2 : ℝ) ^ k : ℝ) : ℂ) * x.1 0 k := by
    rw [← tsum_mul_left]
    have := Equiv.tsum_eq (Equiv.addRight (1 : ℤ)) (fun k => ((1 / 2 : ℝ) : ℂ) * ((((2 : ℝ) ^ k : ℝ) : ℂ) * x.1 0 k))
    rw [← this]
    congr 1; ext k; rw [← mul_assoc]; congr 1; norm_cast
    change (2 : ℝ) ^ k = 1 / 2 * (2 : ℝ) ^ (k + 1)
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]; ring
  have ht2 : ∑' k : ℤ, (((2 : ℝ) ^ k : ℝ) : ℂ) * x.1 0 (k - 1) =
      ((2 : ℝ) : ℂ) * ∑' k : ℤ, (((2 : ℝ) ^ k : ℝ) : ℂ) * x.1 0 k := by
    rw [← tsum_mul_left]
    have := Equiv.tsum_eq (Equiv.subRight (1 : ℤ)) (fun k => ((2 : ℝ) : ℂ) * ((((2 : ℝ) ^ k : ℝ) : ℂ) * x.1 0 k))
    rw [← this]
    congr 1; ext k; rw [← mul_assoc]; congr 1; norm_cast
    change (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1)
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]; ring
  rw [ht1, ht2, ← add_mul]
  congr 1
  norm_cast
  norm_num

end OMA.S_mo_500549

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_500549.main) := by
  intro hmain
  let b : ContDiffBump (0 : ℝ) := ⟨2, 5 / 2, by norm_num, by norm_num⟩
  have hspec := hmain OMA.S_mo_500549.Phi
    OMA.S_mo_500549.hasNuclearPresentation_Phi
    (OMA.S_mo_500549.projPhi 0)
    OMA.S_mo_500549.projPhi_zero_injective
    OMA.S_mo_500549.projPhi_zero_denseRange
    OMA.S_mo_500549.opA
    OMA.S_mo_500549.opAPhi
    OMA.S_mo_500549.isSelfAdjoint_opA
    OMA.S_mo_500549.projPhi_zero_opAPhi
    OMA.S_mo_500549.funcEll
    OMA.S_mo_500549.funcEll_ne_zero
    (5 / 2 : ℝ)
    OMA.S_mo_500549.five_halves_not_mem_spectrum
    OMA.S_mo_500549.funcEll_opAPhi
    b
    b.contDiff
    b.hasCompactSupport
    (OMA.S_mo_500549.singlePhi 0 1)
  obtain ⟨ψ, hψ_j, hψ_ell⟩ := hspec
  have hcfc : cfc (b : ℝ → ℝ) OMA.S_mo_500549.opA = 1 := by
    have hcongr : cfc (b : ℝ → ℝ) OMA.S_mo_500549.opA = cfc (fun _ : ℝ => (1 : ℝ)) OMA.S_mo_500549.opA := by
      apply cfc_congr
      intro t ht
      apply b.one_of_mem_closedBall
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      have hle : ‖t‖ ≤ ‖OMA.S_mo_500549.opA‖ := OMA.S_mo_500549.norm_le_norm_of_mem_spectrum ht
      exact le_trans hle OMA.S_mo_500549.norm_opA_le
    rw [hcongr, cfc_const_one ℝ OMA.S_mo_500549.opA (ha := OMA.S_mo_500549.isSelfAdjoint_opA)]
  rw [hcfc, ContinuousLinearMap.one_apply] at hψ_j
  have hψ_eq : ψ = OMA.S_mo_500549.singlePhi 0 1 := OMA.S_mo_500549.projPhi_zero_injective hψ_j
  rw [hψ_eq] at hψ_ell
  have hb0 : b (5 / 2 : ℝ) = 0 := by
    apply b.zero_of_le_dist
    rw [Real.dist_eq, sub_zero, abs_of_pos (by norm_num)]
  rw [hb0, Complex.ofReal_zero, zero_mul] at hψ_ell
  have hell1 : OMA.S_mo_500549.funcEll (OMA.S_mo_500549.singlePhi 0 1) = 1 := by
    rw [OMA.S_mo_500549.funcEll_eq_tsum]
    simp only [OMA.S_mo_500549.singlePhi, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      zero_mul, pow_zero, Complex.ofReal_one, one_mul]
    rw [tsum_eq_single (0 : ℤ)]
    · simp
    · intro k hk; simp [lp.coeFn_single, Pi.single_eq_of_ne hk]
  rw [hell1] at hψ_ell
  exact one_ne_zero hψ_ell
