import OMAStatements.S_mo_377373

open Filter Topology OMA.S_mo_377373

namespace Mo377373Disproof

-- `A = C(OnePoint ℕ, ℂ)` is a unital C*-algebra, hence `SigmaUnital A`.
abbrev A : Type := C(OnePoint ℕ, ℂ)

-- `B = ZeroAtInftyContinuousMap ℕ ℂ` is a non-unital C*-algebra.
abbrev B : Type := ZeroAtInftyContinuousMap ℕ ℂ

private lemma b_norm_le (b : B) {C : ℝ} (hC : 0 ≤ C) (h : ∀ n, ‖b n‖ ≤ C) : ‖b‖ ≤ C := by
  change ‖b.toBCF‖ ≤ C
  exact (BoundedContinuousFunction.norm_le hC).mpr h

private lemma b_norm_coe_le (b : B) (n : ℕ) : ‖b n‖ ≤ ‖b‖ :=
  BoundedContinuousFunction.norm_coe_le_norm b.toBCF n

-- Multiplication by a bounded function `g : ℕ → ℂ` on `B` as a `DoubleCentralizer ℂ B`.
private noncomputable def multBy (g : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C) (hg : ∀ n, ‖g n‖ ≤ C) :
    Mult B :=
  let mulL : B →L[ℂ] B :=
    LinearMap.mkContinuous
      { toFun := fun b =>
          { toFun := fun n => g n * b n
            continuous_toFun := continuous_of_discreteTopology
            zero_at_infty' := by
              rw [Metric.tendsto_nhds]
              intro ε hε
              have hε' : 0 < ε / (C + 1) := div_pos hε (by linarith)
              filter_upwards [Metric.tendsto_nhds.mp b.zero_at_infty' (ε / (C + 1)) hε'] with n hn
              simp only [dist_zero_right] at hn ⊢
              calc ‖g n * b n‖ = ‖g n‖ * ‖b n‖ := norm_mul _ _
                _ ≤ C * ‖b n‖ := mul_le_mul_of_nonneg_right (hg n) (norm_nonneg _)
                _ ≤ (C + 1) * ‖b n‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
                _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hn (by linarith)
                _ = ε := mul_div_cancel₀ ε (by linarith) }
        map_add' := fun x y => by ext n; simp [mul_add]
        map_smul' := fun c x => by ext n; simp [mul_left_comm] }
      C (fun b => by
        refine b_norm_le _ (mul_nonneg hC (norm_nonneg b)) fun n => ?_
        calc ‖g n * b n‖ = ‖g n‖ * ‖b n‖ := norm_mul _ _
          _ ≤ C * ‖b n‖ := mul_le_mul_of_nonneg_right (hg n) (norm_nonneg _)
          _ ≤ C * ‖b‖ := mul_le_mul_of_nonneg_left (b_norm_coe_le b n) hC)
  { fst := mulL
    snd := mulL
    central := fun x y => by ext n; simp [mulL, mul_assoc, mul_left_comm, mul_comm] }

private lemma multBy_fst_apply (g : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C) (hg : ∀ n, ‖g n‖ ≤ C)
    (b : B) (n : ℕ) :
    ((multBy g C hC hg).fst b) n = g n * b n := rfl

private lemma multBy_snd_apply (g : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C) (hg : ∀ n, ‖g n‖ ≤ C)
    (b : B) (n : ℕ) :
    ((multBy g C hC hg).snd b) n = g n * b n := rfl

-- The unital *-homomorphism `f : Mult A →⋆ₐ[ℂ] Mult B` sending `m` to multiplication by `n ↦ (m.fst 1) n`.
private noncomputable def f : Mult A →⋆ₐ[ℂ] Mult B where
  toFun m := multBy (fun n => (m.fst 1) (n : OnePoint ℕ)) ‖m.fst 1‖ (norm_nonneg _)
    (fun n => ContinuousMap.norm_coe_le_norm (m.fst 1) (n : OnePoint ℕ))
  map_one' := by
    ext b n <;> simp [multBy_fst_apply, multBy_snd_apply]
  map_mul' m₁ m₂ := by
    have h12 : (m₁.fst (m₂.fst 1)) = m₁.fst 1 * m₂.fst 1 := by
      have := m₁.central 1 (m₂.fst 1)
      have hsnd : m₁.snd 1 = m₁.fst 1 := by
        have h := m₁.central 1 1
        simpa using h
      simpa [hsnd] using this.symm
    ext b n
    · simp only [multBy_fst_apply, DoubleCentralizer.mul_fst, ContinuousLinearMap.mul_apply]
      rw [h12]
      simp [mul_assoc]
    · simp only [multBy_snd_apply, DoubleCentralizer.mul_snd, DoubleCentralizer.mul_fst,
        ContinuousLinearMap.mul_apply]
      rw [h12]
      simp [mul_assoc, mul_left_comm, mul_comm]
  map_zero' := by
    ext b n <;> simp [multBy_fst_apply, multBy_snd_apply]
  map_add' m₁ m₂ := by
    ext b n <;> simp [multBy_fst_apply, multBy_snd_apply, add_mul]
  commutes' c := by
    ext b n <;> simp [multBy_fst_apply, multBy_snd_apply, Algebra.algebraMap_eq_smul_one]
  map_star' m := by
    have hsnd : m.snd 1 = m.fst 1 := by
      have h := m.central 1 1
      simpa using h
    ext b n
    · change ((star m).fst 1) (n : OnePoint ℕ) * b n =
        (star ((multBy (fun n => (m.fst 1) (n : OnePoint ℕ)) ‖m.fst 1‖ (norm_nonneg _) _).snd (star b))) n
      simp [DoubleCentralizer.star_fst, multBy_snd_apply, hsnd, mul_comm]
    · change ((star m).fst 1) (n : OnePoint ℕ) * b n =
        (star ((multBy (fun n => (m.fst 1) (n : OnePoint ℕ)) ‖m.fst 1‖ (norm_nonneg _) _).fst (star b))) n
      simp [DoubleCentralizer.star_fst, multBy_fst_apply, hsnd, mul_comm]

-- `f` is continuous from `strictTopology A` to `strictTopology B` (and also norm-continuous).
private lemma isStrict_f : IsStrict f := by
  constructor
  · -- Norm-continuous: `‖f m‖ ≤ ‖m‖`
    have hlip : ∀ m₁ m₂ : Mult A, ‖f m₁ - f m₂‖ ≤ ‖m₁ - m₂‖ := by
      intro m₁ m₂
      rw [← map_sub]
      generalize m₁ - m₂ = m
      have h1 : ‖(f m).fst‖ ≤ ‖m.fst 1‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun b => ?_
        refine b_norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun n => ?_
        simp only [f, StarAlgHom.coe_mk, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
          OneHom.coe_mk, multBy_fst_apply, norm_mul]
        exact mul_le_mul (ContinuousMap.norm_coe_le_norm (m.fst 1) (n : OnePoint ℕ))
          (b_norm_coe_le b n) (norm_nonneg _) (norm_nonneg _)
      have h2 : ‖m.fst 1‖ ≤ ‖m‖ := by
        calc ‖m.fst 1‖ ≤ ‖m.fst‖ * ‖(1 : A)‖ := m.fst.le_opNorm 1
          _ ≤ ‖m.fst‖ * 1 := mul_le_mul_of_nonneg_left norm_one.le (norm_nonneg _)
          _ = ‖m.fst‖ := mul_one _
          _ ≤ ‖m‖ := DoubleCentralizer.norm_def m ▸ le_max_left _ _
      have h3 : ‖f m‖ = ‖(f m).fst‖ := DoubleCentralizer.norm_def (f m) ▸ max_eq_left (le_refl _)
      rw [h3]
      exact h1.trans h2
    exact (LipschitzWith.of_dist_le_mul (K := 1) fun m₁ m₂ => by
      simpa [dist_eq_norm] using hlip m₁ m₂).continuous
  · -- Strictly continuous on every ball (in fact globally strictly continuous!)
    intro r
    have hcont_mul : ∀ b : B, Continuous (fun a : A =>
        (multBy (fun n => a (n : OnePoint ℕ)) ‖a‖ (norm_nonneg _)
          (fun n => ContinuousMap.norm_coe_le_norm a (n : OnePoint ℕ))).fst b) := by
      intro b
      refine (LipschitzWith.of_dist_le_mul (K := ⟨‖b‖, norm_nonneg b⟩) fun a₁ a₂ => ?_).continuous
      rw [dist_eq_norm, dist_eq_norm]
      refine b_norm_le _ (mul_nonneg (norm_nonneg b) (norm_nonneg _)) fun n => ?_
      change ‖a₁ (n : OnePoint ℕ) * b n - a₂ (n : OnePoint ℕ) * b n‖ ≤ ‖b‖ * ‖a₁ - a₂‖
      rw [← sub_mul, norm_mul, mul_comm]
      exact mul_le_mul (b_norm_coe_le b n)
        (ContinuousMap.norm_coe_le_norm (a₁ - a₂) (n : OnePoint ℕ)) (norm_nonneg _) (norm_nonneg _)
    let : TopologicalSpace (Mult A) := strictTopology A
    let : TopologicalSpace (Mult B) := strictTopology B
    have hcont_ev : @Continuous (Mult A) A (strictTopology A) inferInstance (fun m => m.fst 1) := by
      have h1 : @Continuous (Mult A) (A → A × A) (strictTopology A) inferInstance (actions A) :=
        continuous_induced_dom
      exact continuous_fst.comp ((continuous_apply (1 : A)).comp h1)
    refine Continuous.continuousOn ?_
    change @Continuous (Mult A) (Mult B) (strictTopology A)
      (TopologicalSpace.induced (actions B) inferInstance) f
    rw [continuous_induced_rng, continuous_pi_iff]
    intro b
    exact ((hcont_mul b).comp hcont_ev).prodMk ((hcont_mul b).comp hcont_ev)

-- Indicator function `δ_n ∈ B`.
private def deltaB (n : ℕ) : B where
  toFun k := if k = n then 1 else 0
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [tendsto_nhds]
    intro s _ h0
    rw [Filter.cocompact_eq_cofinite, Filter.mem_cofinite]
    refine (Set.finite_singleton n).subset ?_
    intro k hk
    simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_singleton_iff] at hk ⊢
    by_contra hne
    exact hk (by simp [hne, h0])

-- Truncated alternating function `a_N ∈ A = C(OnePoint ℕ, ℂ)`.
private def truncAlt (N : ℕ) : A where
  toFun
    | none => 0
    | some n => if n < N then (-1 : ℂ) ^ n else 0
  continuous_toFun := by
    rw [OnePoint.continuous_iff_from_nat]
    rw [tendsto_nhds]
    intro s _ h0
    rw [Filter.mem_atTop_sets]
    refine ⟨N, fun n hn => ?_⟩
    have hnot : ¬ n < N := not_lt.mpr hn
    simpa [hnot] using h0

-- The alternating multiplier `m₀ ∈ Mult B`.
private noncomputable def m₀ : Mult B :=
  multBy (fun n => (-1 : ℂ) ^ n) 1 zero_le_one (fun n => by simp)

end Mo377373Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_377373.main) := by
  intro hmain
  have hSigma : SigmaUnital Mo377373Disproof.A := by
    refine ⟨fun _ => 1, fun _ => ⟨norm_one.le, ⟨1, by simp⟩⟩, fun a => ⟨?_, ?_⟩⟩ <;> simp
  have hClosed : @IsClosed (Mult Mo377373Disproof.B) (strictTopology Mo377373Disproof.B)
      (Set.range Mo377373Disproof.f) :=
    hmain Mo377373Disproof.A Mo377373Disproof.B hSigma Mo377373Disproof.f Mo377373Disproof.isStrict_f
  -- Show `m₀ ∈ closure (Set.range f)` in `strictTopology B`:
  letI : TopologicalSpace (Mult Mo377373Disproof.B) := strictTopology Mo377373Disproof.B
  have hMemClosure : Mo377373Disproof.m₀ ∈ closure (Set.range Mo377373Disproof.f) := by
    let seq : ℕ → Mult Mo377373Disproof.B := fun N =>
      Mo377373Disproof.f ((Mo377373Disproof.truncAlt N : Mo377373Disproof.A) : Mult Mo377373Disproof.A)
    have htend : Tendsto seq atTop (𝓝 Mo377373Disproof.m₀) := by
      change Tendsto seq atTop
        (@nhds (Mult Mo377373Disproof.B)
          (TopologicalSpace.induced (actions Mo377373Disproof.B) inferInstance) Mo377373Disproof.m₀)
      rw [nhds_induced, tendsto_comap_iff, tendsto_pi_nhds]
      intro b
      have hconv : Tendsto (fun N => (seq N).fst b) atTop (𝓝 (Mo377373Disproof.m₀.fst b)) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        have hb : ∀ᶠ n in (cofinite : Filter ℕ), dist (b n) 0 < ε / 2 := by
          rw [← Filter.cocompact_eq_cofinite]
          exact Metric.tendsto_nhds.mp b.zero_at_infty' (ε / 2) (half_pos hε)
        rw [Filter.eventually_cofinite] at hb
        rcases hb.bddAbove with ⟨N₀, hN₀⟩
        refine Filter.eventually_atTop.mpr ⟨N₀ + 1, fun N hN => ?_⟩
        rw [dist_eq_norm]
        have hle : ‖(seq N).fst b - Mo377373Disproof.m₀.fst b‖ ≤ ε / 2 := by
          refine Mo377373Disproof.b_norm_le _ (le_of_lt (half_pos hε)) fun n => ?_
          have hseq : ((seq N).fst b - Mo377373Disproof.m₀.fst b) n =
              (if n < N then (-1 : ℂ) ^ n else 0) * b n - (-1 : ℂ) ^ n * b n := by
            simp [seq, Mo377373Disproof.f, Mo377373Disproof.m₀, Mo377373Disproof.multBy_fst_apply,
              Mo377373Disproof.truncAlt]
          rw [hseq]
          by_cases hn : n < N
          · simp [hn, le_of_lt (half_pos hε)]
          · simp only [hn, ↓reduceIte, zero_mul, zero_sub, norm_neg, norm_mul, norm_pow,
              norm_one, one_pow, one_mul]
            have hnot : n ∉ {x | ¬ dist (b x) 0 < ε / 2} := by
              intro hmem
              have hle' : n ≤ N₀ := hN₀ hmem
              omega
            simp only [Set.mem_setOf_eq, not_not, dist_zero_right] at hnot
            exact le_of_lt hnot
        linarith
      exact hconv.prodMk_nhds hconv
    exact mem_closure_of_tendsto htend (Filter.Eventually.of_forall fun N => ⟨_, rfl⟩)
  -- Since `Set.range f` is closed, `m₀ ∈ Set.range f`:
  have hMem : Mo377373Disproof.m₀ ∈ Set.range Mo377373Disproof.f := by
    rw [← hClosed.closure_eq]
    exact hMemClosure
  rcases hMem with ⟨m, hm⟩
  -- Evaluating at `deltaB n` shows `(m.fst 1) (n : OnePoint ℕ) = (-1)^n` for all `n`:
  have hval : ∀ n : ℕ, (m.fst 1) (n : OnePoint ℕ) = (-1 : ℂ) ^ n := by
    intro n
    have h1 := congrArg (fun M : Mult Mo377373Disproof.B => (M.fst (Mo377373Disproof.deltaB n)) n) hm
    simpa [Mo377373Disproof.f, Mo377373Disproof.m₀, Mo377373Disproof.multBy_fst_apply,
      Mo377373Disproof.deltaB] using h1
  -- But `m.fst 1 ∈ C(OnePoint ℕ, ℂ)` implies `fun n => (m.fst 1) n` converges as `n → ∞`!
  have hlim : Tendsto (fun n : ℕ => (-1 : ℂ) ^ n) atTop (𝓝 ((m.fst 1) OnePoint.infty)) := by
    have hc := (OnePoint.continuous_iff_from_nat (f := (m.fst 1))).mp (m.fst 1).continuous
    simpa [hval] using hc
  -- Contradiction: `(-1)^(2k) = 1` and `(-1)^(2k+1) = -1`!
  have h1 : Tendsto (fun k : ℕ => (-1 : ℂ) ^ (2 * k)) atTop (𝓝 ((m.fst 1) OnePoint.infty)) :=
    hlim.comp (tendsto_atTop_atTop.mpr fun N => ⟨N, fun k hk => by omega⟩)
  have h2 : Tendsto (fun k : ℕ => (-1 : ℂ) ^ (2 * k + 1)) atTop (𝓝 ((m.fst 1) OnePoint.infty)) :=
    hlim.comp (tendsto_atTop_atTop.mpr fun N => ⟨N, fun k hk => by omega⟩)
  have h1' : (m.fst 1) OnePoint.infty = 1 :=
    tendsto_nhds_unique h1 (by simp [pow_mul])
  have h2' : (m.fst 1) OnePoint.infty = -1 :=
    tendsto_nhds_unique h2 (by simp [pow_succ, pow_mul])
  have : (1 : ℂ) = -1 := h1'.symm.trans h2'
  norm_num at this
