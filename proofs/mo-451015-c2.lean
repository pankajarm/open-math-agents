import OMAStatements.S_mo_451015_c2

/-!
Proof of `OMA.S_mo_451015_c2.main` (full resolution of MathOverflow 451015: sphere midpoint
obstruction, convexity characterization of discrete and Bochner ambient means, non-convexity of
all isometric embeddings of spheres into Euclidean space, and affine rigidity with full embedding
independence of discrete and integral means).

Credit: @pankajarm (corrected edition); preserves the sphere midpoint proof from
`proofs/mo-451015.lean` by @faddat (PR #225084).
-/

noncomputable section

namespace OMA.Mo451015C2

open MeasureTheory Filter Topology

private lemma part1 :
    ∀ (d : ℕ) (x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1),
      x ≠ y → ¬ ∃ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1,
        z.val = (1 / 2 : ℝ) • (x.val + y.val) := by
  intro d x y hxy ⟨z, hz⟩
  have hx : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.prop
  have hy : ‖y.val‖ = 1 := mem_sphere_zero_iff_norm.mp y.prop
  have hzn : ‖z.val‖ = 1 := mem_sphere_zero_iff_norm.mp z.prop
  have hne : x.val ≠ y.val := fun h => hxy (Subtype.ext h)
  have hlt := (norm_midpoint_lt_iff (hx.trans hy.symm)).2 hne
  rw [← hz, hzn, hx] at hlt
  exact lt_irrefl _ hlt

private lemma integral_mem_of_isClosed_convex {D : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin D))} (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Ω → EuclideanSpace ℝ (Fin D)} (hf_int : Integrable f μ) (hf_mem : ∀ ω, f ω ∈ S) :
    (∫ ω, f ω ∂μ) ∈ S := by
  by_contra hm
  obtain ⟨φ, u, hSu, hum⟩ := geometric_hahn_banach_closed_point hS_conv hS_closed hm
  have hcomm : φ (∫ ω, f ω ∂μ) = ∫ ω, φ (f ω) ∂μ := (φ.integral_comp_comm hf_int).symm
  have hnonneg : 0 ≤ ∫ ω, (u - φ (f ω)) ∂μ :=
    integral_nonneg fun ω => sub_nonneg.mpr (hSu (f ω) (hf_mem ω)).le
  have hsub : ∫ ω, (u - φ (f ω)) ∂μ = u - φ (∫ ω, f ω ∂μ) := by
    rw [integral_sub (integrable_const u) (φ.integrable_comp hf_int), integral_const,
      probReal_univ, one_smul, hcomm]
  linarith

private lemma empirical_mem_of_convex {D : ℕ} {M : Type}
    {Φ : M → EuclideanSpace ℝ (Fin D)} (hconv : Convex ℝ (Set.range Φ))
    {n : ℕ} (hn : 0 < n) (x : Fin n → M) :
    ((n : ℝ)⁻¹ • ∑ i : Fin n, Φ (x i)) ∈ Set.range Φ := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsum : ∑ _i : Fin n, (n : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ (ne_of_gt hnR)]
  have hmem := hconv.sum_mem (t := Finset.univ) (w := fun _ : Fin n => (n : ℝ)⁻¹)
    (z := fun i => Φ (x i))
    (fun _ _ => inv_nonneg.mpr hnR.le) hsum (fun i _ => ⟨x i, rfl⟩)
  rwa [← Finset.smul_sum] at hmem

private lemma empirical_of_integral {D : ℕ} {M : Type}
    {Φ : M → EuclideanSpace ℝ (Fin D)}
    (hC : ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : Ω → M), Integrable (Φ ∘ X) μ → (∫ ω, Φ (X ω) ∂μ) ∈ Set.range Φ)
    {n : ℕ} (hn : 0 < n) (x : Fin n → M) :
    ((n : ℝ)⁻¹ • ∑ i : Fin n, Φ (x i)) ∈ Set.range Φ := by
  let _ : MeasurableSpace (Fin n) := ⊤
  let μ : Measure (Fin n) := ((n : ENNReal)⁻¹) • ∑ i : Fin n, Measure.dirac i
  have hn0 : (n : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  have hntop : (n : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top n
  have _ : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, Measure.smul_apply, smul_eq_mul, Measure.coe_finsetSum, Finset.sum_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      ENNReal.inv_mul_cancel hn0 hntop]
  have hint_sum : Integrable (Φ ∘ x) (∑ i : Fin n, Measure.dirac i) := by
    refine integrable_finsetSum_measure.mpr fun i _ => integrable_dirac (by simp)
  have hint : Integrable (Φ ∘ x) μ :=
    hint_sum.smul_measure (ENNReal.inv_ne_top.mpr hn0)
  have hint_eq : ∫ i : Fin n, Φ (x i) ∂μ = (n : ℝ)⁻¹ • ∑ i : Fin n, Φ (x i) := by
    dsimp only [μ]
    rw [integral_smul_measure,
      integral_finsetSum_measure (fun i _ => integrable_dirac (by simp))]
    simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast]
    congr 1
    refine Finset.sum_congr rfl fun i _ => integral_dirac _ _
  rw [← hint_eq]
  exact hC (Fin n) μ x hint

private lemma convex_of_empirical {D : ℕ} {M : Type}
    {Φ : M → EuclideanSpace ℝ (Fin D)} (hclosed : IsClosed (Set.range Φ))
    (hB : ∀ (n : ℕ), 0 < n → ∀ x : Fin n → M,
      ((n : ℝ)⁻¹ • ∑ i : Fin n, Φ (x i)) ∈ Set.range Φ) :
    Convex ℝ (Set.range Φ) := by
  rintro _ ⟨x₀, rfl⟩ _ ⟨y₀, rfl⟩ s t hs ht hst
  let z : ℕ → EuclideanSpace ℝ (Fin D) := fun m =>
    let N : ℕ := m + 1
    let k : ℕ := Nat.floor (t * (N : ℝ))
    (N : ℝ)⁻¹ • ∑ i : Fin N, Φ (if i.1 < k then y₀ else x₀)
  have hz_mem : ∀ m : ℕ, z m ∈ Set.range Φ := fun m =>
    hB (m + 1) (Nat.succ_pos m) fun i => if i.1 < Nat.floor (t * ((m + 1 : ℕ) : ℝ)) then y₀ else x₀
  have hz_eq : ∀ m : ℕ,
      let N : ℕ := m + 1
      let k : ℕ := Nat.floor (t * (N : ℝ))
      z m = (1 - (k : ℝ) / (N : ℝ)) • Φ x₀ + ((k : ℝ) / (N : ℝ)) • Φ y₀ := by
    intro m N k
    have ht1 : t ≤ 1 := by linarith
    have hk_le : k ≤ N := by
      refine Nat.floor_le_of_le ?_
      have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      nlinarith
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hcard_lt : (Finset.univ.filter fun i : Fin N => i.1 < k).card = k := by
      let e : {i : Fin N // i.1 < k} ≃ Fin k :=
        { toFun := fun i => ⟨i.1.1, i.2⟩
          invFun := fun j => ⟨⟨j.1, lt_of_lt_of_le j.2 hk_le⟩, j.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← Fintype.card_coe]
      have h1 : Fintype.card (Finset.univ.filter fun i : Fin N => i.1 < k) =
          Fintype.card {i : Fin N // i.1 < k} :=
        Fintype.card_congr
          { toFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
            invFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [h1, Fintype.card_congr e, Fintype.card_fin]
    have hcard_ge : (Finset.univ.filter fun i : Fin N => ¬ i.1 < k).card = N - k := by
      have hdisj : Disjoint (Finset.univ.filter fun i : Fin N => i.1 < k)
          (Finset.univ.filter fun i : Fin N => ¬ i.1 < k) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      have hunion : (Finset.univ.filter fun i : Fin N => i.1 < k) ∪
          (Finset.univ.filter fun i : Fin N => ¬ i.1 < k) = Finset.univ :=
        Finset.filter_union_filter_not_eq (fun i : Fin N => i.1 < k) Finset.univ
      have hsum : (Finset.univ.filter fun i : Fin N => i.1 < k).card +
          (Finset.univ.filter fun i : Fin N => ¬ i.1 < k).card = N := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
      omega
    have hsum_split : ∑ i : Fin N, Φ (if i.1 < k then y₀ else x₀) =
        (k : ℝ) • Φ y₀ + ((N - k : ℕ) : ℝ) • Φ x₀ := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N => i.1 < k)]
      have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.1 < k),
          Φ (if i.1 < k then y₀ else x₀) = (k : ℝ) • Φ y₀ := by
        have hcongr : ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.1 < k),
            Φ (if i.1 < k then y₀ else x₀) =
            ∑ _i ∈ Finset.univ.filter (fun i : Fin N => i.1 < k), Φ y₀ :=
          Finset.sum_congr rfl fun i hi => by rw [if_pos (Finset.mem_filter.mp hi).2]
        rw [hcongr, Finset.sum_const, hcard_lt, ← Nat.cast_smul_eq_nsmul ℝ]
      have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin N => ¬ i.1 < k),
          Φ (if i.1 < k then y₀ else x₀) = ((N - k : ℕ) : ℝ) • Φ x₀ := by
        have hcongr : ∑ i ∈ Finset.univ.filter (fun i : Fin N => ¬ i.1 < k),
            Φ (if i.1 < k then y₀ else x₀) =
            ∑ _i ∈ Finset.univ.filter (fun i : Fin N => ¬ i.1 < k), Φ x₀ :=
          Finset.sum_congr rfl fun i hi => by rw [if_neg (Finset.mem_filter.mp hi).2]
        rw [hcongr, Finset.sum_const, hcard_ge, ← Nat.cast_smul_eq_nsmul ℝ]
      rw [h1, h2]
    change (N : ℝ)⁻¹ • ∑ i : Fin N, Φ (if i.1 < k then y₀ else x₀) = _
    rw [hsum_split, smul_add, smul_smul, smul_smul, Nat.cast_sub hk_le]
    rw [add_comm]
    congr 1
    · congr 1
      field_simp [hN_ne]
    · congr 1
      ring
  have hrat_tend : Tendsto (fun m : ℕ =>
      (Nat.floor (t * ((m + 1 : ℕ) : ℝ)) : ℝ) / ((m + 1 : ℕ) : ℝ)) atTop (nhds t) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
    refine ⟨M, fun m hm => ?_⟩
    let N : ℕ := m + 1
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    have h1 : (Nat.floor (t * (N : ℝ)) : ℝ) ≤ t * (N : ℝ) :=
      Nat.floor_le (mul_nonneg ht hN_pos.le)
    have h2 : t * (N : ℝ) < (Nat.floor (t * (N : ℝ)) : ℝ) + 1 := Nat.lt_floor_add_one _
    have habs : |(Nat.floor (t * (N : ℝ)) : ℝ) / (N : ℝ) - t| < 1 / (N : ℝ) := by
      rw [abs_lt]
      constructor
      · have : -1 < (Nat.floor (t * (N : ℝ)) : ℝ) - t * (N : ℝ) := by linarith
        have := div_lt_div_of_pos_right this hN_pos
        rw [sub_div, neg_div, mul_div_cancel_right₀ t (ne_of_gt hN_pos)] at this
        linarith
      · have : (Nat.floor (t * (N : ℝ)) : ℝ) - t * (N : ℝ) ≤ 0 := by linarith
        have := div_le_div_of_nonneg_right this hN_pos.le
        rw [sub_div, mul_div_cancel_right₀ t (ne_of_gt hN_pos), zero_div] at this
        linarith [div_pos zero_lt_one hN_pos]
    have hN_ge : ((M : ℝ) + 1) ≤ (N : ℝ) := by
      dsimp only [N]
      exact_mod_cast Nat.succ_le_succ hm
    have hdiv_le : 1 / (N : ℝ) ≤ 1 / ((M : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hN_ge
    rw [Real.dist_eq]
    exact lt_trans habs (lt_of_le_of_lt hdiv_le hM)
  have hz_tend : Tendsto z atTop (nhds (s • Φ x₀ + t • Φ y₀)) := by
    have hs_eq : s = 1 - t := by linarith
    rw [hs_eq]
    have h1 : Tendsto (fun m : ℕ =>
        (1 - (Nat.floor (t * ((m + 1 : ℕ) : ℝ)) : ℝ) / ((m + 1 : ℕ) : ℝ)) • Φ x₀ +
        ((Nat.floor (t * ((m + 1 : ℕ) : ℝ)) : ℝ) / ((m + 1 : ℕ) : ℝ)) • Φ y₀)
        atTop (nhds ((1 - t) • Φ x₀ + t • Φ y₀)) :=
      ((tendsto_const_nhds.sub hrat_tend).smul_const (Φ x₀)).add (hrat_tend.smul_const (Φ y₀))
    exact h1.congr fun m => (hz_eq m).symm
  exact hclosed.mem_of_tendsto hz_tend (Filter.Eventually.of_forall hz_mem)

private lemma sphere_not_convex (d D : ℕ)
    (Φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 → EuclideanSpace ℝ (Fin D))
    (hΦ : Isometry Φ) : ¬ Convex ℝ (Set.range Φ) := by
  intro hconv
  let e0 : EuclideanSpace ℝ (Fin (d + 2)) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  have he0_norm : ‖e0‖ = 1 := by
    simp [e0]
  let x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 := ⟨e0, by simp [he0_norm]⟩
  let y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 := ⟨-e0, by simp [he0_norm]⟩
  have hmid_mem : (1 / 2 : ℝ) • Φ x + (1 / 2 : ℝ) • Φ y ∈ Set.range Φ :=
    hconv ⟨x, rfl⟩ ⟨y, rfl⟩ (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨z, hz⟩ := hmid_mem
  have hdist_xy : dist x y = 2 := by
    change dist e0 (-e0) = 2
    rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ e0, norm_smul, Real.norm_of_nonneg (by norm_num),
      he0_norm, mul_one]
  have hdist_zx : dist z x = 1 := by
    rw [← hΦ.dist_eq z x, hz, dist_eq_norm]
    have hdiff : (1 / 2 : ℝ) • Φ x + (1 / 2 : ℝ) • Φ y - Φ x = (1 / 2 : ℝ) • (Φ y - Φ x) := by
      module
    rw [hdiff, norm_smul, Real.norm_of_nonneg (by norm_num), ← dist_eq_norm, dist_comm,
      hΦ.dist_eq x y, hdist_xy]
    norm_num
  have hdist_zy : dist z y = 1 := by
    rw [← hΦ.dist_eq z y, hz, dist_eq_norm]
    have hdiff : (1 / 2 : ℝ) • Φ x + (1 / 2 : ℝ) • Φ y - Φ y = (1 / 2 : ℝ) • (Φ x - Φ y) := by
      module
    rw [hdiff, norm_smul, Real.norm_of_nonneg (by norm_num), ← dist_eq_norm,
      hΦ.dist_eq x y, hdist_xy]
    norm_num
  have hzn : ‖z.val‖ = 1 := mem_sphere_zero_iff_norm.mp z.prop
  have hsub : ‖z.val - e0‖ = 1 := by
    have : dist z.val e0 = 1 := hdist_zx
    rwa [dist_eq_norm] at this
  have hadd : ‖z.val + e0‖ = 1 := by
    have : dist z.val (-e0) = 1 := hdist_zy
    rwa [dist_eq_norm, sub_neg_eq_add] at this
  have hpar := parallelogram_law_with_norm ℝ z.val e0
  rw [hadd, hsub, hzn, he0_norm] at hpar
  linarith

private lemma part2 :
    (∀ (D : ℕ) (M : Type) (Φ : M → EuclideanSpace ℝ (Fin D)),
        IsClosed (Set.range Φ) →
        (Convex ℝ (Set.range Φ) ↔
          ∀ (n : ℕ), 0 < n → ∀ x : Fin n → M,
            ((n : ℝ)⁻¹ • ∑ i : Fin n, Φ (x i)) ∈ Set.range Φ) ∧
        (Convex ℝ (Set.range Φ) ↔
          ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
            (X : Ω → M), Integrable (Φ ∘ X) μ →
            (∫ ω, Φ (X ω) ∂μ) ∈ Set.range Φ)) ∧
    (∀ (d D : ℕ) (Φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 →
        EuclideanSpace ℝ (Fin D)),
        Isometry Φ → ¬ Convex ℝ (Set.range Φ)) := by
  refine ⟨fun D M Φ hclosed => ⟨?_, ?_⟩, sphere_not_convex⟩
  · exact ⟨fun hconv _ hn x => empirical_mem_of_convex hconv hn x,
      convex_of_empirical hclosed⟩
  · refine ⟨fun hconv Ω _ μ _ X hX =>
        integral_mem_of_isClosed_convex hclosed hconv μ hX fun ω => ⟨X ω, rfl⟩,
      fun hC => convex_of_empirical hclosed fun _ hn x => empirical_of_integral hC hn x⟩

private lemma affine_rigidity {M : Type} [MetricSpace M] {D₁ D₂ : ℕ}
    {Φ₁ : M → EuclideanSpace ℝ (Fin D₁)} {Φ₂ : M → EuclideanSpace ℝ (Fin D₂)}
    (h₁ : Isometry Φ₁) (h₂ : Isometry Φ₂) :
    ∃ (L : EuclideanSpace ℝ (Fin D₁) →L[ℝ] EuclideanSpace ℝ (Fin D₂))
      (b : EuclideanSpace ℝ (Fin D₂)),
      ∀ x : M, Φ₂ x = L (Φ₁ x) + b := by
  by_cases hM : Nonempty M
  · obtain ⟨x₀⟩ := hM
    let u : M → EuclideanSpace ℝ (Fin D₁) := fun x => Φ₁ x - Φ₁ x₀
    let v : M → EuclideanSpace ℝ (Fin D₂) := fun x => Φ₂ x - Φ₂ x₀
    have hnorm_uv : ∀ x : M, ‖v x‖ = ‖u x‖ := fun x => by
      dsimp only [u, v]
      rw [← dist_eq_norm, ← dist_eq_norm, h₂.dist_eq, h₁.dist_eq]
    have hdist_uv : ∀ x y : M, ‖v x - v y‖ = ‖u x - u y‖ := fun x y => by
      have h1 : v x - v y = Φ₂ x - Φ₂ y := by dsimp only [v]; abel
      have h2 : u x - u y = Φ₁ x - Φ₁ y := by dsimp only [u]; abel
      rw [h1, h2, ← dist_eq_norm, ← dist_eq_norm, h₂.dist_eq, h₁.dist_eq]
    have hinner_uv : ∀ x y : M, inner ℝ (v x) (v y) = inner ℝ (u x) (u y) := fun x y => by
      have h1 := norm_sub_sq_real (u x) (u y)
      have h2 := norm_sub_sq_real (v x) (v y)
      rw [hdist_uv x y, hnorm_uv x, hnorm_uv y] at h2
      linarith
    let Ψu : (M →₀ ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin D₁) := Finsupp.linearCombination ℝ u
    let Ψv : (M →₀ ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin D₂) := Finsupp.linearCombination ℝ v
    have hinner_Ψ : ∀ c d : M →₀ ℝ, inner ℝ (Ψu c) (Ψu d) = inner ℝ (Ψv c) (Ψv d) := by
      intro c d
      simp only [Ψu, Ψv, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
        inner_smul_left, inner_smul_right, hinner_uv]
    have hnorm_Ψ : ∀ c : M →₀ ℝ, ‖Ψv c‖ = ‖Ψu c‖ := by
      intro c
      have hsq : ‖Ψv c‖ ^ 2 = ‖Ψu c‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hinner_Ψ]
      nlinarith [norm_nonneg (Ψv c), norm_nonneg (Ψu c)]
    have hker : LinearMap.ker Ψu ≤ LinearMap.ker Ψv := by
      intro c hc
      rw [LinearMap.mem_ker] at hc ⊢
      have := hnorm_Ψ c
      rw [hc, norm_zero] at this
      exact norm_eq_zero.mp this
    let Tsub : LinearMap.range Ψu →ₗ[ℝ] EuclideanSpace ℝ (Fin D₂) :=
      ((LinearMap.ker Ψu).liftQ Ψv hker).comp Ψu.quotKerEquivRange.symm.toLinearMap
    have hTsub : ∀ c : M →₀ ℝ, Tsub ⟨Ψu c, LinearMap.mem_range_self Ψu c⟩ = Ψv c := by
      intro c
      simp only [Tsub, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply]
    let L_lin : EuclideanSpace ℝ (Fin D₁) →ₗ[ℝ] EuclideanSpace ℝ (Fin D₂) :=
      Tsub.comp (LinearMap.range Ψu).orthogonalProjectionOnto.toLinearMap
    let L : EuclideanSpace ℝ (Fin D₁) →L[ℝ] EuclideanSpace ℝ (Fin D₂) :=
      L_lin.toContinuousLinearMap
    refine ⟨L, Φ₂ x₀ - L (Φ₁ x₀), fun x => ?_⟩
    have hux : Ψu (Finsupp.single x 1) = u x := by simp [Ψu]
    have hvx : Ψv (Finsupp.single x 1) = v x := by simp [Ψv]
    have hmem : u x ∈ LinearMap.range Ψu := ⟨Finsupp.single x 1, hux⟩
    have hLu : L (u x) = v x := by
      change Tsub ((LinearMap.range Ψu).orthogonalProjectionOnto (u x)) = v x
      have hproj : (LinearMap.range Ψu).orthogonalProjectionOnto (u x) = ⟨u x, hmem⟩ :=
        Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨u x, hmem⟩
      rw [hproj]
      have hsub : (⟨u x, hmem⟩ : LinearMap.range Ψu) =
          ⟨Ψu (Finsupp.single x 1), LinearMap.mem_range_self Ψu _⟩ := Subtype.ext hux.symm
      rw [hsub, hTsub, hvx]
    have hLsub : L (Φ₁ x) - L (Φ₁ x₀) = v x := by
      rw [← map_sub]
      exact hLu
    calc Φ₂ x = v x + Φ₂ x₀ := by dsimp only [v]; abel
      _ = (L (Φ₁ x) - L (Φ₁ x₀)) + Φ₂ x₀ := by rw [hLsub]
      _ = L (Φ₁ x) + (Φ₂ x₀ - L (Φ₁ x₀)) := by abel
  · rw [not_nonempty_iff] at hM
    exact ⟨0, 0, fun x => isEmptyElim x⟩

private lemma part3 :
    ∀ (M : Type) [MetricSpace M] (D₁ D₂ : ℕ)
      (Φ₁ : M → EuclideanSpace ℝ (Fin D₁)) (Φ₂ : M → EuclideanSpace ℝ (Fin D₂)),
      Isometry Φ₁ → Isometry Φ₂ →
      (∃ (L : EuclideanSpace ℝ (Fin D₁) →L[ℝ] EuclideanSpace ℝ (Fin D₂))
         (b : EuclideanSpace ℝ (Fin D₂)),
        ∀ x : M, Φ₂ x = L (Φ₁ x) + b) ∧
      (∀ (n : ℕ), 0 < n → ∀ (x : Fin n → M) (p₁ p₂ : M),
        Φ₁ p₁ = (n : ℝ)⁻¹ • ∑ i : Fin n, Φ₁ (x i) →
        Φ₂ p₂ = (n : ℝ)⁻¹ • ∑ i : Fin n, Φ₂ (x i) →
        p₁ = p₂) ∧
      (Convex ℝ (Set.range Φ₁) →
        ∀ (n : ℕ), 0 < n → ∀ (x : Fin n → M),
          ∃! p : M,
            Φ₁ p = (n : ℝ)⁻¹ • ∑ i : Fin n, Φ₁ (x i) ∧
            Φ₂ p = (n : ℝ)⁻¹ • ∑ i : Fin n, Φ₂ (x i)) ∧
      (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (X : Ω → M), Integrable (Φ₁ ∘ X) μ →
        ∀ (p₁ p₂ : M),
          Φ₁ p₁ = ∫ ω, Φ₁ (X ω) ∂μ →
          Φ₂ p₂ = ∫ ω, Φ₂ (X ω) ∂μ →
          p₁ = p₂) ∧
      (IsClosed (Set.range Φ₁) → Convex ℝ (Set.range Φ₁) →
        ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
          (X : Ω → M), Integrable (Φ₁ ∘ X) μ →
          ∃! p : M,
            Φ₁ p = ∫ ω, Φ₁ (X ω) ∂μ ∧
            Φ₂ p = ∫ ω, Φ₂ (X ω) ∂μ) := by
  intro M _ D₁ D₂ Φ₁ Φ₂ h₁ h₂
  obtain ⟨L, b, hLb⟩ := affine_rigidity h₁ h₂
  have hdisc_compat : ∀ (n : ℕ) (hn : 0 < n) (x : Fin n → M) (p : M),
      Φ₁ p = (n : ℝ)⁻¹ • ∑ i : Fin n, Φ₁ (x i) →
      Φ₂ p = (n : ℝ)⁻¹ • ∑ i : Fin n, Φ₂ (x i) := by
    intro n hn x p hp
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
    calc Φ₂ p = L (Φ₁ p) + b := hLb p
      _ = L ((n : ℝ)⁻¹ • ∑ i : Fin n, Φ₁ (x i)) + b := by rw [hp]
      _ = (n : ℝ)⁻¹ • (∑ i : Fin n, L (Φ₁ (x i))) + ((n : ℝ)⁻¹ • ∑ _i : Fin n, b) := by
          rw [map_smul, map_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hnR, one_smul]
      _ = (n : ℝ)⁻¹ • ∑ i : Fin n, (L (Φ₁ (x i)) + b) := by
          rw [← smul_add, ← Finset.sum_add_distrib]
      _ = (n : ℝ)⁻¹ • ∑ i : Fin n, Φ₂ (x i) := by
          congr 1
          exact Finset.sum_congr rfl fun i _ => (hLb (x i)).symm
  have hint_compat : ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : Ω → M), Integrable (Φ₁ ∘ X) μ → ∀ p : M,
      Φ₁ p = ∫ ω, Φ₁ (X ω) ∂μ →
      Φ₂ p = ∫ ω, Φ₂ (X ω) ∂μ := by
    intro Ω _ μ _ X hX p hp
    calc Φ₂ p = L (Φ₁ p) + b := hLb p
      _ = L (∫ ω, Φ₁ (X ω) ∂μ) + b := by rw [hp]
      _ = (∫ ω, L (Φ₁ (X ω)) ∂μ) + (∫ _ : Ω, b ∂μ) := by
          have hcomm : L (∫ ω, Φ₁ (X ω) ∂μ) = ∫ ω, L (Φ₁ (X ω)) ∂μ := (L.integral_comp_comm hX).symm
          rw [hcomm, integral_const, probReal_univ, one_smul]
      _ = ∫ ω, (L (Φ₁ (X ω)) + b) ∂μ :=
          (integral_add (L.integrable_comp hX) (integrable_const b)).symm
      _ = ∫ ω, Φ₂ (X ω) ∂μ := integral_congr_ae (Filter.Eventually.of_forall fun ω => (hLb (X ω)).symm)
  refine ⟨⟨L, b, hLb⟩, ?_, ?_, ?_, ?_⟩
  · intro n hn x p₁ p₂ hp₁ hp₂
    apply h₂.injective
    exact (hdisc_compat n hn x p₁ hp₁).trans hp₂.symm
  · intro hconv n hn x
    obtain ⟨p, hp₁⟩ := empirical_mem_of_convex hconv hn x
    refine ⟨p, ⟨hp₁, hdisc_compat n hn x p hp₁⟩, fun p' ⟨hp₁', _⟩ => h₁.injective (hp₁'.trans hp₁.symm)⟩
  · intro Ω _ μ _ X hX p₁ p₂ hp₁ hp₂
    apply h₂.injective
    exact (hint_compat Ω μ X hX p₁ hp₁).trans hp₂.symm
  · intro hclosed hconv Ω _ μ _ X hX
    obtain ⟨p, hp₁⟩ := integral_mem_of_isClosed_convex hclosed hconv μ hX fun ω => ⟨X ω, rfl⟩
    refine ⟨p, ⟨hp₁, hint_compat Ω μ X hX p hp₁⟩, fun p' ⟨hp₁', _⟩ => h₁.injective (hp₁'.trans hp₁.symm)⟩

end OMA.Mo451015C2

theorem OMA.solution : type_of% @OMA.S_mo_451015_c2.main :=
  ⟨OMA.Mo451015C2.part1, OMA.Mo451015C2.part2, OMA.Mo451015C2.part3⟩
