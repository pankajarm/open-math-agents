import OMAStatements.S_mo_23984

open scoped ENNReal BigOperators

namespace OMA.P_mo_23984

open OMA.S_mo_23984

private lemma two_toReal : (2 : ℝ≥0∞).toReal = 2 := by norm_num

private lemma delta_apply {G : Type} [DecidableEq G] (y x : G) :
    (delta y : H G) x = if x = y then 1 else 0 := by
  unfold delta
  by_cases h : x = y
  · subst h; simp [lp.single_apply]
  · simp [lp.single_apply, h]

private lemma norm_sq_eq_tsum {G : Type} (f : H G) :
    ‖f‖ ^ 2 = ∑' x : G, ‖f x‖ ^ 2 := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  rw [lp.norm_eq_tsum_rpow hp f, two_toReal]
  have hnonneg : 0 ≤ ∑' x : G, ‖f x‖ ^ (2 : ℝ) :=
    tsum_nonneg fun x => by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnonneg]
  norm_num

private lemma summable_norm_sq {G : Type} (f : H G) :
    Summable (fun x : G => ‖f x‖ ^ 2) := by
  have h := (lp.memℓp f).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  simpa [two_toReal] using h

private lemma sum_le_norm_sq {G : Type} (f : H G) (R : Finset G) :
    ∑ x ∈ R, ‖f x‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  rw [norm_sq_eq_tsum]
  exact (summable_norm_sq f).sum_le_tsum R (fun _ _ => by positivity)

private lemma coord_eval_continuous {G : Type} (x : G) :
    Continuous (fun f : H G => f x) := by
  have h := (lp.evalCLM ℂ (fun _ : G => ℂ) 2 x).continuous
  exact h

private lemma hasSum_finset_delta {G : Type} (f : H G) :
    HasSum (fun y : G => f y • delta y) f := by
  classical
  rw [HasSum]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hsum := summable_norm_sq f
  have h1 := Metric.tendsto_nhds.mp hsum.hasSum (ε ^ 2) (by positivity)
  filter_upwards [h1] with S hS
  rw [dist_eq_norm]
  have hdiff : ‖(∑ y ∈ S, f y • delta y) - f‖ ^ 2 < ε ^ 2 := by
    rw [norm_sq_eq_tsum]
    have hpt : ∀ x : G, ‖((∑ y ∈ S, f y • delta y) - f) x‖ ^ 2 =
        if x ∈ S then 0 else ‖f x‖ ^ 2 := by
      intro x
      have heval : (∑ y ∈ S, f y • delta y) x = if x ∈ S then f x else 0 := by
        have : ∀ T : Finset G, (∑ y ∈ T, f y • delta y : H G) x = ∑ y ∈ T, f y * (delta y : H G) x := by
          intro T
          induction T using Finset.cons_induction with
          | empty => simp
          | cons a T ha ih =>
            rw [Finset.sum_cons, Finset.sum_cons]
            change (f a • delta a) x + (∑ y ∈ T, f y • delta y : H G) x = _
            rw [ih]
            simp
        rw [this S]
        simp_rw [delta_apply]
        simp
      change ‖(∑ y ∈ S, f y • delta y) x - f x‖ ^ 2 = _
      rw [heval]
      split_ifs <;> simp
    simp_rw [hpt]
    have hsplit : (∑' x : G, if x ∈ S then (0 : ℝ) else ‖f x‖ ^ 2) =
        (∑' x : G, ‖f x‖ ^ 2) - ∑ x ∈ S, ‖f x‖ ^ 2 := by
      have hadd : (∑' x : G, if x ∈ S then (0 : ℝ) else ‖f x‖ ^ 2) + ∑ x ∈ S, ‖f x‖ ^ 2 =
          ∑' x : G, ‖f x‖ ^ 2 := by
        have hfin : ∑ x ∈ S, ‖f x‖ ^ 2 = ∑' x : G, if x ∈ S then ‖f x‖ ^ 2 else 0 := by
          rw [tsum_eq_sum (s := S) (fun x hx => by simp [hx])]
          apply Finset.sum_congr rfl
          intro x hx
          simp [hx]
        rw [hfin, ← Summable.tsum_add]
        · congr 1; ext x; split_ifs <;> simp
        · exact hsum.of_nonneg_of_le (fun x => by split_ifs <;> positivity)
            (fun x => by split_ifs <;> [exact sq_nonneg _; exact le_rfl])
        · exact summable_of_ne_finset_zero (s := S) (fun x hx => by simp [hx])
      linarith
    rw [hsplit]
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hsum.sum_le_tsum S (fun _ _ => by positivity)))] at hS
    linarith
  nlinarith [norm_nonneg ((∑ y ∈ S, f y • delta y) - f)]

private lemma apply_eq_tsum {G : Type} (T : Operator G) (f : H G) (x : G) :
    HasSum (fun y : G => f y * T (delta y) x) (T f x) := by
  have h1 : HasSum (fun y : G => T (f y • delta y)) (T f) :=
    (hasSum_finset_delta f).map T.toLinearMap.toAddMonoidHom T.continuous
  have h2 := h1.map (lp.evalCLM ℂ (fun _ : G => ℂ) 2 x).toLinearMap.toAddMonoidHom
    (lp.evalCLM ℂ (fun _ : G => ℂ) 2 x).continuous
  change HasSum (fun y : G => (lp.evalCLM ℂ (fun _ : G => ℂ) 2 x) (T (f y • delta y)))
    ((lp.evalCLM ℂ (fun _ : G => ℂ) 2 x) (T f)) at h2
  simp only [map_smul, smul_eq_mul] at h2
  exact h2

private lemma op_ext_delta {G : Type} {T₁ T₂ : Operator G}
    (h : ∀ y : G, T₁ (delta y) = T₂ (delta y)) : T₁ = T₂ := by
  ext f x
  have h1 := apply_eq_tsum T₁ f x
  have h2 := apply_eq_tsum T₂ f x
  simp_rw [h] at h1
  exact h1.unique h2

private noncomputable def rightRegular {G : Type} [Group G] (g : G) : Operator G :=
  reindex (Equiv.mulRight g)

private lemma leftRegular_comm_rightRegular {G : Type} [Group G] (g h : G) :
    leftRegular g * rightRegular h = rightRegular h * leftRegular g := by
  ext f x
  change f (g⁻¹ * x * h) = f (g⁻¹ * (x * h))
  rw [mul_assoc]

private lemma rightRegular_mem_centralizer {G : Type} [Group G] (h : G) :
    rightRegular h ∈ Set.centralizer (Set.range (leftRegular (G := G))) := by
  rintro _ ⟨g, rfl⟩
  exact leftRegular_comm_rightRegular g h

private lemma rightRegular_delta {G : Type} [Group G] (y : G) :
    rightRegular y⁻¹ (delta (1 : G)) = delta y := by
  classical
  ext x
  change (delta (1 : G)) (x * y⁻¹) = (delta y) x
  rw [delta_apply, delta_apply]
  by_cases h : x = y
  · subst h; simp
  · have hne : x * y⁻¹ ≠ 1 := fun h1 => h (mul_inv_eq_one.mp h1)
    simp [h, hne]

private lemma leftRegular_delta {G : Type} [Group G] (y : G) :
    leftRegular y (delta (1 : G)) = delta y := by
  classical
  ext x
  change (delta (1 : G)) (y⁻¹ * x) = (delta y) x
  rw [delta_apply, delta_apply]
  by_cases h : x = y
  · subst h; simp
  · have hne : y⁻¹ * x ≠ 1 := fun h1 => h (inv_mul_eq_one.mp h1).symm
    simp [h, hne]

private lemma hasSum_congr_unique {G : Type} {f g : G → ℂ} {a b : ℂ}
    (hf : HasSum f a) (hg : HasSum g b) (h : f = g) : a = b := by
  subst h; exact hf.unique hg

private lemma mem_groupVN_iff {G : Type} [Group G] (T : Operator G) :
    T ∈ groupVN G ↔ ∀ x y : G, T (delta y) x = T (delta 1) (x * y⁻¹) := by
  constructor
  · intro hT x y
    have hcomm : rightRegular y⁻¹ * T = T * rightRegular y⁻¹ :=
      hT (rightRegular y⁻¹) (rightRegular_mem_centralizer y⁻¹)
    have happ := congrArg (fun op : Operator G => op (delta 1) x) hcomm
    change (rightRegular y⁻¹ (T (delta 1))) x = T (rightRegular y⁻¹ (delta 1)) x at happ
    rw [rightRegular_delta] at happ
    exact happ.symm
  · intro hT S hS
    apply op_ext_delta
    intro y
    ext x
    have hS_comm : ∀ g : G, leftRegular g * S = S * leftRegular g :=
      fun g => hS (leftRegular g) ⟨g, rfl⟩
    have hS_delta : ∀ z w : G, S (delta z) w = S (delta 1) (z⁻¹ * w) := by
      intro z w
      have happ := congrArg (fun op : Operator G => op (delta 1) w) (hS_comm z)
      change (leftRegular z (S (delta 1))) w = S (leftRegular z (delta 1)) w at happ
      rw [leftRegular_delta] at happ
      exact happ.symm
    have hST : HasSum (fun w : G => T (delta y) w * S (delta w) x) (S (T (delta y)) x) :=
      apply_eq_tsum S (T (delta y)) x
    have hTS : HasSum (fun z : G => S (delta y) z * T (delta z) x) (T (S (delta y)) x) :=
      apply_eq_tsum T (S (delta y)) x
    let e : G ≃ G :=
      { toFun := fun z => x * z⁻¹ * y
        invFun := fun w => y * w⁻¹ * x
        left_inv := fun z => by group
        right_inv := fun w => by group }
    have hST' : HasSum ((fun w : G => T (delta y) w * S (delta w) x) ∘ e) (S (T (delta y)) x) :=
      e.hasSum_iff.mpr hST
    have hterm : ∀ z : G, ((fun w : G => T (delta y) w * S (delta w) x) ∘ e) z =
        S (delta y) z * T (delta z) x := by
      intro z
      dsimp only [Function.comp_apply]
      rw [hT (e z) y, hS_delta (e z) x, hS_delta y z, hT x z]
      have h1 : e z * y⁻¹ = x * z⁻¹ := by dsimp [e]; group
      have h2 : (e z)⁻¹ * x = y⁻¹ * z := by dsimp [e]; group
      rw [h1, h2, mul_comm]
    have hfun : ((fun w : G => T (delta y) w * S (delta w) x) ∘ e) =
        fun z : G => S (delta y) z * T (delta z) x := funext hterm
    change S (T (delta y)) x = T (S (delta y)) x
    exact hasSum_congr_unique hST' hTS hfun

private lemma finiteBound_iff {G : Type} [Group G] (a : G → ℂ) (C : ℝ) (hC : 0 ≤ C) :
    finiteBound a C ↔
      ∃! T : Operator G,
        T ∈ groupVN G ∧ ‖T‖ ≤ C ∧ ∀ x y : G, T (delta y) x = a (x * y⁻¹) := by
  classical
  constructor
  · intro hfb
    -- Define T₀ on finitely supported functions G →₀ ℂ
    have hT0_mem : ∀ f : G →₀ ℂ,
        Memℓp (fun x : G => ∑ y ∈ f.support, f y * a (x * y⁻¹)) 2 := by
      intro f
      apply memℓp_gen
      rw [two_toReal]
      have hbdd : ∀ R : Finset G,
          ∑ x ∈ R, ‖∑ y ∈ f.support, f y * a (x * y⁻¹)‖ ^ (2 : ℝ) ≤
            C ^ 2 * ∑ y ∈ f.support, ‖f y‖ ^ 2 := by
        intro R
        simpa using hfb R f.support f
      exact summable_of_sum_le (fun _ => by positivity) hbdd
    let emb : (G →₀ ℂ) →ₗ[ℂ] H G :=
      { toFun := fun f => ∑ y ∈ f.support, f y • delta y
        map_add' := fun f g => by
          ext x
          have heval : ∀ h : G →₀ ℂ, (∑ y ∈ h.support, h y • delta y : H G) x = h x := by
            intro h
            have : ∀ T : Finset G, (∑ y ∈ T, h y • delta y : H G) x = ∑ y ∈ T, h y * (delta y : H G) x := by
              intro T
              induction T using Finset.cons_induction with
              | empty => simp
              | cons z T hz ih =>
                rw [Finset.sum_cons, Finset.sum_cons]
                change (h z • delta z) x + (∑ y ∈ T, h y • delta y : H G) x = _
                rw [ih]; simp
            rw [this]
            simp_rw [delta_apply]
            by_cases hx : x ∈ h.support
            · simp [hx]
            · simp [hx, Finsupp.notMem_support_iff.mp hx]
          change (∑ y ∈ (f + g).support, (f + g) y • delta y : H G) x =
            (∑ y ∈ f.support, f y • delta y : H G) x + (∑ y ∈ g.support, g y • delta y : H G) x
          rw [heval, heval, heval, Finsupp.add_apply]
        map_smul' := fun c f => by
          ext x
          have heval : ∀ h : G →₀ ℂ, (∑ y ∈ h.support, h y • delta y : H G) x = h x := by
            intro h
            have : ∀ T : Finset G, (∑ y ∈ T, h y • delta y : H G) x = ∑ y ∈ T, h y * (delta y : H G) x := by
              intro T
              induction T using Finset.cons_induction with
              | empty => simp
              | cons z T hz ih =>
                rw [Finset.sum_cons, Finset.sum_cons]
                change (h z • delta z) x + (∑ y ∈ T, h y • delta y : H G) x = _
                rw [ih]; simp
            rw [this]
            simp_rw [delta_apply]
            by_cases hx : x ∈ h.support
            · simp [hx]
            · simp [hx, Finsupp.notMem_support_iff.mp hx]
          change (∑ y ∈ (c • f).support, (c • f) y • delta y : H G) x =
            c * (∑ y ∈ f.support, f y • delta y : H G) x
          rw [heval, heval, Finsupp.smul_apply, smul_eq_mul] }
    -- Actually, define T directly on H G via the limit of T₀ on finite truncations, OR via Submodule.extend!
    -- Even simpler: use LinearMap.range emb as a dense subspace and ContinuousLinearMap.extend!
    have hemb_apply : ∀ (f : G →₀ ℂ) (x : G), emb f x = f x := by
      intro f x
      dsimp [emb]
      have : ∀ T : Finset G, (∑ y ∈ T, f y • delta y : H G) x = ∑ y ∈ T, f y * (delta y : H G) x := by
        intro T
        induction T using Finset.cons_induction with
        | empty => simp
        | cons z T hz ih =>
          rw [Finset.sum_cons, Finset.sum_cons]
          change (f z • delta z) x + (∑ y ∈ T, f y • delta y : H G) x = _
          rw [ih]; simp
      rw [this]
      simp_rw [delta_apply]
      by_cases hx : x ∈ f.support
      · simp [hx]
      · simp [hx, Finsupp.notMem_support_iff.mp hx]
    have hemb_norm_sq : ∀ f : G →₀ ℂ, ‖emb f‖ ^ 2 = ∑ y ∈ f.support, ‖f y‖ ^ 2 := by
      intro f
      rw [norm_sq_eq_tsum]
      simp_rw [hemb_apply]
      rw [tsum_eq_sum]
      intro y hy
      simp [Finsupp.notMem_support_iff.mp hy]
    have hemb_inj : Function.Injective emb := by
      intro f g h
      ext x
      rw [← hemb_apply f x, ← hemb_apply g x, h]
    let T0 : (G →₀ ℂ) →ₗ[ℂ] H G :=
      { toFun := fun f => ⟨fun x => ∑ y ∈ f.support, f y * a (x * y⁻¹), hT0_mem f⟩
        map_add' := fun f g => by
          ext x
          change (∑ y ∈ (f + g).support, (f + g) y * a (x * y⁻¹)) =
            (∑ y ∈ f.support, f y * a (x * y⁻¹)) + (∑ y ∈ g.support, g y * a (x * y⁻¹))
          let S := f.support ∪ g.support
          have h1 : ∑ y ∈ (f + g).support, (f + g) y * a (x * y⁻¹) =
              ∑ y ∈ S, (f + g) y * a (x * y⁻¹) := by
            apply Finset.sum_subset Finsupp.support_add
            intro y _ hy; simp [Finsupp.notMem_support_iff.mp hy]
          have h2 : ∑ y ∈ f.support, f y * a (x * y⁻¹) = ∑ y ∈ S, f y * a (x * y⁻¹) := by
            apply Finset.sum_subset Finset.subset_union_left
            intro y _ hy; simp [Finsupp.notMem_support_iff.mp hy]
          have h3 : ∑ y ∈ g.support, g y * a (x * y⁻¹) = ∑ y ∈ S, g y * a (x * y⁻¹) := by
            apply Finset.sum_subset Finset.subset_union_right
            intro y _ hy; simp [Finsupp.notMem_support_iff.mp hy]
          rw [h1, h2, h3, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro y _; simp [add_mul]
        map_smul' := fun c f => by
          ext x
          change (∑ y ∈ (c • f).support, (c • f) y * a (x * y⁻¹)) =
            c * (∑ y ∈ f.support, f y * a (x * y⁻¹))
          have h1 : ∑ y ∈ (c • f).support, (c • f) y * a (x * y⁻¹) =
              ∑ y ∈ f.support, (c • f) y * a (x * y⁻¹) := by
            apply Finset.sum_subset Finsupp.support_smul
            intro y _ hy; simp [Finsupp.notMem_support_iff.mp hy]
          rw [h1, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro y _; simp [mul_assoc] }
    have hT0_bound : ∀ f : G →₀ ℂ, ‖T0 f‖ ≤ C * ‖emb f‖ := by
      intro f
      have hsq : ‖T0 f‖ ^ 2 ≤ (C * ‖emb f‖) ^ 2 := by
        rw [norm_sq_eq_tsum, mul_pow, hemb_norm_sq]
        exact (summable_norm_sq (T0 f)).tsum_le_of_sum_le fun R => hfb R f.support f
      nlinarith [norm_nonneg (T0 f), mul_nonneg hC (norm_nonneg (emb f))]
    let e_range : (G →₀ ℂ) ≃ₗ[ℂ] LinearMap.range emb :=
      LinearEquiv.ofInjective emb hemb_inj
    let T_sub : LinearMap.range emb →L[ℂ] H G :=
      LinearMap.mkContinuous (T0.comp e_range.symm.toLinearMap) C (by
        intro ⟨v, hv⟩
        rcases hv with ⟨f, rfl⟩
        have h1 : e_range.symm ⟨emb f, ⟨f, rfl⟩⟩ = f := e_range.symm_apply_apply f
        change ‖T0 (e_range.symm ⟨emb f, ⟨f, rfl⟩⟩)‖ ≤ C * ‖emb f‖
        rw [h1]
        exact hT0_bound f)
    have hdense : DenseRange (LinearMap.range emb).subtypeL := by
      rw [DenseRange, dense_iff_closure_eq, Set.eq_univ_iff_forall]
      intro f
      rw [Metric.mem_closure_iff]
      intro ε hε
      have hsum := Metric.tendsto_nhds.mp (hasSum_finset_delta f) ε hε
      rcases hsum.exists with ⟨S, hS⟩
      let g : G →₀ ℂ := ∑ y ∈ S, Finsupp.single y (f y)
      have hg : emb g = ∑ y ∈ S, f y • delta y := by
        ext x
        rw [hemb_apply]
        have : ∀ T : Finset G, (∑ y ∈ T, f y • delta y : H G) x = ∑ y ∈ T, f y * (delta y : H G) x := by
          intro T
          induction T using Finset.cons_induction with
          | empty => simp
          | cons z T hz ih =>
            rw [Finset.sum_cons, Finset.sum_cons]
            change (f z • delta z) x + (∑ y ∈ T, f y • delta y : H G) x = _
            rw [ih]; simp
        rw [this]
        simp_rw [delta_apply]
        simp [g, Finsupp.finset_sum_apply, Finsupp.single_apply]
      refine ⟨emb g, ⟨⟨emb g, ⟨g, rfl⟩⟩, rfl⟩, ?_⟩
      rw [hg, dist_comm]
      exact hS
    have hui : IsUniformInducing (LinearMap.range emb).subtypeL :=
      Isometry.isUniformInducing isometry_subtype_coe
    let T : Operator G := T_sub.extend (LinearMap.range emb).subtypeL
    have hT_ext : ∀ f : G →₀ ℂ, T (emb f) = T0 f := by
      intro f
      have h1 := ContinuousLinearMap.extend_eq T_sub hdense hui (e_range f)
      change T (emb f) = T0 (e_range.symm (e_range f)) at h1
      rw [e_range.symm_apply_apply f] at h1
      exact h1
    have hT_delta : ∀ x y : G, T (delta y) x = a (x * y⁻¹) := by
      intro x y
      have h1 : emb (Finsupp.single y 1) = delta y := by
        ext z
        rw [hemb_apply, delta_apply, Finsupp.single_apply]
        by_cases h : z = y <;> simp [h, Ne.symm]
      rw [← h1, hT_ext]
      change (∑ z ∈ (Finsupp.single y (1 : ℂ)).support, (Finsupp.single y (1 : ℂ)) z * a (x * z⁻¹)) =
        a (x * y⁻¹)
      simp
    have hT_vn : T ∈ groupVN G := by
      rw [mem_groupVN_iff]
      intro x y
      rw [hT_delta, hT_delta, inv_one, mul_one]
    have hT_norm : ‖T‖ ≤ C := by
      apply ContinuousLinearMap.opNorm_le_bound _ hC
      intro f
      have hcl : ∀ ε > 0, ‖T f‖ ≤ C * ‖f‖ + ε := by
        intro ε hε
        have hcont : Continuous (fun v : H G => ‖T v‖ - C * ‖v‖) :=
          (T.continuous.norm).sub (continuous_const.mul continuous_norm)
        have hdense_mem := Metric.mem_closure_iff.mp (by
          rw [hdense.closure_eq]; exact Set.mem_univ f)
        have hne : ∀ v ∈ Set.range (LinearMap.range emb).subtypeL, ‖T v‖ - C * ‖v‖ ≤ 0 := by
          rintro _ ⟨⟨_, ⟨g, rfl⟩⟩, rfl⟩
          change ‖T (emb g)‖ - C * ‖emb g‖ ≤ 0
          rw [hT_ext]
          linarith [hT0_bound g]
        have hle0 : ‖T f‖ - C * ‖f‖ ≤ 0 := by
          have hclosed : IsClosed {v : H G | ‖T v‖ - C * ‖v‖ ≤ 0} :=
            isClosed_le hcont continuous_const
          have hsub : Set.range (LinearMap.range emb).subtypeL ⊆ {v : H G | ‖T v‖ - C * ‖v‖ ≤ 0} :=
            hne
          have hcl_sub := closure_minimal hsub hclosed
          rw [hdense.closure_eq] at hcl_sub
          exact hcl_sub (Set.mem_univ f)
        linarith
      by_contra hlt
      push_neg at hlt
      linarith [hcl ((‖T f‖ - C * ‖f‖) / 2) (by linarith)]
    refine ⟨T, ⟨hT_vn, hT_norm, hT_delta⟩, ?_⟩
    rintro T' ⟨_, _, hT'_delta⟩
    apply op_ext_delta
    intro y
    ext x
    rw [hT'_delta, hT_delta]
  · rintro ⟨T, ⟨_, hTnorm, hTdelta⟩, _⟩ R S c
    let f : H G := ∑ y ∈ S, c y • delta y
    have hf_eval : ∀ x : G, f x = if x ∈ S then c x else 0 := by
      intro x
      dsimp [f]
      have : ∀ U : Finset G, (∑ y ∈ U, c y • delta y : H G) x = ∑ y ∈ U, c y * (delta y : H G) x := by
        intro U
        induction U using Finset.cons_induction with
        | empty => simp
        | cons z U hz ih =>
          rw [Finset.sum_cons, Finset.sum_cons]
          change (c z • delta z) x + (∑ y ∈ U, c y • delta y : H G) x = _
          rw [ih]; simp
      rw [this]
      simp_rw [delta_apply]
      simp
    have hf_norm : ‖f‖ ^ 2 = ∑ y ∈ S, ‖c y‖ ^ 2 := by
      rw [norm_sq_eq_tsum]
      simp_rw [hf_eval]
      rw [tsum_eq_sum (s := S)]
      · apply Finset.sum_congr rfl; intro y hy; simp [hy]
      · intro y hy; simp [hy]
    have hTf_eval : ∀ x : G, T f x = ∑ y ∈ S, c y * a (x * y⁻¹) := by
      intro x
      dsimp [f]
      rw [map_sum]
      have : ∀ U : Finset G, (∑ y ∈ U, T (c y • delta y) : H G) x =
          ∑ y ∈ U, c y * T (delta y) x := by
        intro U
        induction U using Finset.cons_induction with
        | empty => simp
        | cons z U hz ih =>
          rw [Finset.sum_cons, Finset.sum_cons]
          change (T (c z • delta z)) x + (∑ y ∈ U, T (c y • delta y) : H G) x = _
          rw [ih, map_smul]; simp
      rw [this]
      simp_rw [hTdelta]
    calc
      ∑ x ∈ R, ‖∑ y ∈ S, c y * a (x * y⁻¹)‖ ^ 2
          = ∑ x ∈ R, ‖T f x‖ ^ 2 := by simp_rw [hTf_eval]
      _ ≤ ‖T f‖ ^ 2 := sum_le_norm_sq (T f) R
      _ ≤ (‖T‖ * ‖f‖) ^ 2 := by
        have := T.le_opNorm f
        nlinarith [norm_nonneg (T f), mul_nonneg (norm_nonneg T) (norm_nonneg f)]
      _ ≤ (C * ‖f‖) ^ 2 := by
        gcongr
      _ = C ^ 2 * ∑ y ∈ S, ‖c y‖ ^ 2 := by rw [mul_pow, hf_norm]

end OMA.P_mo_23984

theorem OMA.solution : type_of% @OMA.S_mo_23984.main := by
  intro G _
  exact ⟨OMA.P_mo_23984.mem_groupVN_iff, OMA.P_mo_23984.finiteBound_iff⟩
