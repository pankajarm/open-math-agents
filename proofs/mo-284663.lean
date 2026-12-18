import OMAStatements.S_mo_284663

open Set Metric ContinuousMap
open scoped Manifold ContDiff Cardinal

open OMA.S_mo_284663

private instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨by rw [finrank_euclideanSpace_fin]⟩

private lemma compactConnectedPair_of {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [CompactSpace M] [ConnectedSpace M]
    (hnt : ∃ x y : M, x ≠ y) :
    CompactConnectedPair n M := by
  refine ⟨inferInstance, inferInstance, inferInstance, hnt,
    contMDiff_snd, contMDiff_fst,
    contMDiff_id.prodMk contMDiff_id,
    contMDiff_snd.prodMk contMDiff_fst,
    contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd)⟩

private def north : SphereTwo :=
  ⟨WithLp.equiv 2 (Fin 3 → ℝ) |>.symm ![0, 0, 1], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three]⟩

private def south : SphereTwo :=
  ⟨WithLp.equiv 2 (Fin 3 → ℝ) |>.symm ![0, 0, -1], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three]⟩

private lemma north_ne_south : north ≠ south := by
  intro h
  have h2 := congrArg (fun p : SphereTwo => (p.val : EuclideanSpace ℝ (Fin 3)) 2) h
  simp [north, south] at h2
  linarith

private lemma circle_pair_intersection : PairGraphIntersection 1 Circle 0 := by
  let f : C(Circle, Circle) := ⟨fun z => -z, continuous_neg⟩
  refine ⟨f, ∅, ?_, ?_, ?_, by simp, by simp⟩
  · -- ContMDiff of z ↦ -z on Circle (as multiplication by -1)
    have hmul : (fun z : Circle => -z) = fun z => (-1 : Circle) * z := by
      ext z; simp
    rw [show (f : Circle → Circle) = fun z => (-1 : Circle) * z from hmul]
    exact contMDiff_const.mul contMDiff_id
  · -- Homotopic to id via t ↦ Circle.exp (t * π) * z
    refine ⟨{
      toFun := fun p => Circle.exp ((p.1 : ℝ) * Real.pi) * p.2
      continuous_toFun := by fun_prop
      map_zero_left := fun z => by simp [Circle.exp_zero]
      map_one_left := fun z => by
        have hexp : Circle.exp Real.pi = (-1 : Circle) := by
          apply Subtype.ext
          simp [Circle.coe_exp, Complex.exp_pi_mul_I]
        simp [hexp, f] }⟩
  · intro x
    simp only [Finset.notMem_empty, false_iff, f, ContinuousMap.coe_mk]
    intro h
    have h1 : (-(x : ℂ)) = (x : ℂ) := congrArg Subtype.val h
    have hx0 : (x : ℂ) = 0 := by
      have : (2 : ℂ) * (x : ℂ) = 0 := by linear_combination -h1
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    have hnorm : ‖(x : ℂ)‖ = 1 := Circle.norm_coe x
    rw [hx0, norm_zero] at hnorm
    norm_num at hnorm

private lemma card_sphereTwo_eq_card_circle : Nonempty (SphereTwo ≃ Circle) := by
  rw [← Cardinal.eq]
  have hS_le : #SphereTwo ≤ #ℝ := by
    calc #SphereTwo ≤ #(EuclideanSpace ℝ (Fin 3)) := Cardinal.mk_subtype_le _
      _ = #(Fin 3 → ℝ) := Cardinal.mk_congr (WithLp.equiv 2 (Fin 3 → ℝ))
      _ = #ℝ ^ (3 : Cardinal) := by simp
      _ = #ℝ := by
          rw [Cardinal.mk_real]
          exact Cardinal.power_nat_eq Cardinal.aleph0_le_continuum (by norm_num)
  have hC_le : #Circle ≤ #ℝ := by
    calc #Circle ≤ #ℂ := Cardinal.mk_subtype_le _
      _ = #ℝ := Cardinal.mk_complex.trans Cardinal.mk_real.symm
  have hR_le_C : #ℝ ≤ #Circle := by
    have hinj : Function.Injective (fun t : Set.Ioo (0 : ℝ) 1 => Circle.exp (t.val * Real.pi)) := by
      intro a b h
      have h1 : Complex.exp ((a.val * Real.pi : ℝ) * Complex.I) =
          Complex.exp ((b.val * Real.pi : ℝ) * Complex.I) := congrArg Subtype.val h
      rw [Complex.exp_eq_exp_iff_exists_int] at h1
      obtain ⟨k, hk⟩ := h1
      have hre : a.val * Real.pi = b.val * Real.pi + k * (2 * Real.pi) := by
        have := congrArg Complex.im hk
        simp at this
        linarith
      have hk0 : k = 0 := by
        have hlt1 : (a.val - b.val) < 1 := by linarith [a.property.1, a.property.2, b.property.1, b.property.2]
        have hlt2 : -1 < (a.val - b.val) := by linarith [a.property.1, a.property.2, b.property.1, b.property.2]
        have hpi : 0 < Real.pi := Real.pi_pos
        have hk_eq : (k : ℝ) * 2 = a.val - b.val := by
          nlinarith
        have hkl : (-1 : ℝ) < (k : ℝ) * 2 := by linarith
        have hku : (k : ℝ) * 2 < 1 := by linarith
        have hk_lt : (k : ℤ) < 1 := by
          by_contra hge
          have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (not_lt.mp hge)
          linarith
        have hk_gt : (-1 : ℤ) < (k : ℤ) := by
          by_contra hle
          have : (k : ℝ) ≤ -1 := by exact_mod_cast (not_lt.mp hle)
          linarith
        omega
      subst hk0
      simp only [Int.cast_zero, zero_mul, add_zero] at hre
      have : a.val = b.val := mul_right_cancel₀ (ne_of_gt Real.pi_pos) hre
      exact Subtype.ext this
    calc #ℝ = 𝔠 := Cardinal.mk_real
      _ = #(Set.Ioo (0 : ℝ) 1) := (Cardinal.mk_Ioo_real (by norm_num : (0 : ℝ) < 1)).symm
      _ ≤ #Circle := Cardinal.mk_le_of_injective hinj
  have hC_le_S : #Circle ≤ #SphereTwo := by
    let emb : Circle → SphereTwo := fun z =>
      ⟨(WithLp.equiv 2 (Fin 3 → ℝ)).symm ![(z : ℂ).re, (z : ℂ).im, 0], by
        rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
        have h1 : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
          have hn : ‖(z : ℂ)‖ ^ 2 = 1 := by rw [Circle.norm_coe]; norm_num
          rw [Complex.sq_norm, Complex.normSq_apply] at hn
          nlinarith
        have hsum : ∑ i : Fin 3, ‖((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![(z : ℂ).re, (z : ℂ).im, 0]) i‖ ^ 2 = 1 := by
          simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
          change (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 + 0 ^ 2 = 1
          linarith
        rw [hsum, Real.sqrt_one]⟩
    have hinj : Function.Injective emb := by
      intro a b h
      have h0 := congrArg (fun p : SphereTwo => (p.val : EuclideanSpace ℝ (Fin 3)) 0) h
      have h1 := congrArg (fun p : SphereTwo => (p.val : EuclideanSpace ℝ (Fin 3)) 1) h
      apply Subtype.ext
      apply Complex.ext
      · simpa [emb] using h0
      · simpa [emb] using h1
    exact Cardinal.mk_le_of_injective hinj
  have hC_eq : #Circle = #ℝ := le_antisymm hC_le hR_le_C
  have hS_eq : #SphereTwo = #ℝ := le_antisymm hS_le (hC_eq ▸ hC_le_S)
  rw [hS_eq, hC_eq]

private noncomputable def rotMap (θ : ℝ) : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  { toLinearMap :=
      { toFun := fun v => (WithLp.equiv 2 (Fin 3 → ℝ)).symm
          ![Real.cos θ * v 0 - Real.sin θ * v 1,
            Real.sin θ * v 0 + Real.cos θ * v 1,
            v 2]
        map_add' := fun u v => by
          ext i
          fin_cases i <;> simp [mul_add] <;> ring
        map_smul' := fun r v => by
          ext i
          fin_cases i <;> simp <;> ring }
    norm_map' := fun v => by
      simp only [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      congr 1
      change (Real.cos θ * v 0 - Real.sin θ * v 1) ^ 2 +
          (Real.sin θ * v 0 + Real.cos θ * v 1) ^ 2 + v 2 ^ 2 =
        v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2
      have hsc := Real.sin_sq_add_cos_sq θ
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)] }

private noncomputable def rotSphere (θ : ℝ) (p : SphereTwo) : SphereTwo :=
  ⟨rotMap θ p.val, by
    rw [mem_sphere_zero_iff_norm, (rotMap θ).norm_map]
    exact mem_sphere_zero_iff_norm.mp p.property⟩

private lemma rotSphere_contMDiff (θ : ℝ) :
    ContMDiff (𝓡 2) (𝓡 2) ∞ (rotSphere θ) := by
  have h1 : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (fun p : SphereTwo => rotMap θ p.val) :=
    (rotMap θ).toContinuousLinearMap.contDiff.contMDiff.comp contMDiff_coe_sphere
  exact h1.codRestrict_sphere _

private lemma rotSphere_pi_mfderiv {p : SphereTwo} (hp : p = north ∨ p = south) :
    mfderiv (𝓡 2) (𝓡 2) (rotSphere Real.pi) p =
      -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  let ι : SphereTwo → EuclideanSpace ℝ (Fin 3) := Subtype.val
  let r : EuclideanSpace ℝ (Fin 3) → SphereTwo := fun v =>
    if hv : v = 0 then north
    else ⟨‖v‖⁻¹ • v, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩
  have hfp : rotSphere Real.pi p = p := by
    rcases hp with rfl | rfl
    · apply Subtype.ext; ext i; fin_cases i <;> simp [rotSphere, rotMap, north]
    · apply Subtype.ext; ext i; fin_cases i <;> simp [rotSphere, rotMap, south]
  have hι_diff : MDifferentiableAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ι p :=
    (contMDiff_coe_sphere.mdifferentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)) p
  have hf_diff : MDifferentiableAt (𝓡 2) (𝓡 2) (rotSphere Real.pi) p :=
    ((rotSphere_contMDiff Real.pi).mdifferentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)) p
  have hrot_diff : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (rotMap Real.pi) (ι p) :=
    ((rotMap Real.pi).toContinuousLinearMap.contDiff.contMDiff.mdifferentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)) (ι p)
  -- Step 1: Dι ∘ Df = rotMap π ∘ Dι
  have hcomp1 : (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ι p).comp
      (mfderiv (𝓡 2) (𝓡 2) (rotSphere Real.pi) p) =
      (rotMap Real.pi).toContinuousLinearMap.comp
        (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ι p) := by
    have h1 : mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (ι ∘ rotSphere Real.pi) p =
        (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ι (rotSphere Real.pi p)).comp
          (mfderiv (𝓡 2) (𝓡 2) (rotSphere Real.pi) p) :=
      mfderiv_comp p (hfp.symm ▸ hι_diff) hf_diff
    rw [hfp] at h1
    have h2 : mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ((rotMap Real.pi) ∘ ι) p =
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (rotMap Real.pi) (ι p)).comp
          (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ι p) :=
      mfderiv_comp p hrot_diff hι_diff
    have heq : ι ∘ rotSphere Real.pi = (rotMap Real.pi) ∘ ι := rfl
    rw [heq] at h1
    rw [← h1, h2]
    congr 1
    rw [mfderiv_eq_fderiv]
    exact (rotMap Real.pi).toContinuousLinearMap.fderiv
  -- Step 2: Dι is injective via radial projection r on the open submanifold U = {0}ᶜ
  have hDι_inj : Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ι p) := by
    let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) :=
      ⟨{(0 : EuclideanSpace ℝ (Fin 3))}ᶜ, isClosed_singleton.isOpen_compl⟩
    have hpU : ι p ∈ U := by
      intro h
      have hn : ‖ι p‖ = 1 := mem_sphere_zero_iff_norm.mp p.property
      rw [Set.mem_singleton_iff.mp h, norm_zero] at hn
      norm_num at hn
    let rU : U → SphereTwo := fun v => r v.val
    have hrU_diff : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 2) ∞ rU := by
      have hsub : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
          (fun v : U => (rU v).val) := by
        intro v
        have hv0 : v.val ≠ 0 := Set.mem_compl_singleton_iff.mp v.property
        have hcd : ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 3) => ‖w‖⁻¹ • w) v.val :=
          ((contDiffAt_id.norm ℝ hv0).inv (norm_ne_zero_iff.mpr hv0)).smul contDiffAt_id
        have h1 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
            (fun w : U => ‖w.val‖⁻¹ • w.val) v :=
          hcd.contMDiffAt.comp v (contMDiff_subtype_val v)
        refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
        have hw0 : w.val ≠ 0 := Set.mem_compl_singleton_iff.mp w.property
        simp [rU, r, hw0]
      exact hsub.codRestrict_sphere _
    have hr_diff : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 2) r (ι p) :=
      (contMDiffAt_subtype_iff.mp (hrU_diff ⟨ι p, hpU⟩)).mdifferentiableAt
        (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have hrι : r ∘ ι = id := by
      ext x i
      have hx0 : x.val ≠ 0 := by
        intro h
        have hn : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
        rw [h, norm_zero] at hn
        norm_num at hn
      have hn : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
      simp [r, ι, hx0, hn]
    have hcomp2 : (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 2) r (ι p)).comp
        (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ι p) =
        ContinuousLinearMap.id ℝ (TangentSpace (𝓡 2) p) := by
      rw [← mfderiv_comp p hr_diff hι_diff, hrι, mfderiv_id]
    intro v w hvw
    have := congrArg (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 2) r (ι p)) hvw
    have h1 : (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 2) r (ι p))
        ((mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ι p) v) = v :=
      ContinuousLinearMap.ext_iff.mp hcomp2 v
    have h2 : (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 2) r (ι p))
        ((mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ι p) w) = w :=
      ContinuousLinearMap.ext_iff.mp hcomp2 w
    exact h1.symm.trans (this.trans h2)
  -- Step 3: (Dι v) 2 = 0 for all v (differentiating ‖ι x‖² = 1)
  have hDι_z : ∀ v : EuclideanSpace ℝ (Fin 2),
      let w : EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ι p v
      w 2 = 0 := by
    have hsq : (fun x : SphereTwo => ‖ι x‖ ^ 2) = fun _ => (1 : ℝ) := by
      ext x
      have hn : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
      simp [ι, hn]
    have hnorm_diff : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) => ‖w‖ ^ 2)
        ((fderivInnerCLM ℝ (ι p, ι p)).comp
          ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))).prod
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))))) (ι p) := by
      simpa [real_inner_self_eq_norm_sq] using (hasFDerivAt_id (ι p)).inner ℝ (hasFDerivAt_id (ι p))
    have hcomp3 : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ((fun w : EuclideanSpace ℝ (Fin 3) => ‖w‖ ^ 2) ∘ ι) p =
        ((fderivInnerCLM ℝ (ι p, ι p)).comp
          ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))).prod
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))))).comp
          (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ι p) := by
      rw [mfderiv_comp p hnorm_diff.differentiableAt.mdifferentiableAt hι_diff,
        mfderiv_eq_fderiv, hnorm_diff.fderiv]
      rfl
    have hzero : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ((fun w : EuclideanSpace ℝ (Fin 3) => ‖w‖ ^ 2) ∘ ι) p = 0 := by
      change mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun x : SphereTwo => ‖ι x‖ ^ 2) p = 0
      rw [hsq, mfderiv_const]; rfl
    intro v
    dsimp only
    let w : EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ι p v
    have hv := ContinuousLinearMap.ext_iff.mp (hzero.symm.trans hcomp3) v
    have hinner : @inner ℝ _ _ (ι p) w = 0 := by
      simp only [_root_.zero_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
        fderivInnerCLM_apply] at hv
      have hsym : @inner ℝ _ _ w (ι p) = @inner ℝ _ _ (ι p) w := real_inner_comm _ _
      change (0 : ℝ) = @inner ℝ _ _ (ι p) w + @inner ℝ _ _ w (ι p) at hv
      linarith
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner
    simp only [dotProduct, Fin.sum_univ_three, star_trivial] at hinner
    rcases hp with rfl | rfl
    · simp [ι, north] at hinner; exact hinner
    · simp [ι, south] at hinner; linarith
  -- Step 4: Conclude mfderiv (rotSphere π) p = -id
  ext v
  apply hDι_inj
  have h1 : (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ι p)
      ((mfderiv (𝓡 2) (𝓡 2) (rotSphere Real.pi) p) v) =
      (rotMap Real.pi).toContinuousLinearMap
        (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ι p v) :=
    ContinuousLinearMap.ext_iff.mp hcomp1 v
  have hneg : (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ι p)
      ((-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) v) =
      -(mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ι p v) :=
    map_neg (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ι p) v
  let w : EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ι p v
  have hrot : (rotMap Real.pi).toContinuousLinearMap w = -w := by
    ext i
    fin_cases i
    · simp [rotMap]
    · simp [rotMap]
    · have hz : w 2 = 0 := hDι_z v
      simp [rotMap]
      linarith [hz]
  exact h1.trans (hrot.trans hneg.symm)

private lemma sphereTwo_pair_intersection : PairGraphIntersection 2 SphereTwo 2 := by
  let f : C(SphereTwo, SphereTwo) :=
    ⟨rotSphere Real.pi, by
      apply Continuous.subtype_mk
      exact (rotMap Real.pi).continuous.comp continuous_subtype_val⟩
  let pts : Finset SphereTwo := {north, south}
  have hdet : ∀ p : SphereTwo, p = north ∨ p = south → localDet (n := 2) f p = 4 := by
    intro p hp
    unfold localDet
    have hmf : mfderiv (𝓡 2) (𝓡 2) f p = -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) :=
      rotSphere_pi_mfderiv hp
    let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (mfderiv (𝓡 2) (𝓡 2) f p).toLinearMap
    have hsub : L - LinearMap.id = (-2 : ℝ) • LinearMap.id := by
      apply LinearMap.ext
      intro v
      have h1 : L v = -v := ContinuousLinearMap.ext_iff.mp hmf v
      change L v - v = (-2 : ℝ) • v
      rw [h1]
      module
    have hdet4 : LinearMap.det (L - LinearMap.id) = 4 := by
      rw [hsub, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]
      norm_num
    exact hdet4
  refine ⟨f, pts, rotSphere_contMDiff Real.pi, ?_, ?_, ?_, ?_⟩
  · -- Homotopic to id via rotSphere (t * π)
    refine ⟨{
      toFun := fun p => rotSphere ((p.1 : ℝ) * Real.pi) p.2
      continuous_toFun := by
        apply Continuous.subtype_mk
        have : (fun p : unitInterval × SphereTwo => rotMap ((p.1 : ℝ) * Real.pi) p.2.val) =
            fun p => (EuclideanSpace.equiv (Fin 3) ℝ).symm
              ![Real.cos ((p.1 : ℝ) * Real.pi) * p.2.val 0 - Real.sin ((p.1 : ℝ) * Real.pi) * p.2.val 1,
                Real.sin ((p.1 : ℝ) * Real.pi) * p.2.val 0 + Real.cos ((p.1 : ℝ) * Real.pi) * p.2.val 1,
                p.2.val 2] := rfl
        rw [this]
        apply (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp
        rw [continuous_pi_iff]
        intro i
        fin_cases i
        · simp only [Matrix.cons_val_zero]; fun_prop
        · simp only [Matrix.cons_val_one]; fun_prop
        · simp only [Matrix.cons_val_two]; fun_prop
      map_zero_left := fun p => by
        apply Subtype.ext
        ext i
        fin_cases i <;> simp [rotSphere, rotMap]
      map_one_left := fun p => by
        have h1 : ((1 : unitInterval) : ℝ) * Real.pi = Real.pi := by simp
        change rotSphere (((1 : unitInterval) : ℝ) * Real.pi) p = rotSphere Real.pi p
        rw [h1] }⟩
  · -- Fixed points = {north, south}
    intro x
    simp only [pts, Finset.mem_insert, Finset.mem_singleton]
    change x = north ∨ x = south ↔ rotSphere Real.pi x = x
    constructor
    · rintro (rfl | rfl)
      · apply Subtype.ext; ext i; fin_cases i <;> simp [rotSphere, rotMap, north]
      · apply Subtype.ext; ext i; fin_cases i <;> simp [rotSphere, rotMap, south]
    · intro hx
      have h0 := congrArg (fun p : SphereTwo => (p.val : EuclideanSpace ℝ (Fin 3)) 0) hx
      have h1 := congrArg (fun p : SphereTwo => (p.val : EuclideanSpace ℝ (Fin 3)) 1) hx
      simp [rotSphere, rotMap] at h0 h1
      have hx0 : x.val 0 = 0 := by linarith
      have hx1 : x.val 1 = 0 := by linarith
      have hnorm : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
      rw [EuclideanSpace.norm_eq] at hnorm
      simp only [Fin.sum_univ_three, hx0, hx1, Real.norm_eq_abs, sq_abs, zero_pow (by norm_num : 2 ≠ 0),
        zero_add, Real.sqrt_sq_eq_abs] at hnorm
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hnorm with h2 | h2
      · left; apply Subtype.ext; ext i; fin_cases i <;> simp [north, hx0, hx1, h2]
      · right; apply Subtype.ext; ext i; fin_cases i <;> simp [south, hx0, hx1, h2]
  · intro x hx
    simp only [pts, Finset.mem_insert, Finset.mem_singleton] at hx
    rw [hdet x hx]
    norm_num
  · simp only [pts, Finset.sum_pair north_ne_south]
    rw [hdet north (Or.inl rfl), hdet south (Or.inr rfl)]
    norm_num

theorem OMA.solution : type_of% @OMA.S_mo_284663.main := by
  have hfin : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
  have : ConnectedSpace SphereTwo :=
    isConnected_iff_connectedSpace.mp (isConnected_sphere hfin 0 (by norm_num))
  refine ⟨compactConnectedPair_of ⟨north, south, north_ne_south⟩,
    sphereTwo_pair_intersection,
    compactConnectedPair_of ⟨1, -1, by
      intro h
      have := congrArg Subtype.val h
      norm_num at this⟩,
    circle_pair_intersection, ?_⟩
  rintro ⟨Q, hQ, hS, hC⟩
  have := hQ SphereTwo Circle card_sphereTwo_eq_card_circle
  omega
