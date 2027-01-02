import OMAStatements.S_mo_491296_c2

/-!
Proof of `OMA.S_mo_491296_c2.main` (full resolution of MathOverflow 491296: countable families in
`ℂ^K`, arbitrary index sets and functions on the unit circle `S^1`, canonical closed-span unitary
and orthogonal-complement criterion in arbitrary complex Hilbert spaces, and the unilateral-shift
counterexample in `ℓ²(ℕ)`).

Credit: @pankajarm (corrected edition); generalizes the finite-dimensional `Finsupp.linearCombination`
argument from `proofs/mo-491296.lean` by @ivillar (PR #73316).
-/

noncomputable section

namespace OMA.Mo491296C2

universe u v

private lemma gram_fin_dim {I : Type u} (K : ℕ) (u v : I → EuclideanSpace ℂ (Fin K))
    (huv : ∀ i j, inner ℂ (u i) (u j) = inner ℂ (v i) (v j)) :
    ∃ U : EuclideanSpace ℂ (Fin K) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin K), ∀ i, U (u i) = v i := by
  let Φu : (I →₀ ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin K) := Finsupp.linearCombination ℂ u
  let Φv : (I →₀ ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin K) := Finsupp.linearCombination ℂ v
  have hinner : ∀ c d : I →₀ ℂ, inner ℂ (Φu c) (Φu d) = inner ℂ (Φv c) (Φv d) := by
    intro c d
    simp only [Φu, Φv, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
      inner_smul_left, inner_smul_right, huv]
  have hnorm : ∀ c : I →₀ ℂ, ‖Φv c‖ = ‖Φu c‖ := by
    intro c
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) (Φv c),
      norm_eq_sqrt_re_inner (𝕜 := ℂ) (Φu c), hinner]
  have hker : LinearMap.ker Φu ≤ LinearMap.ker Φv := by
    intro c hc
    rw [LinearMap.mem_ker] at hc ⊢
    have := hnorm c
    rw [hc, norm_zero] at this
    exact norm_eq_zero.mp this
  let T : LinearMap.range Φu →ₗ[ℂ] EuclideanSpace ℂ (Fin K) :=
    ((LinearMap.ker Φu).liftQ Φv hker).comp Φu.quotKerEquivRange.symm.toLinearMap
  have hT : ∀ c : I →₀ ℂ, T ⟨Φu c, LinearMap.mem_range_self Φu c⟩ = Φv c := by
    intro c
    simp only [T, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply]
  have hTn : ∀ x, ‖T x‖ = ‖x‖ := by
    rintro ⟨_, c, rfl⟩
    calc ‖T ⟨Φu c, _⟩‖ = ‖Φv c‖ := by rw [hT c]
      _ = ‖Φu c‖ := hnorm c
      _ = _ := rfl
  let L : LinearMap.range Φu →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin K) := ⟨T, hTn⟩
  refine ⟨L.extend.toLinearIsometryEquiv rfl, fun i => ?_⟩
  rw [LinearIsometry.toLinearIsometryEquiv_apply]
  have hi : Φu (Finsupp.single i 1) = u i := by simp [Φu]
  have e1 := LinearIsometry.extend_apply L ⟨Φu (Finsupp.single i 1), LinearMap.mem_range_self Φu _⟩
  simp only at e1
  rw [← hi, e1]
  show T ⟨Φu (Finsupp.single i 1), LinearMap.mem_range_self Φu _⟩ = v i
  rw [hT]
  simp [Φv]

private lemma part1 :
    ∀ (K : ℕ) (u v : ℕ → EuclideanSpace ℂ (Fin K)),
      (∀ k h, inner ℂ (u k) (u h) = inner ℂ (v k) (v h)) →
      ∃ U : EuclideanSpace ℂ (Fin K) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin K), ∀ k, U (u k) = v k :=
  fun K u v huv => gram_fin_dim K u v huv

private lemma part2 :
    (∀ (I : Type u) (K : ℕ) (u v : I → EuclideanSpace ℂ (Fin K)),
        (∀ i j, inner ℂ (u i) (u j) = inner ℂ (v i) (v j)) →
        ∃ U : EuclideanSpace ℂ (Fin K) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin K), ∀ i, U (u i) = v i) ∧
    (∀ (K : ℕ) (u v : Metric.sphere (0 : ℂ) 1 → EuclideanSpace ℂ (Fin K)),
        (∀ x y, inner ℂ (u x) (u y) = inner ℂ (v x) (v y)) →
        ∃ U : EuclideanSpace ℂ (Fin K) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin K), ∀ x, U (u x) = v x) :=
  ⟨fun _ K u v huv => gram_fin_dim K u v huv,
   fun K u v huv => gram_fin_dim K u v huv⟩

private lemma denseRange_inclusion_topologicalClosure {H : Type v}
    [NormedAddCommGroup H] [NormedSpace ℂ H] (S : Submodule ℂ H) :
    let inc : S →L[ℂ] S.topologicalClosure :=
      (Submodule.inclusion (Submodule.le_topologicalClosure S)).mkContinuous 1 fun x => by
        rw [one_mul]; rfl
    DenseRange inc ∧ IsUniformInducing inc := by
  intro inc
  have hnorm : ∀ x : S, ‖inc x‖ = ‖x‖ := fun _ => rfl
  have hisom : Isometry inc :=
    AddMonoidHomClass.isometry_of_norm inc.toLinearMap.toAddMonoidHom hnorm
  refine ⟨?_, hisom.isUniformInducing⟩
  rw [Metric.denseRange_iff]
  intro y ε hε
  have hy_cl : (y : H) ∈ closure (S : Set H) := y.2
  obtain ⟨z, hzS, hdist⟩ := Metric.mem_closure_iff.mp hy_cl ε hε
  refine ⟨⟨z, hzS⟩, ?_⟩
  exact hdist

private lemma part3 :
    ∀ (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (I : Type u) (u v : I → H),
      (∀ i j, inner ℂ (u i) (u j) = inner ℂ (v i) (v j)) →
      let Su : Submodule ℂ H := (Submodule.span ℂ (Set.range u)).topologicalClosure
      let Sv : Submodule ℂ H := (Submodule.span ℂ (Set.range v)).topologicalClosure
      (∃! T : Su ≃ₗᵢ[ℂ] Sv,
        ∀ i : I, (T ⟨u i, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩)⟩ : H) = v i) ∧
      ((∃ U : H ≃ₗᵢ[ℂ] H, ∀ i : I, U (u i) = v i) ↔ Nonempty (Suᗮ ≃ₗᵢ[ℂ] Svᗮ)) := by
  intro H _ _ _ I u v huv Su Sv
  let Su0 : Submodule ℂ H := Submodule.span ℂ (Set.range u)
  let Sv0 : Submodule ℂ H := Submodule.span ℂ (Set.range v)
  have _ : CompleteSpace Su := Su0.isClosed_topologicalClosure.completeSpace_coe
  have _ : CompleteSpace Sv := Sv0.isClosed_topologicalClosure.completeSpace_coe
  have _ : Su.HasOrthogonalProjection := inferInstance
  have _ : Sv.HasOrthogonalProjection := inferInstance
  let Φu : (I →₀ ℂ) →ₗ[ℂ] H := Finsupp.linearCombination ℂ u
  let Φv : (I →₀ ℂ) →ₗ[ℂ] H := Finsupp.linearCombination ℂ v
  have hrangeU : LinearMap.range Φu = Su0 := Finsupp.range_linearCombination ℂ
  have hrangeV : LinearMap.range Φv = Sv0 := Finsupp.range_linearCombination ℂ
  have hinner : ∀ c d : I →₀ ℂ, inner ℂ (Φu c) (Φu d) = inner ℂ (Φv c) (Φv d) := by
    intro c d
    simp only [Φu, Φv, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
      inner_smul_left, inner_smul_right, huv]
  have hnorm : ∀ c : I →₀ ℂ, ‖Φv c‖ = ‖Φu c‖ := by
    intro c
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) (Φv c),
      norm_eq_sqrt_re_inner (𝕜 := ℂ) (Φu c), hinner]
  have hkerUV : LinearMap.ker Φu ≤ LinearMap.ker Φv := by
    intro c hc
    rw [LinearMap.mem_ker] at hc ⊢
    have := hnorm c
    rw [hc, norm_zero] at this
    exact norm_eq_zero.mp this
  have hkerVU : LinearMap.ker Φv ≤ LinearMap.ker Φu := by
    intro c hc
    rw [LinearMap.mem_ker] at hc ⊢
    have := hnorm c
    rw [hc, norm_zero] at this
    exact norm_eq_zero.mp this.symm
  let ΦvToSv : (I →₀ ℂ) →ₗ[ℂ] Sv :=
    Φv.codRestrict Sv fun c =>
      Submodule.le_topologicalClosure Sv0 (hrangeV ▸ LinearMap.mem_range_self Φv c)
  let ΦuToSu : (I →₀ ℂ) →ₗ[ℂ] Su :=
    Φu.codRestrict Su fun c =>
      Submodule.le_topologicalClosure Su0 (hrangeU ▸ LinearMap.mem_range_self Φu c)
  have hkerUV' : LinearMap.ker Φu ≤ LinearMap.ker ΦvToSv := fun c hc => by
    rw [LinearMap.mem_ker]
    ext
    exact hkerUV hc
  have hkerVU' : LinearMap.ker Φv ≤ LinearMap.ker ΦuToSu := fun c hc => by
    rw [LinearMap.mem_ker]
    ext
    exact hkerVU hc
  let L0_lin : Su0 →ₗ[ℂ] Sv :=
    ((LinearMap.ker Φu).liftQ ΦvToSv hkerUV').comp
      (Φu.quotKerEquivRange.symm.toLinearMap.comp (LinearEquiv.ofEq Su0 _ hrangeU.symm).toLinearMap)
  let R0_lin : Sv0 →ₗ[ℂ] Su :=
    ((LinearMap.ker Φv).liftQ ΦuToSu hkerVU').comp
      (Φv.quotKerEquivRange.symm.toLinearMap.comp (LinearEquiv.ofEq Sv0 _ hrangeV.symm).toLinearMap)
  have hL0_apply : ∀ c : I →₀ ℂ,
      (L0_lin ⟨Φu c, hrangeU ▸ LinearMap.mem_range_self Φu c⟩ : H) = Φv c := by
    intro c
    have h1 : (LinearEquiv.ofEq Su0 (LinearMap.range Φu) hrangeU.symm)
        ⟨Φu c, hrangeU ▸ LinearMap.mem_range_self Φu c⟩ =
        ⟨Φu c, LinearMap.mem_range_self Φu c⟩ := rfl
    simp only [L0_lin, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, h1,
      LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply]
    rfl
  have hR0_apply : ∀ c : I →₀ ℂ,
      (R0_lin ⟨Φv c, hrangeV ▸ LinearMap.mem_range_self Φv c⟩ : H) = Φu c := by
    intro c
    have h1 : (LinearEquiv.ofEq Sv0 (LinearMap.range Φv) hrangeV.symm)
        ⟨Φv c, hrangeV ▸ LinearMap.mem_range_self Φv c⟩ =
        ⟨Φv c, LinearMap.mem_range_self Φv c⟩ := rfl
    simp only [R0_lin, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, h1,
      LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply]
    rfl
  have hL0_norm : ∀ x : Su0, ‖L0_lin x‖ = ‖x‖ := by
    rintro ⟨y, hy⟩
    have hy' : y ∈ LinearMap.range Φu := hrangeU ▸ hy
    rcases hy' with ⟨c, rfl⟩
    change ‖(L0_lin ⟨Φu c, hy⟩ : H)‖ = ‖Φu c‖
    rw [hL0_apply c, hnorm c]
  have hR0_norm : ∀ y : Sv0, ‖R0_lin y‖ = ‖y‖ := by
    rintro ⟨z, hz⟩
    have hz' : z ∈ LinearMap.range Φv := hrangeV ▸ hz
    rcases hz' with ⟨c, rfl⟩
    change ‖(R0_lin ⟨Φv c, hz⟩ : H)‖ = ‖Φv c‖
    rw [hR0_apply c, hnorm c]
  let L0 : Su0 →L[ℂ] Sv := L0_lin.mkContinuous 1 fun x => by rw [one_mul, hL0_norm x]
  let R0 : Sv0 →L[ℂ] Su := R0_lin.mkContinuous 1 fun y => by rw [one_mul, hR0_norm y]
  let incU : Su0 →L[ℂ] Su :=
    (Submodule.inclusion (Submodule.le_topologicalClosure Su0)).mkContinuous 1 fun _ => by
      rw [one_mul]; rfl
  let incV : Sv0 →L[ℂ] Sv :=
    (Submodule.inclusion (Submodule.le_topologicalClosure Sv0)).mkContinuous 1 fun _ => by
      rw [one_mul]; rfl
  obtain ⟨hincU_dense, hincU_ui⟩ := denseRange_inclusion_topologicalClosure Su0
  obtain ⟨hincV_dense, hincV_ui⟩ := denseRange_inclusion_topologicalClosure Sv0
  let Tclm : Su →L[ℂ] Sv := L0.extend incU
  let Sclm : Sv →L[ℂ] Su := R0.extend incV
  have hTclm_eq : ∀ x : Su0, Tclm (incU x) = L0 x := fun x =>
    ContinuousLinearMap.extend_eq L0 hincU_dense hincU_ui x
  have hSclm_eq : ∀ y : Sv0, Sclm (incV y) = R0 y := fun y =>
    ContinuousLinearMap.extend_eq R0 hincV_dense hincV_ui y
  have hST : ∀ x : Su, Sclm (Tclm x) = x := by
    have hsub : Set.range incU ⊆ {x : Su | Sclm (Tclm x) = x} := by
      rintro _ ⟨⟨y, hy⟩, rfl⟩
      have hy' : y ∈ LinearMap.range Φu := hrangeU ▸ hy
      rcases hy' with ⟨c, rfl⟩
      rw [Set.mem_ofPred_eq, hTclm_eq]
      have hL0_eq : L0 ⟨Φu c, hy⟩ = incV ⟨Φv c, hrangeV ▸ LinearMap.mem_range_self Φv c⟩ := by
        ext
        exact hL0_apply c
      rw [hL0_eq, hSclm_eq]
      ext
      exact hR0_apply c
    have hcl : Set.univ ⊆ {x : Su | Sclm (Tclm x) = x} := by
      rw [← hincU_dense.closure_eq]
      exact (isClosed_eq (Sclm.continuous.comp Tclm.continuous) continuous_id).closure_subset_iff.mpr hsub
    exact fun x => hcl (Set.mem_univ x)
  have hTS : ∀ y : Sv, Tclm (Sclm y) = y := by
    have hsub : Set.range incV ⊆ {y : Sv | Tclm (Sclm y) = y} := by
      rintro _ ⟨⟨z, hz⟩, rfl⟩
      have hz' : z ∈ LinearMap.range Φv := hrangeV ▸ hz
      rcases hz' with ⟨c, rfl⟩
      rw [Set.mem_ofPred_eq, hSclm_eq]
      have hR0_eq : R0 ⟨Φv c, hz⟩ = incU ⟨Φu c, hrangeU ▸ LinearMap.mem_range_self Φu c⟩ := by
        ext
        exact hR0_apply c
      rw [hR0_eq, hTclm_eq]
      ext
      exact hL0_apply c
    have hcl : Set.univ ⊆ {y : Sv | Tclm (Sclm y) = y} := by
      rw [← hincV_dense.closure_eq]
      exact (isClosed_eq (Tclm.continuous.comp Sclm.continuous) continuous_id).closure_subset_iff.mpr hsub
    exact fun y => hcl (Set.mem_univ y)
  have hTnorm : ∀ x : Su, ‖Tclm x‖ = ‖x‖ := by
    have hsub : Set.range incU ⊆ {x : Su | ‖Tclm x‖ = ‖x‖} := by
      rintro _ ⟨x, rfl⟩
      rw [Set.mem_ofPred_eq, hTclm_eq]
      exact hL0_norm x
    have hcl : Set.univ ⊆ {x : Su | ‖Tclm x‖ = ‖x‖} := by
      rw [← hincU_dense.closure_eq]
      exact (isClosed_eq (continuous_norm.comp Tclm.continuous) continuous_norm).closure_subset_iff.mpr hsub
    exact fun x => hcl (Set.mem_univ x)
  let T : Su ≃ₗᵢ[ℂ] Sv :=
    { toLinearEquiv := LinearEquiv.ofLinearMap Tclm.toLinearMap Sclm.toLinearMap
        (LinearMap.ext hTS) (LinearMap.ext hST)
      norm_map' := hTnorm }
  have hTu : ∀ i : I,
      (T ⟨u i, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩)⟩ : H) = v i := by
    intro i
    have hi : Φu (Finsupp.single i 1) = u i := by simp [Φu]
    have heq : (⟨u i, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩)⟩ : Su) =
        incU ⟨Φu (Finsupp.single i 1), hrangeU ▸ LinearMap.mem_range_self Φu _⟩ := by
      ext
      exact hi.symm
    change (Tclm ⟨u i, _⟩ : H) = v i
    rw [heq, hTclm_eq]
    change (L0_lin ⟨Φu (Finsupp.single i 1), _⟩ : H) = v i
    rw [hL0_apply]
    simp [Φv]
  constructor
  · refine ⟨T, hTu, ?_⟩
    intro T' hT'u
    have hsub : Set.range incU ⊆ {x : Su | T' x = T x} := by
      rintro _ ⟨⟨y, hy⟩, rfl⟩
      have hy' : y ∈ LinearMap.range Φu := hrangeU ▸ hy
      rcases hy' with ⟨c, rfl⟩
      rw [Set.mem_ofPred_eq]
      apply Subtype.ext
      induction c using Finsupp.induction_linear with
      | zero =>
        have h0 : incU ⟨Φu 0, hrangeU ▸ LinearMap.mem_range_self Φu 0⟩ = 0 := by
          ext; simp [incU, Φu]
        rw [h0, map_zero, map_zero]
      | add c₁ c₂ ih₁ ih₂ =>
        have hadd : incU ⟨Φu (c₁ + c₂), hrangeU ▸ LinearMap.mem_range_self Φu (c₁ + c₂)⟩ =
            incU ⟨Φu c₁, hrangeU ▸ LinearMap.mem_range_self Φu c₁⟩ +
            incU ⟨Φu c₂, hrangeU ▸ LinearMap.mem_range_self Φu c₂⟩ := by
          ext; simp [incU, map_add]
        rw [hadd, map_add, map_add]
        change (T' _ : H) + (T' _ : H) = (T _ : H) + (T _ : H)
        rw [ih₁, ih₂]
      | single i a =>
        have hsmul : incU ⟨Φu (Finsupp.single i a), hrangeU ▸ LinearMap.mem_range_self Φu _⟩ =
            a • (⟨u i, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩)⟩ : Su) := by
          ext; simp [incU, Φu]
        rw [hsmul, map_smul, map_smul]
        change a • (T' _ : H) = a • (T _ : H)
        rw [hT'u i, hTu i]
    have hcl : Set.univ ⊆ {x : Su | T' x = T x} := by
      rw [← hincU_dense.closure_eq]
      exact (isClosed_eq T'.continuous T.continuous).closure_subset_iff.mpr hsub
    ext x
    exact congrArg Subtype.val (hcl (Set.mem_univ x))
  · constructor
    · rintro ⟨U, hUu⟩
      have hU_Su : ∀ x : H, x ∈ Su → U x ∈ Sv := by
        have hsub0 : (Su0 : Set H) ⊆ U ⁻¹' (Sv : Set H) := by
          change Su0 ≤ Sv.comap U.toLinearMap
          rw [Submodule.span_le]
          rintro _ ⟨i, rfl⟩
          change U (u i) ∈ Sv
          rw [hUu i]
          exact Submodule.le_topologicalClosure Sv0 (Submodule.subset_span ⟨i, rfl⟩)
        have hcl : (Su : Set H) ⊆ U ⁻¹' (Sv : Set H) :=
          (Sv0.isClosed_topologicalClosure.preimage U.continuous).closure_subset_iff.mpr hsub0
        exact fun x hx => hcl hx
      have hUsym_Sv : ∀ y : H, y ∈ Sv → U.symm y ∈ Su := by
        have hsub0 : (Sv0 : Set H) ⊆ U.symm ⁻¹' (Su : Set H) := by
          change Sv0 ≤ Su.comap U.symm.toLinearMap
          rw [Submodule.span_le]
          rintro _ ⟨i, rfl⟩
          change U.symm (v i) ∈ Su
          rw [← hUu i, U.symm_apply_apply]
          exact Submodule.le_topologicalClosure Su0 (Submodule.subset_span ⟨i, rfl⟩)
        have hcl : (Sv : Set H) ⊆ U.symm ⁻¹' (Su : Set H) :=
          (Su0.isClosed_topologicalClosure.preimage U.symm.continuous).closure_subset_iff.mpr hsub0
        exact fun y hy => hcl hy
      have hU_perp : ∀ x : Suᗮ, U (x : H) ∈ Svᗮ := by
        intro x
        rw [Submodule.mem_orthogonal]
        intro y hy
        calc inner ℂ y (U (x : H))
            = inner ℂ (U (U.symm y)) (U (x : H)) := by rw [U.apply_symm_apply]
          _ = inner ℂ (U.symm y) (x : H) := U.inner_map_map _ _
          _ = 0 := (Submodule.mem_orthogonal Su _).mp x.2 (U.symm y) (hUsym_Sv y hy)
      have hUsym_perp : ∀ y : Svᗮ, U.symm (y : H) ∈ Suᗮ := by
        intro y
        rw [Submodule.mem_orthogonal]
        intro x hx
        calc inner ℂ x (U.symm (y : H))
            = inner ℂ (U x) (U (U.symm (y : H))) := (U.inner_map_map _ _).symm
          _ = inner ℂ (U x) (y : H) := by rw [U.apply_symm_apply]
          _ = 0 := (Submodule.mem_orthogonal Sv _).mp y.2 (U x) (hU_Su x hx)
      let W : Suᗮ ≃ₗᵢ[ℂ] Svᗮ :=
        { toFun := fun x => ⟨U (x : H), hU_perp x⟩
          invFun := fun y => ⟨U.symm (y : H), hUsym_perp y⟩
          map_add' := fun x₁ x₂ => by ext; exact map_add U _ _
          map_smul' := fun r x => by ext; exact map_smul U r _
          left_inv := fun x => by ext; exact U.symm_apply_apply _
          right_inv := fun y => by ext; exact U.apply_symm_apply _
          norm_map' := fun x => U.norm_map _ }
      exact ⟨W⟩
    · rintro ⟨W⟩
      let qU : H →ₗ[ℂ] Suᗮ :=
        { toFun := fun x => ⟨x - (Su.orthogonalProjectionOnto x : H),
            Submodule.sub_starProjection_mem_orthogonal x⟩
          map_add' := fun x y => by
            ext
            change (x + y) - (Su.orthogonalProjectionOnto (x + y) : H) =
              (x - (Su.orthogonalProjectionOnto x : H)) + (y - (Su.orthogonalProjectionOnto y : H))
            rw [map_add]
            change (x + y) - ((Su.orthogonalProjectionOnto x : H) + (Su.orthogonalProjectionOnto y : H)) = _
            abel
          map_smul' := fun r x => by
            ext
            simp only [map_smul, SetLike.val_smul, smul_sub, RingHom.id_apply] }
      let qV : H →ₗ[ℂ] Svᗮ :=
        { toFun := fun y => ⟨y - (Sv.orthogonalProjectionOnto y : H),
            Submodule.sub_starProjection_mem_orthogonal y⟩
          map_add' := fun x y => by
            ext
            change (x + y) - (Sv.orthogonalProjectionOnto (x + y) : H) =
              (x - (Sv.orthogonalProjectionOnto x : H)) + (y - (Sv.orthogonalProjectionOnto y : H))
            rw [map_add]
            change (x + y) - ((Sv.orthogonalProjectionOnto x : H) + (Sv.orthogonalProjectionOnto y : H)) = _
            abel
          map_smul' := fun r x => by
            ext
            simp only [map_smul, SetLike.val_smul, smul_sub, RingHom.id_apply] }
      let Ufun : H →ₗ[ℂ] H :=
        (Sv.subtype.comp (T.toLinearMap.comp Su.orthogonalProjectionOnto.toLinearMap)) +
        (Svᗮ.subtype.comp (W.toLinearMap.comp qU))
      let Vfun : H →ₗ[ℂ] H :=
        (Su.subtype.comp (T.symm.toLinearMap.comp Sv.orthogonalProjectionOnto.toLinearMap)) +
        (Suᗮ.subtype.comp (W.symm.toLinearMap.comp qV))
      have hVU : ∀ x : H, Vfun (Ufun x) = x := by
        intro x
        have hproj : Sv.orthogonalProjectionOnto (Ufun x) = T (Su.orthogonalProjectionOnto x) := by
          change Sv.orthogonalProjectionOnto
            ((T (Su.orthogonalProjectionOnto x) : H) + (W (qU x) : H)) = _
          rw [map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
            Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal (W (qU x)).2,
            add_zero]
        have hq : qV (Ufun x) = W (qU x) := by
          ext
          change ((T (Su.orthogonalProjectionOnto x) : H) + (W (qU x) : H)) -
            (Sv.orthogonalProjectionOnto (Ufun x) : H) = (W (qU x) : H)
          rw [hproj, add_sub_cancel_left]
        change (T.symm (Sv.orthogonalProjectionOnto (Ufun x)) : H) + (W.symm (qV (Ufun x)) : H) = x
        rw [hproj, hq, T.symm_apply_apply, W.symm_apply_apply]
        change (Su.orthogonalProjectionOnto x : H) + (x - (Su.orthogonalProjectionOnto x : H)) = x
        exact add_sub_cancel _ _
      have hUV : ∀ y : H, Ufun (Vfun y) = y := by
        intro y
        have hproj : Su.orthogonalProjectionOnto (Vfun y) = T.symm (Sv.orthogonalProjectionOnto y) := by
          change Su.orthogonalProjectionOnto
            ((T.symm (Sv.orthogonalProjectionOnto y) : H) + (W.symm (qV y) : H)) = _
          rw [map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
            Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal (W.symm (qV y)).2,
            add_zero]
        have hq : qU (Vfun y) = W.symm (qV y) := by
          ext
          change ((T.symm (Sv.orthogonalProjectionOnto y) : H) + (W.symm (qV y) : H)) -
            (Su.orthogonalProjectionOnto (Vfun y) : H) = (W.symm (qV y) : H)
          rw [hproj, add_sub_cancel_left]
        change (T (Su.orthogonalProjectionOnto (Vfun y)) : H) + (W (qU (Vfun y)) : H) = y
        rw [hproj, hq, T.apply_symm_apply, W.apply_symm_apply]
        change (Sv.orthogonalProjectionOnto y : H) + (y - (Sv.orthogonalProjectionOnto y : H)) = y
        exact add_sub_cancel _ _
      have hUnorm : ∀ x : H, ‖Ufun x‖ = ‖x‖ := by
        intro x
        have horth1 : inner ℂ (T (Su.orthogonalProjectionOnto x) : H) (W (qU x) : H) = 0 :=
          (Submodule.mem_orthogonal Sv _).mp (W (qU x)).2 _ (T (Su.orthogonalProjectionOnto x)).2
        have horth2 : inner ℂ (Su.orthogonalProjectionOnto x : H) (qU x : H) = 0 :=
          (Submodule.mem_orthogonal Su _).mp (qU x).2 _ (Su.orthogonalProjectionOnto x).2
        have hsq : ‖Ufun x‖ ^ 2 = ‖x‖ ^ 2 := by
          calc ‖Ufun x‖ ^ 2
              = ‖(T (Su.orthogonalProjectionOnto x) : H) + (W (qU x) : H)‖ ^ 2 := rfl
            _ = ‖(T (Su.orthogonalProjectionOnto x) : H)‖ ^ 2 + ‖(W (qU x) : H)‖ ^ 2 := by
                rw [norm_add_sq (𝕜 := ℂ), horth1, map_zero, mul_zero, add_zero]
            _ = ‖Su.orthogonalProjectionOnto x‖ ^ 2 + ‖qU x‖ ^ 2 := by
                rw [show ‖(T (Su.orthogonalProjectionOnto x) : H)‖ = ‖T (Su.orthogonalProjectionOnto x)‖ from rfl,
                  show ‖(W (qU x) : H)‖ = ‖W (qU x)‖ from rfl,
                  T.norm_map, W.norm_map]
            _ = ‖(Su.orthogonalProjectionOnto x : H) + (qU x : H)‖ ^ 2 := by
                rw [norm_add_sq (𝕜 := ℂ), horth2, map_zero, mul_zero, add_zero]
                rfl
            _ = ‖x‖ ^ 2 := by
                have hsum : (Su.orthogonalProjectionOnto x : H) + (qU x : H) = x :=
                  add_sub_cancel _ _
                rw [hsum]
        nlinarith [norm_nonneg (Ufun x), norm_nonneg x]
      let U : H ≃ₗᵢ[ℂ] H :=
        { toLinearEquiv := LinearEquiv.ofLinearMap Ufun Vfun (LinearMap.ext hUV) (LinearMap.ext hVU)
          norm_map' := hUnorm }
      refine ⟨U, fun i => ?_⟩
      let ui : Su := ⟨u i, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩)⟩
      have hproj_u : Su.orthogonalProjectionOnto (u i) = ui :=
        Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ui
      have hq_u : qU (u i) = 0 := by
        ext
        change u i - (Su.orthogonalProjectionOnto (u i) : H) = 0
        rw [hproj_u]
        exact sub_self _
      change (T (Su.orthogonalProjectionOnto (u i)) : H) + (W (qU (u i)) : H) = v i
      rw [hproj_u, hq_u, map_zero]
      change (T ui : H) + 0 = v i
      rw [add_zero, hTu i]

private lemma inner_lp_single (k : ℕ) (x : lp (fun _ : ℕ => ℂ) 2) :
    inner ℂ (lp.single (E := fun _ : ℕ => ℂ) 2 k (1 : ℂ)) x = x k := by
  have hs := lp.hasSum_inner (𝕜 := ℂ) (lp.single (E := fun _ : ℕ => ℂ) 2 k (1 : ℂ)) x
  have htsum : inner ℂ (lp.single (E := fun _ : ℕ => ℂ) 2 k (1 : ℂ)) x =
      ∑' n : ℕ, inner ℂ ((lp.single (E := fun _ : ℕ => ℂ) 2 k (1 : ℂ)) n) (x n) :=
    hs.tsum_eq.symm
  rw [htsum]
  have hfun : (fun n : ℕ => inner ℂ ((lp.single (E := fun _ : ℕ => ℂ) 2 k (1 : ℂ)) n) (x n)) =
      fun n : ℕ => if n = k then x k else 0 := by
    funext n
    by_cases h : n = k
    · subst h
      simp [lp.single_apply]
    · simp [lp.single_apply, h]
  rw [hfun, tsum_ite_eq]

private lemma part4 :
    let H := lp (fun _ : ℕ => ℂ) 2
    let u : ℕ → H := fun k => lp.single 2 k (1 : ℂ)
    let v : ℕ → H := fun k => lp.single 2 (k + 1) (1 : ℂ)
    (∀ k h, inner ℂ (u k) (u h) = inner ℂ (v k) (v h)) ∧
    ¬ ∃ U : H ≃ₗᵢ[ℂ] H, ∀ k, U (u k) = v k := by
  intro H u v
  constructor
  · intro k h
    rw [inner_lp_single k (u h), inner_lp_single (k + 1) (v h)]
    by_cases hkh : k = h
    · subst hkh; simp [u, v, lp.single_apply]
    · simp [u, v, lp.single_apply, hkh]
  · rintro ⟨U, hUu⟩
    let e0 : H := lp.single 2 0 (1 : ℂ)
    have hzero : U.symm e0 = 0 := by
      ext k
      have hk : (U.symm e0) k = 0 := by
        calc (U.symm e0) k
            = inner ℂ (u k) (U.symm e0) := (inner_lp_single k (U.symm e0)).symm
          _ = inner ℂ (U (u k)) (U (U.symm e0)) := (U.inner_map_map _ _).symm
          _ = inner ℂ (v k) e0 := by rw [hUu k, U.apply_symm_apply]
          _ = e0 (k + 1) := inner_lp_single (k + 1) e0
          _ = 0 := by simp [e0, lp.single_apply]
      exact hk
    have he0 : e0 = 0 := by
      calc e0 = U (U.symm e0) := (U.apply_symm_apply e0).symm
        _ = U 0 := by rw [hzero]
        _ = 0 := map_zero U
    have h10 : (1 : ℂ) = 0 := by
      have h := congrArg (fun x : H => x 0) he0
      simp [e0, lp.single_apply] at h
    exact one_ne_zero h10

end OMA.Mo491296C2

theorem OMA.solution : type_of% @OMA.S_mo_491296_c2.main :=
  ⟨OMA.Mo491296C2.part1, OMA.Mo491296C2.part2, OMA.Mo491296C2.part3, OMA.Mo491296C2.part4⟩
