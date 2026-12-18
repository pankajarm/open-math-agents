import OMAStatements.S_mo_225740

open OMA.S_mo_225740

-- Helper: CompleteFlag equality
private lemma CompleteFlag.ext {F : Type*} [Field F] {n : ℕ} {V W : CompleteFlag F n}
    (h : ∀ k : Fin (n + 1), V.subspace k = W.subspace k) : V = W := by
  cases V; cases W; congr 1; funext k; exact h k

-- Helper: mem adjFinset iff AdjFlag
private lemma mem_adjFinset {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (i : Fin (n - 1)) (V W : CompleteFlag F n) :
    W ∈ adjFinset i V ↔ AdjFlag i V W := by
  simp [adjFinset]

-- Helper: AdjFlag is symmetric
private lemma AdjFlag.symm {F : Type*} [Field F] {n : ℕ} {i : Fin (n - 1)}
    {V W : CompleteFlag F n} (h : AdjFlag i V W) : AdjFlag i W V :=
  ⟨fun k hk => (h.1 k hk).symm, h.2.symm⟩

-- Helper: flagAction preserves AdjFlag
private lemma adjFlag_flagAction {F : Type*} [Field F] {n : ℕ}
    (g : (Fin n → F) ≃ₗ[F] (Fin n → F)) (i : Fin (n - 1)) (V W : CompleteFlag F n) :
    AdjFlag i (flagAction g V) (flagAction g W) ↔ AdjFlag i V W := by
  have hinj : Function.Injective (Submodule.map g.toLinearMap) := by
    intro A B h
    ext x
    have hx := SetLike.ext_iff.mp h (g x)
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, g.injective.eq_iff, exists_eq_right] at hx
    exact hx
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun k hk => hinj (h1 k hk), fun heq => h2 (by simp [flagAction, heq])⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun k hk => by simp [flagAction, h1 k hk], fun heq => h2 (hinj heq)⟩

private lemma flagAction_symm_apply {F : Type*} [Field F] {n : ℕ}
    (g : (Fin n → F) ≃ₗ[F] (Fin n → F)) (V : CompleteFlag F n) :
    flagAction g (flagAction g.symm V) = V := by
  apply CompleteFlag.ext
  intro k
  ext x
  simp [flagAction]

private lemma flagAction_apply_symm {F : Type*} [Field F] {n : ℕ}
    (g : (Fin n → F) ≃ₗ[F] (Fin n → F)) (V : CompleteFlag F n) :
    flagAction g.symm (flagAction g V) = V := by
  apply CompleteFlag.ext
  intro k
  ext x
  simp [flagAction]

-- Part 1.1: GL_n(F)-equivariance
private lemma heckeOp_equivariant {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (g : (Fin n → F) ≃ₗ[F] (Fin n → F)) (i : Fin (n - 1)) :
    heckeOp (F := F) i ∘ₗ flagPullback g = flagPullback g ∘ₗ heckeOp (F := F) i := by
  ext f V
  simp only [LinearMap.comp_apply, heckeOp, flagPullback, LinearMap.coe_mk, AddHom.coe_mk]
  apply Finset.sum_bij (fun W _ => flagAction g W)
  · intro W hW
    rw [mem_adjFinset] at hW ⊢
    exact (adjFlag_flagAction g i V W).mpr hW
  · intro W1 _ W2 _ heq
    have := congrArg (flagAction g.symm) heq
    rwa [flagAction_apply_symm, flagAction_apply_symm] at this
  · intro U hU
    refine ⟨flagAction g.symm U, ?_, flagAction_symm_apply g U⟩
    rw [mem_adjFinset] at hU ⊢
    have h1 : AdjFlag i (flagAction g V) (flagAction g (flagAction g.symm U)) := by
      rwa [flagAction_symm_apply]
    exact (adjFlag_flagAction g i V (flagAction g.symm U)).mp h1
  · intro _ _; rfl

-- Helper: strict inclusion of submodules implies exists element in larger not in smaller
private lemma exists_mem_not_mem_of_finrank_lt {F : Type*} [Field F] {n : ℕ}
    {A B : Submodule F (Fin n → F)} (hle : A ≤ B)
    (hlt : Module.finrank F A < Module.finrank F B) :
    ∃ v ∈ B, v ∉ A := by
  by_contra h
  push_neg at h
  have heq : A = B := le_antisymm hle (fun v hv => h v hv)
  rw [heq] at hlt
  exact lt_irrefl _ hlt

-- Helper: span of singleton is ≤ A iff element is in A
private lemma span_singleton_le {F : Type*} [Field F] {n : ℕ}
    {A : Submodule F (Fin n → F)} {v : Fin n → F} (hv : v ∈ A) :
    Submodule.span F {v} ≤ A :=
  Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv)

-- Helper: finrank of span of a nonzero vector is 1
private lemma my_finrank_span_singleton {F : Type*} [Field F] {n : ℕ} {v : Fin n → F} (hv : v ≠ 0) :
    Module.finrank F (Submodule.span F {v}) = 1 := by
  rw [LinearEquiv.finrank_eq (LinearEquiv.toSpanNonzeroSingleton F (Fin n → F) v hv).symm,
    Module.finrank_self]

-- Helper: finrank (A ⊔ F ∙ v) = finrank A + 1 when v ∉ A
private lemma finrank_sup_span_singleton {F : Type*} [Field F] {n : ℕ}
    (A : Submodule F (Fin n → F)) {v : Fin n → F} (hv : v ∉ A) :
    Module.finrank F ↥(A ⊔ Submodule.span F {v}) = Module.finrank F A + 1 := by
  have huniq : ∀ (a1 a2 : A) (c1 c2 : F), (a1 : Fin n → F) + c1 • v = a2 + c2 • v → a1 = a2 ∧ c1 = c2 := by
    intro a1 a2 c1 c2 heq
    have hc : c1 = c2 := by
      by_contra hne
      have hsub : (c1 - c2) • v = (a2 : Fin n → F) - a1 := by
        ext j
        have hj := congrFun heq j
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
        calc (c1 - c2) * v j = (a1.1 j + c1 * v j) - c2 * v j - a1.1 j := by ring
          _ = (a2.1 j + c2 * v j) - c2 * v j - a1.1 j := by rw [hj]
          _ = a2.1 j - a1.1 j := by ring
      have hvA : v ∈ A := by
        have h1 := A.smul_mem (c1 - c2)⁻¹ (A.sub_mem a2.2 a1.2)
        rw [← hsub, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at h1
        exact h1
      exact hv hvA
    subst hc
    exact ⟨Subtype.ext (add_right_cancel heq), rfl⟩
  let f : (A × F) →ₗ[F] ↥(A ⊔ Submodule.span F {v}) :=
    { toFun := fun p => ⟨(p.1 : Fin n → F) + p.2 • v,
        Submodule.add_mem _ (Submodule.mem_sup_left p.1.2)
          (Submodule.mem_sup_right (Submodule.smul_mem _ p.2 (Submodule.mem_span_singleton_self v)))⟩
      map_add' := fun p q => Subtype.ext (by ext i; simp [add_smul]; ring)
      map_smul' := fun r p => Subtype.ext (by ext i; simp [smul_add, smul_smul]) }
  let e : (A × F) ≃ₗ[F] ↥(A ⊔ Submodule.span F {v}) :=
    LinearEquiv.ofBijective f
      ⟨fun p q h => by
        have h1 := huniq p.1 q.1 p.2 q.2 (congrArg Subtype.val h)
        exact Prod.ext h1.1 h1.2,
       fun ⟨x, hx⟩ => by
        rw [Submodule.mem_sup] at hx
        rcases hx with ⟨a, ha, _, hspan, rfl⟩
        rw [Submodule.mem_span_singleton] at hspan
        rcases hspan with ⟨c, rfl⟩
        exact ⟨(⟨a, ha⟩, c), rfl⟩⟩
  obtain ⟨s, _, hspan, hli⟩ := exists_linearIndependent F (Set.univ : Set ↥A)
  let bA : Module.Basis s F ↥A := Module.Basis.mk hli (by
    rw [Subtype.range_coe_subtype, Set.setOf_mem_eq, hspan, Submodule.span_univ])
  haveI : Module.Free F ↥A := Module.Free.of_basis bA
  rw [← LinearEquiv.finrank_eq e, Module.finrank_prod, Module.finrank_self]

-- Helper: if A ≤ B and finrank A = finrank B, then A = B
private lemma eq_of_le_of_finrank_eq {F : Type*} [Field F] {n : ℕ}
    {A B : Submodule F (Fin n → F)} (hle : A ≤ B)
    (heq : Module.finrank F A = Module.finrank F B) : A = B := by
  by_contra hne
  have hnot : ¬ (B ≤ A) := fun h => hne (le_antisymm hle h)
  obtain ⟨v, hvB, hvA⟩ : ∃ v ∈ B, v ∉ A := by
    by_contra h; push_neg at h; exact hnot h
  have hle' : A ⊔ Submodule.span F {v} ≤ B := sup_le hle (span_singleton_le hvB)
  have hfr := Submodule.finrank_mono hle'
  rw [finrank_sup_span_singleton A hvA, heq] at hfr
  omega

-- Helper: card (adjFinset i V) = Fintype.card F
private lemma card_adjFinset {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (i : Fin (n - 1)) (V : CompleteFlag F n) :
    (adjFinset i V).card = Fintype.card F := by
  let k0 : Fin (n + 1) := ⟨i.val, by omega⟩
  let k1 : Fin (n + 1) := ⟨i.val + 1, by omega⟩
  let k2 : Fin (n + 1) := ⟨i.val + 2, by omega⟩
  let A := V.subspace k0
  let B := V.subspace k1
  let C := V.subspace k2
  have hAB : A ≤ B := V.mono (by simp [k0, k1, Fin.le_def])
  have hBC : B ≤ C := V.mono (by simp [k1, k2, Fin.le_def])
  have hfrA : Module.finrank F A = i.val := V.finrank_eq k0
  have hfrB : Module.finrank F B = i.val + 1 := V.finrank_eq k1
  have hfrC : Module.finrank F C = i.val + 2 := V.finrank_eq k2
  obtain ⟨v1, hv1B, hv1A⟩ := exists_mem_not_mem_of_finrank_lt hAB (by omega)
  obtain ⟨v2, hv2C, hv2B⟩ := exists_mem_not_mem_of_finrank_lt hBC (by omega)
  have hB_eq : A ⊔ Submodule.span F {v1} = B := by
    apply eq_of_le_of_finrank_eq
    · exact sup_le hAB (span_singleton_le hv1B)
    · rw [finrank_sup_span_singleton A hv1A, hfrA, hfrB]
  have hC_eq : B ⊔ Submodule.span F {v2} = C := by
    apply eq_of_le_of_finrank_eq
    · exact sup_le hBC (span_singleton_le hv2C)
    · rw [finrank_sup_span_singleton B hv2B, hfrB, hfrC]
  -- Define map F → CompleteFlag F n sending c ↦ flag replacing step k1 with A ⊔ F ∙ (c • v1 + v2)
  let U : F → Submodule F (Fin n → F) := fun c => A ⊔ Submodule.span F {c • v1 + v2}
  have hU_notA : ∀ c : F, c • v1 + v2 ∉ A := by
    intro c hmem
    have hmemB : c • v1 + v2 ∈ B := hAB hmem
    have hcv1B : c • v1 ∈ B := B.smul_mem c hv1B
    have : v2 ∈ B := by
      have := B.sub_mem hmemB hcv1B
      simpa using this
    exact hv2B this
  have hU_fr : ∀ c : F, Module.finrank F (U c) = i.val + 1 := fun c => by
    rw [finrank_sup_span_singleton A (hU_notA c), hfrA]
  have hU_leC : ∀ c : F, U c ≤ C := fun c =>
    sup_le (hAB.trans hBC) (span_singleton_le
      (C.add_mem (C.smul_mem c (hBC hv1B)) hv2C))
  have hU_neB : ∀ c : F, U c ≠ B := by
    intro c heq
    have hmem : c • v1 + v2 ∈ B := by
      rw [← heq]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    have : v2 ∈ B := by
      have := B.sub_mem hmem (B.smul_mem c hv1B)
      simpa using this
    exact hv2B this
  let mkFlag : F → CompleteFlag F n := fun c =>
    { subspace := fun k => if k.val = i.val + 1 then U c else V.subspace k
      mono := by
        intro j k hjk
        by_cases hj : j.val = i.val + 1
        · by_cases hk : k.val = i.val + 1
          · simp [hj, hk]
          · simp only [hj, hk, ite_true, ite_false]
            have hk2 : k2 ≤ k := by simp [k2, Fin.le_def]; omega
            exact (hU_leC c).trans (V.mono hk2)
        · by_cases hk : k.val = i.val + 1
          · simp only [hj, hk, ite_true, ite_false]
            have hj0 : j ≤ k0 := by simp [k0, Fin.le_def]; omega
            exact (V.mono hj0).trans le_sup_left
          · simp only [hj, hk, ite_false]
            exact V.mono hjk
      finrank_eq := by
        intro k
        by_cases hk : k.val = i.val + 1
        · rw [if_pos hk, hk]; exact hU_fr c
        · rw [if_neg hk]; exact V.finrank_eq k }
  symm
  apply Finset.card_bij (fun c _ => mkFlag c)
  · intro c _
    rw [mem_adjFinset]
    refine ⟨fun k hk => by simp [mkFlag, hk], ?_⟩
    simp only [mkFlag, ite_true]
    exact (hU_neB c).symm
  · intro c1 _ c2 _ heq
    have hUeq : U c1 = U c2 := by
      have := congrArg (fun W : CompleteFlag F n => W.subspace k1) heq
      simpa [mkFlag, k1] using this
    have hmem : c1 • v1 + v2 ∈ U c2 := by
      rw [← hUeq]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    rw [Submodule.mem_sup] at hmem
    rcases hmem with ⟨u, huA, _, hspan, hsum⟩
    rw [Submodule.mem_span_singleton] at hspan
    rcases hspan with ⟨t, rfl⟩
    -- u + t • (c2 • v1 + v2) = c1 • v1 + v2
    have hv2_in_B : (1 - t) • v2 ∈ B := by
      have h1 : (1 - t) • v2 = u + (t * c2 - c1) • v1 := by
        have hsub : (u + t • (c2 • v1 + v2)) - (c1 • v1 + v2) = 0 := sub_eq_zero.mpr hsum
        rw [smul_add, smul_smul] at hsub
        -- rearrange
        ext j
        have hj := congrFun hsub j
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hj ⊢
        calc (1 - t) * v2 j = (u j + (t * c2 - c1) * v1 j) - (u j + (t * c2 * v1 j + t * v2 j) - (c1 * v1 j + v2 j)) := by ring
          _ = u j + (t * c2 - c1) * v1 j := by rw [hj, sub_zero]
      rw [h1]
      exact B.add_mem (hAB huA) (B.smul_mem _ hv1B)
    have ht1 : t = 1 := by
      by_contra ht
      have hne : 1 - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
      have : v2 ∈ B := by
        have := B.smul_mem (1 - t)⁻¹ hv2_in_B
        rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at this
      exact hv2B this
    subst ht1
    have hdiff : (c1 - c2) • v1 ∈ A := by
      have h1 : (c1 - c2) • v1 = u := by
        ext j
        have hj := congrFun hsum j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_smul] at hj ⊢
        calc (c1 - c2) * v1 j = (c1 * v1 j + v2 j) - (c2 * v1 j + v2 j) := by ring
          _ = (u j + (c2 * v1 j + v2 j)) - (c2 * v1 j + v2 j) := by rw [← hj]
          _ = u j := by ring
      rw [h1]
      exact huA
    by_contra hne
    have hsub_ne : c1 - c2 ≠ 0 := sub_ne_zero.mpr hne
    have : v1 ∈ A := by
      have := A.smul_mem (c1 - c2)⁻¹ hdiff
      rwa [smul_smul, inv_mul_cancel₀ hsub_ne, one_smul] at this
    exact hv1A this
  · intro W hW
    rw [mem_adjFinset] at hW
    have hWA : A ≤ W.subspace k1 := by
      have h1 : V.subspace k0 = W.subspace k0 := hW.1 k0 (by simp [k0])
      rw [show A = V.subspace k0 from rfl, h1]
      exact W.mono (by simp [k0, k1, Fin.le_def])
    have hWC : W.subspace k1 ≤ C := by
      have h1 : V.subspace k2 = W.subspace k2 := hW.1 k2 (by simp [k2])
      rw [show C = V.subspace k2 from rfl, h1]
      exact W.mono (by simp [k1, k2, Fin.le_def])
    have hW_not_le_B : ¬ (W.subspace k1 ≤ B) := by
      intro hle
      exact hW.2 (eq_of_le_of_finrank_eq hle (by rw [W.finrank_eq k1, hfrB])).symm
    obtain ⟨w, hwW, hwB⟩ : ∃ w ∈ W.subspace k1, w ∉ B := by
      by_contra h; push_neg at h; exact hW_not_le_B h
    have hwC : w ∈ C := hWC hwW
    rw [← hC_eq, Submodule.mem_sup] at hwC
    rcases hwC with ⟨b, hbB, _, hspan2, rfl⟩
    rw [Submodule.mem_span_singleton] at hspan2
    rcases hspan2 with ⟨t, rfl⟩
    have ht0 : t ≠ 0 := by
      intro ht; subst ht; simp [hbB] at hwB
    rw [← hB_eq, Submodule.mem_sup] at hbB
    rcases hbB with ⟨u, huA, _, hspan1, rfl⟩
    rw [Submodule.mem_span_singleton] at hspan1
    rcases hspan1 with ⟨s, rfl⟩
    let c : F := t⁻¹ * s
    refine ⟨c, Finset.mem_univ c, ?_⟩
    apply CompleteFlag.ext
    intro k
    by_cases hk : k.val = i.val + 1
    · have hk_eq : k = k1 := Fin.ext hk
      subst hk_eq
      simp only [mkFlag, k1, ite_true]
      apply eq_of_le_of_finrank_eq
      · refine sup_le hWA (span_singleton_le ?_)
        have h1 : c • v1 + v2 = t⁻¹ • ((u + s • v1 + t • v2) - u) := by
          ext j
          simp only [c, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          calc t⁻¹ * s * v1 j + v2 j
              = t⁻¹ * (s * v1 j + t * v2 j) := by rw [mul_add, ← mul_assoc, inv_mul_cancel_left₀ ht0]
            _ = t⁻¹ * (u j + s * v1 j + t * v2 j - u j) := by ring
        rw [h1]
        exact (W.subspace k1).smul_mem t⁻¹ ((W.subspace k1).sub_mem hwW (hWA huA))
      · rw [hU_fr c, W.finrank_eq k1]
    · simp only [mkFlag, hk, ite_false]
      exact hW.1 k hk

-- Part 1.2: Quadratic relation T_i^2 = (q - 1) T_i + q * 1
private lemma heckeOp_sq {F : Type*} [Field F] [Fintype F] {n : ℕ} (i : Fin (n - 1)) :
    heckeOp (F := F) i * heckeOp (F := F) i =
      ((Fintype.card F : ℤ) - 1) • heckeOp (F := F) i +
        (Fintype.card F : ℤ) • (1 : Module.End ℤ (CompleteFlag F n → ℤ)) := by
  classical
  ext f V
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, heckeOp, LinearMap.coe_mk, AddHom.coe_mk]
  -- For W ∈ adjFinset i V, adjFinset i W = insert V ((adjFinset i V).erase W)
  have hadj_eq : ∀ W ∈ adjFinset i V,
      adjFinset i W = insert V ((adjFinset i V).erase W) := by
    intro W hW
    rw [mem_adjFinset] at hW
    ext U
    simp only [mem_adjFinset, Finset.mem_insert, Finset.mem_erase]
    constructor
    · intro hWU
      by_cases hUV : U = V
      · exact Or.inl hUV
      · refine Or.inr ⟨fun hUW => hWU.2 (by rw [hUW]), ?_⟩
        refine ⟨fun k hk => (hW.1 k hk).trans (hWU.1 k hk), ?_⟩
        intro heq
        apply hUV
        apply CompleteFlag.ext
        intro k
        by_cases hk : k.val = i.val + 1
        · have hk_eq : k = ⟨i.val + 1, by omega⟩ := Fin.ext hk
          rw [hk_eq, heq]
        · exact ((hW.1 k hk).trans (hWU.1 k hk)).symm
    · rintro (rfl | ⟨hUW, hVU⟩)
      · exact AdjFlag.symm hW
      · refine ⟨fun k hk => (hW.1 k hk).symm.trans (hVU.1 k hk), ?_⟩
        intro heq
        apply hUW
        apply CompleteFlag.ext
        intro k
        by_cases hk : k.val = i.val + 1
        · have hk_eq : k = ⟨i.val + 1, by omega⟩ := Fin.ext hk
          rw [hk_eq, heq]
        · exact ((hW.1 k hk).symm.trans (hVU.1 k hk)).symm
  have hsum : ∑ W ∈ adjFinset i V, ∑ U ∈ adjFinset i W, f U =
      ∑ W ∈ adjFinset i V, (f V + (∑ U ∈ adjFinset i V, f U) - f W) := by
    apply Finset.sum_congr rfl
    intro W hW
    rw [hadj_eq W hW]
    have hVnot : V ∉ (adjFinset i V).erase W := by
      intro hmem
      have hVV := (mem_adjFinset i V V).mp (Finset.mem_of_mem_erase hmem)
      exact hVV.2 rfl
    rw [Finset.sum_insert hVnot]
    have herase := Finset.add_sum_erase (adjFinset i V) f hW
    omega
  rw [hsum, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
    card_adjFinset i V]
  simp only [nsmul_eq_mul]
  ring

-- Part 1.3: Far commutation T_i T_j = T_j T_i when i + 1 < j
private lemma heckeOp_comm_far {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (i j : Fin (n - 1)) (hij : i.val + 1 < j.val) :
    heckeOp (F := F) i * heckeOp (F := F) j = heckeOp (F := F) j * heckeOp (F := F) i := by
  ext f V
  simp only [Module.End.mul_apply, heckeOp, LinearMap.coe_mk, AddHom.coe_mk]
  have hcollapse : ∀ (a b : Fin (n - 1)),
      ∑ W ∈ adjFinset a V, ∑ U ∈ adjFinset b W, f U =
      ∑ p ∈ (adjFinset a V).sigma (fun W => adjFinset b W), f p.2 := by
    intro a b
    rw [Finset.sum_sigma']
  rw [hcollapse i j, hcollapse j i]
  have mkMid : ∀ (a b : Fin (n - 1)), a.val + 1 ≠ b.val → b.val + 1 ≠ a.val → a ≠ b →
      ∀ (W U : CompleteFlag F n), AdjFlag a V W → AdjFlag b W U →
      ∃ W' : CompleteFlag F n, AdjFlag b V W' ∧ AdjFlag a W' U ∧
        ∀ k : Fin (n + 1), W'.subspace k = if k.val = b.val + 1 then U.subspace k else V.subspace k := by
    intro a b hab hba hne W U hVW hWU
    let W' : CompleteFlag F n :=
      { subspace := fun k => if k.val = b.val + 1 then U.subspace k else V.subspace k
        mono := by
          intro x y hxy
          by_cases hx : x.val = b.val + 1
          · by_cases hy : y.val = b.val + 1
            · simp only [hx, hy, ite_true]; exact U.mono hxy
            · simp only [hx, hy, ite_true, ite_false]
              let km : Fin (n + 1) := ⟨b.val + 2, by omega⟩
              have hxm : x ≤ km := by simp [km, Fin.le_def]; omega
              have hmy : km ≤ y := by simp [km, Fin.le_def]; omega
              have hma : km.val ≠ a.val + 1 := by simp [km]; omega
              have hmb : km.val ≠ b.val + 1 := by simp [km]
              exact (U.mono hxm).trans (by rw [← hWU.1 km hmb, ← hVW.1 km hma]; exact V.mono hmy)
          · by_cases hy : y.val = b.val + 1
            · simp only [hx, hy, ite_true, ite_false]
              let km : Fin (n + 1) := ⟨b.val, by omega⟩
              have hxm : x ≤ km := by simp [km, Fin.le_def]; omega
              have hmy : km ≤ y := by simp [km, Fin.le_def]; omega
              have hma : km.val ≠ a.val + 1 := by simp [km]; omega
              have hmb : km.val ≠ b.val + 1 := by simp [km]
              exact (V.mono hxm).trans (by rw [hVW.1 km hma, hWU.1 km hmb]; exact U.mono hmy)
            · simp only [hx, hy, ite_false]
              exact V.mono hxy
        finrank_eq := by
          intro k
          by_cases hk : k.val = b.val + 1
          · rw [if_pos hk]; exact U.finrank_eq k
          · rw [if_neg hk]; exact V.finrank_eq k }
    refine ⟨W', ?_, ?_, fun _ => rfl⟩
    · refine ⟨fun k hk => by simp [W', hk], ?_⟩
      simp only [W', ite_true]
      have hba' : b.val + 1 ≠ a.val + 1 := fun h => hne (Fin.ext (by omega))
      rw [hVW.1 ⟨b.val + 1, by omega⟩ hba']
      exact hWU.2
    · refine ⟨fun k hk => ?_, ?_⟩
      · by_cases hkb : k.val = b.val + 1
        · simp [W', hkb]
        · simp only [W', hkb, ite_false]
          exact (hVW.1 k hk).trans (hWU.1 k hkb)
      · have hab' : a.val + 1 ≠ b.val + 1 := fun h => hne (Fin.ext (by omega))
        simp only [W', hab', ite_false]
        rw [← hWU.1 ⟨a.val + 1, by omega⟩ hab']
        exact hVW.2
  have hne_ij : i ≠ j := fun h => by subst h; omega
  apply Finset.sum_bij (fun p hp =>
    let h1 := (mem_adjFinset i V p.1).mp (Finset.mem_sigma.mp hp).1
    let h2 := (mem_adjFinset j p.1 p.2).mp (Finset.mem_sigma.mp hp).2
    ⟨(mkMid i j (by omega) (by omega) hne_ij p.1 p.2 h1 h2).choose, p.2⟩)
  · intro p hp
    have h1 := (mem_adjFinset i V p.1).mp (Finset.mem_sigma.mp hp).1
    have h2 := (mem_adjFinset j p.1 p.2).mp (Finset.mem_sigma.mp hp).2
    have hspec := (mkMid i j (by omega) (by omega) hne_ij p.1 p.2 h1 h2).choose_spec
    exact Finset.mem_sigma.mpr ⟨(mem_adjFinset j V _).mpr hspec.1, (mem_adjFinset i _ p.2).mpr hspec.2.1⟩
  · intro p1 hp1 p2 hp2 heq
    have hU : p1.2 = p2.2 := congrArg Sigma.snd heq
    have hW1_1 := (mem_adjFinset i V p1.1).mp (Finset.mem_sigma.mp hp1).1
    have hW1_2 := (mem_adjFinset j p1.1 p1.2).mp (Finset.mem_sigma.mp hp1).2
    have hW2_1 := (mem_adjFinset i V p2.1).mp (Finset.mem_sigma.mp hp2).1
    have hW2_2 := (mem_adjFinset j p2.1 p2.2).mp (Finset.mem_sigma.mp hp2).2
    have hW : p1.1 = p2.1 := by
      apply CompleteFlag.ext
      intro k
      by_cases hki : k.val = i.val + 1
      · have hkj : k.val ≠ j.val + 1 := by omega
        rw [hW1_2.1 k hkj, hU, ← hW2_2.1 k hkj]
      · rw [← hW1_1.1 k hki, hW2_1.1 k hki]
    cases p1; cases p2; simp at hW hU; subst hW; subst hU; rfl
  · intro q hq
    have h1 := (mem_adjFinset j V q.1).mp (Finset.mem_sigma.mp hq).1
    have h2 := (mem_adjFinset i q.1 q.2).mp (Finset.mem_sigma.mp hq).2
    obtain ⟨W, hVW, hWU, hWspec⟩ := mkMid j i (by omega) (by omega) hne_ij.symm q.1 q.2 h1 h2
    refine ⟨⟨W, q.2⟩, Finset.mem_sigma.mpr ⟨(mem_adjFinset i V W).mpr hVW, (mem_adjFinset j W q.2).mpr hWU⟩, ?_⟩
    have hspec := (mkMid i j (by omega) (by omega) hne_ij W q.2 hVW hWU).choose_spec
    rcases q with ⟨q1, q2⟩
    refine Sigma.ext ?_ HEq.rfl
    apply CompleteFlag.ext
    intro k
    rw [hspec.2.2 k]
    by_cases hkj : k.val = j.val + 1
    · simp only [hkj, ite_true]
      have hki : k.val ≠ i.val + 1 := by omega
      exact (h2.1 k hki).symm
    · simp only [hkj, ite_false]
      exact h1.1 k hkj
  · intro _ _; rfl

-- Helper for braid relation: inf of two distinct (i+2)-subspaces inside (i+3)-subspace has finrank i+1
private lemma finrank_inf_of_ne {F : Type*} [Field F] {n : ℕ}
    {B1 B2 C : Submodule F (Fin n → F)} {d : ℕ}
    (h1C : B1 ≤ C) (h2C : B2 ≤ C) (hne : B1 ≠ B2)
    (hfr1 : Module.finrank F B1 = d + 1) (hfr2 : Module.finrank F B2 = d + 1)
    (hfrC : Module.finrank F C = d + 2) :
    Module.finrank F ↥(B1 ⊓ B2) = d := by
  have hnotle : ¬ (B2 ≤ B1) := fun hle => hne (eq_of_le_of_finrank_eq hle (by omega)).symm
  obtain ⟨v, hv2, hv1⟩ : ∃ v ∈ B2, v ∉ B1 := by
    by_contra h; push_neg at h; exact hnotle h
  have hC_eq : B1 ⊔ Submodule.span F {v} = C :=
    eq_of_le_of_finrank_eq (sup_le h1C (span_singleton_le (h2C hv2)))
      (by rw [finrank_sup_span_singleton B1 hv1, hfr1, hfrC])
  have hB2_eq : (B1 ⊓ B2) ⊔ Submodule.span F {v} = B2 := by
    apply le_antisymm (sup_le inf_le_right (span_singleton_le hv2))
    intro x hx2
    have hxC : x ∈ B1 ⊔ Submodule.span F {v} := hC_eq ▸ h2C hx2
    rw [Submodule.mem_sup] at hxC ⊢
    rcases hxC with ⟨b1, hb1, y, hy, rfl⟩
    rw [Submodule.mem_span_singleton] at hy
    rcases hy with ⟨c, rfl⟩
    have hb1_in_B2 : b1 ∈ B2 := by
      have := B2.sub_mem hx2 (B2.smul_mem c hv2)
      simpa using this
    exact ⟨b1, ⟨hb1, hb1_in_B2⟩, c • v, Submodule.smul_mem _ c (Submodule.mem_span_singleton_self v), rfl⟩
  have hv_not_inf : v ∉ B1 ⊓ B2 := fun h => hv1 h.1
  have hfr := finrank_sup_span_singleton (B1 ⊓ B2) hv_not_inf
  rw [hB2_eq, hfr2] at hfr
  omega

-- Helper for braid relation: sup of two distinct (i+1)-subspaces containing i-subspace has finrank i+2
private lemma finrank_sup_of_ne {F : Type*} [Field F] {n : ℕ}
    {A1 A2 D : Submodule F (Fin n → F)} {d : ℕ}
    (hD1 : D ≤ A1) (hD2 : D ≤ A2) (hne : A1 ≠ A2)
    (hfr1 : Module.finrank F A1 = d + 1) (hfr2 : Module.finrank F A2 = d + 1)
    (hfrD : Module.finrank F D = d) :
    Module.finrank F ↥(A1 ⊔ A2) = d + 2 := by
  have hnotle : ¬ (A2 ≤ A1) := fun hle => hne (eq_of_le_of_finrank_eq hle (by omega)).symm
  obtain ⟨v, hv2, hv1⟩ : ∃ v ∈ A2, v ∉ A1 := by
    by_contra h; push_neg at h; exact hnotle h
  have hvD : v ∉ D := fun h => hv1 (hD1 h)
  have hA2_eq : D ⊔ Submodule.span F {v} = A2 :=
    eq_of_le_of_finrank_eq (sup_le hD2 (span_singleton_le hv2))
      (by rw [finrank_sup_span_singleton D hvD, hfrD, hfr2])
  have hsup_eq : A1 ⊔ A2 = A1 ⊔ Submodule.span F {v} := by
    rw [← hA2_eq, ← sup_assoc, sup_eq_left.mpr hD1]
  rw [hsup_eq, finrank_sup_span_singleton A1 hv1, hfr1]

-- Part 1.4: Braid relation T_i T_{i+1} T_i = T_{i+1} T_i T_{i+1}
private lemma heckeOp_braid {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (i j : Fin (n - 1)) (hij : j.val = i.val + 1) :
    heckeOp (F := F) i * heckeOp (F := F) j * heckeOp (F := F) i =
      heckeOp (F := F) j * heckeOp (F := F) i * heckeOp (F := F) j := by
  ext f V
  simp only [Module.End.mul_apply, heckeOp, LinearMap.coe_mk, AddHom.coe_mk]
  have hcollapse : ∀ (a b c : Fin (n - 1)),
      ∑ W1 ∈ adjFinset a V, ∑ W2 ∈ adjFinset b W1, ∑ U ∈ adjFinset c W2, f U =
      ∑ p ∈ ((adjFinset a V).sigma (fun W1 => adjFinset b W1)).sigma (fun q => adjFinset c q.2), f p.2 := by
    intro a b c
    rw [Finset.sum_sigma', Finset.sum_sigma']
  rw [hcollapse i j i, hcollapse j i j]
  let k0 : Fin (n + 1) := ⟨i.val, by omega⟩
  let k1 : Fin (n + 1) := ⟨i.val + 1, by omega⟩
  let k2 : Fin (n + 1) := ⟨i.val + 2, by omega⟩
  let k3 : Fin (n + 1) := ⟨i.val + 3, by omega⟩
  -- Given a valid (i, j, i) path V -i- W1 -j- W2 -i- U, construct (W1', W2') for (j, i, j)
  have fwd : ∀ (W1 W2 U : CompleteFlag F n),
      AdjFlag i V W1 → AdjFlag j W1 W2 → AdjFlag i W2 U →
      ∃ W1' W2' : CompleteFlag F n,
        AdjFlag j V W1' ∧ AdjFlag i W1' W2' ∧ AdjFlag j W2' U ∧
        W1'.subspace k2 = V.subspace k1 ⊔ U.subspace k1 ∧
        W2'.subspace k2 = V.subspace k1 ⊔ U.subspace k1 := by
    intro W1 W2 U h1 h2 h3
    have hV0_U0 : V.subspace k0 = U.subspace k0 := by
      rw [h1.1 k0 (by simp [k0]), h2.1 k0 (by simp [k0]; omega), h3.1 k0 (by simp [k0])]
    have hV3_U3 : V.subspace k3 = U.subspace k3 := by
      rw [h1.1 k3 (by simp [k3]), h2.1 k3 (by simp [k3]; omega), h3.1 k3 (by simp [k3])]
    have hB_ne : V.subspace k2 ≠ U.subspace k2 := by
      have hV2 : V.subspace k2 = W1.subspace k2 := h1.1 k2 (by simp [k2])
      have hU2 : W2.subspace k2 = U.subspace k2 := h3.1 k2 (by simp [k2])
      rw [hV2, ← hU2]
      have hk2j : k2 = ⟨j.val + 1, by omega⟩ := Fin.ext (by simp [k2]; omega)
      rw [hk2j]
      exact h2.2
    have hW1_eq_inf : W1.subspace k1 = V.subspace k2 ⊓ U.subspace k2 := by
      have hle1 : W1.subspace k1 ≤ V.subspace k2 := by
        rw [h1.1 k2 (by simp [k2])]; exact W1.mono (by simp [k1, k2, Fin.le_def])
      have hle2 : W1.subspace k1 ≤ U.subspace k2 := by
        rw [h2.1 k1 (by simp [k1]; omega), ← h3.1 k2 (by simp [k2])]
        exact W2.mono (by simp [k1, k2, Fin.le_def])
      apply eq_of_le_of_finrank_eq (le_inf hle1 hle2)
      rw [W1.finrank_eq k1]
      symm
      exact finrank_inf_of_ne (V.mono (by simp [k2, k3, Fin.le_def]))
        (hV3_U3 ▸ U.mono (by simp [k2, k3, Fin.le_def])) hB_ne
        (V.finrank_eq k2) (U.finrank_eq k2) (V.finrank_eq k3)
    have hA_ne : V.subspace k1 ≠ U.subspace k1 := by
      intro heq
      have hle : V.subspace k1 ≤ V.subspace k2 ⊓ U.subspace k2 :=
        le_inf (V.mono (by simp [k1, k2, Fin.le_def])) (heq ▸ U.mono (by simp [k1, k2, Fin.le_def]))
      have hVW1 : V.subspace k1 = W1.subspace k1 := by
        rw [hW1_eq_inf]
        exact eq_of_le_of_finrank_eq hle (by rw [V.finrank_eq k1, ← hW1_eq_inf, W1.finrank_eq k1])
      exact h1.2 hVW1
    have hsup_fr : Module.finrank F ↥(V.subspace k1 ⊔ U.subspace k1) = i.val + 2 :=
      finrank_sup_of_ne (V.mono (by simp [k0, k1, Fin.le_def]))
        (hV0_U0 ▸ U.mono (by simp [k0, k1, Fin.le_def])) hA_ne
        (V.finrank_eq k1) (U.finrank_eq k1) (V.finrank_eq k0)
    have hsup_ne_V2 : V.subspace k1 ⊔ U.subspace k1 ≠ V.subspace k2 := by
      intro heq
      have hU1_le_V2 : U.subspace k1 ≤ V.subspace k2 := le_sup_right.trans heq.le
      have hU1_le_inf : U.subspace k1 ≤ V.subspace k2 ⊓ U.subspace k2 :=
        le_inf hU1_le_V2 (U.mono (by simp [k1, k2, Fin.le_def]))
      have hW2_eq_U1 : W2.subspace k1 = U.subspace k1 := by
        rw [← h2.1 k1 (by simp [k1]; omega), hW1_eq_inf]
        exact (eq_of_le_of_finrank_eq hU1_le_inf
          (by rw [U.finrank_eq k1, ← hW1_eq_inf, W1.finrank_eq k1])).symm
      exact h3.2 hW2_eq_U1
    have hsup_ne_U2 : V.subspace k1 ⊔ U.subspace k1 ≠ U.subspace k2 := by
      intro heq
      have hV1_le_U2 : V.subspace k1 ≤ U.subspace k2 := le_sup_left.trans heq.le
      have hV1_le_inf : V.subspace k1 ≤ V.subspace k2 ⊓ U.subspace k2 :=
        le_inf (V.mono (by simp [k1, k2, Fin.le_def])) hV1_le_U2
      have hV1_eq_W1 : V.subspace k1 = W1.subspace k1 := by
        rw [hW1_eq_inf]
        exact eq_of_le_of_finrank_eq hV1_le_inf
          (by rw [V.finrank_eq k1, ← hW1_eq_inf, W1.finrank_eq k1])
      exact h1.2 hV1_eq_W1
    have hsup_le_V3 : V.subspace k1 ⊔ U.subspace k1 ≤ V.subspace k3 :=
      sup_le (V.mono (by simp [k1, k3, Fin.le_def])) (hV3_U3 ▸ U.mono (by simp [k1, k3, Fin.le_def]))
    let Y := V.subspace k1 ⊔ U.subspace k1
    let W1' : CompleteFlag F n :=
      { subspace := fun k => if k.val = i.val + 2 then Y else V.subspace k
        mono := by
          intro a b hab
          by_cases ha : a.val = i.val + 2
          · by_cases hb : b.val = i.val + 2
            · simp [ha, hb]
            · simp only [ha, hb, ite_true, ite_false]
              exact hsup_le_V3.trans (V.mono (by simp [k3, Fin.le_def]; omega))
          · by_cases hb : b.val = i.val + 2
            · simp only [ha, hb, ite_true, ite_false]
              exact (V.mono (by simp [k1, Fin.le_def]; omega)).trans le_sup_left
            · simp only [ha, hb, ite_false]
              exact V.mono hab
        finrank_eq := by
          intro k
          by_cases hk : k.val = i.val + 2
          · rw [if_pos hk, hk]; exact hsup_fr
          · rw [if_neg hk]; exact V.finrank_eq k }
    let W2' : CompleteFlag F n :=
      { subspace := fun k => if k.val = i.val + 2 then Y else U.subspace k
        mono := by
          intro a b hab
          by_cases ha : a.val = i.val + 2
          · by_cases hb : b.val = i.val + 2
            · simp [ha, hb]
            · simp only [ha, hb, ite_true, ite_false]
              exact (hV3_U3 ▸ hsup_le_V3).trans (U.mono (by simp [k3, Fin.le_def]; omega))
          · by_cases hb : b.val = i.val + 2
            · simp only [ha, hb, ite_true, ite_false]
              exact (U.mono (by simp [k1, Fin.le_def]; omega)).trans le_sup_right
            · simp only [ha, hb, ite_false]
              exact U.mono hab
        finrank_eq := by
          intro k
          by_cases hk : k.val = i.val + 2
          · rw [if_pos hk, hk]; exact hsup_fr
          · rw [if_neg hk]; exact U.finrank_eq k }
    refine ⟨W1', W2', ?_, ?_, ?_, by simp [W1', k2, Y], by simp [W2', k2, Y]⟩
    · refine ⟨fun k hk => by simp [W1', show k.val ≠ i.val + 2 by omega], ?_⟩
      simp only [W1', show j.val + 1 = i.val + 2 by omega, ite_true]
      exact hsup_ne_V2.symm
    · refine ⟨fun k hk => ?_, ?_⟩
      · by_cases hk2 : k.val = i.val + 2
        · simp [W1', W2', hk2]
        · simp only [W1', W2', hk2, ite_false]
          rw [h1.1 k hk, h2.1 k (by omega), h3.1 k hk]
      · simp only [W1', W2', show i.val + 1 ≠ i.val + 2 by omega, ite_false]
        exact hA_ne
    · refine ⟨fun k hk => by simp [W2', show k.val ≠ i.val + 2 by omega], ?_⟩
      simp only [W2', show j.val + 1 = i.val + 2 by omega, ite_true]
      exact hsup_ne_U2
  -- Conversely, given a valid (j, i, j) path V -j- W1' -i- W2' -j- U, construct (W1, W2) for (i, j, i)
  have bwd : ∀ (W1' W2' U : CompleteFlag F n),
      AdjFlag j V W1' → AdjFlag i W1' W2' → AdjFlag j W2' U →
      ∃ W1 W2 : CompleteFlag F n,
        AdjFlag i V W1 ∧ AdjFlag j W1 W2 ∧ AdjFlag i W2 U := by
    intro W1' W2' U h1 h2 h3
    have hV0_U0 : V.subspace k0 = U.subspace k0 := by
      rw [h1.1 k0 (by simp [k0]; omega), h2.1 k0 (by simp [k0]), h3.1 k0 (by simp [k0]; omega)]
    have hV3_U3 : V.subspace k3 = U.subspace k3 := by
      rw [h1.1 k3 (by simp [k3]; omega), h2.1 k3 (by simp [k3]), h3.1 k3 (by simp [k3]; omega)]
    have hA_ne : V.subspace k1 ≠ U.subspace k1 := by
      have hV1 : V.subspace k1 = W1'.subspace k1 := h1.1 k1 (by simp [k1]; omega)
      have hU1 : W2'.subspace k1 = U.subspace k1 := h3.1 k1 (by simp [k1]; omega)
      rw [hV1, ← hU1]
      exact h2.2
    have hW1'_eq_sup : W1'.subspace k2 = V.subspace k1 ⊔ U.subspace k1 := by
      have hge1 : V.subspace k1 ≤ W1'.subspace k2 := by
        rw [h1.1 k1 (by simp [k1]; omega)]; exact W1'.mono (by simp [k1, k2, Fin.le_def])
      have hge2 : U.subspace k1 ≤ W1'.subspace k2 := by
        rw [h2.1 k2 (by simp [k2]), ← h3.1 k1 (by simp [k1]; omega)]
        exact W2'.mono (by simp [k1, k2, Fin.le_def])
      symm
      apply eq_of_le_of_finrank_eq (sup_le hge1 hge2)
      rw [W1'.finrank_eq k2]
      exact finrank_sup_of_ne (V.mono (by simp [k0, k1, Fin.le_def]))
        (hV0_U0 ▸ U.mono (by simp [k0, k1, Fin.le_def])) hA_ne
        (V.finrank_eq k1) (U.finrank_eq k1) (V.finrank_eq k0)
    have hB_ne : V.subspace k2 ≠ U.subspace k2 := by
      intro heq
      have hge : V.subspace k1 ⊔ U.subspace k1 ≤ V.subspace k2 :=
        sup_le (V.mono (by simp [k1, k2, Fin.le_def])) (heq ▸ U.mono (by simp [k1, k2, Fin.le_def]))
      have hVW1' : V.subspace k2 = W1'.subspace k2 := by
        rw [hW1'_eq_sup]
        exact (eq_of_le_of_finrank_eq hge (by rw [← hW1'_eq_sup, W1'.finrank_eq k2, V.finrank_eq k2])).symm
      have hk2j : k2 = ⟨j.val + 1, by omega⟩ := Fin.ext (by simp [k2]; omega)
      rw [hk2j] at hVW1'
      exact h1.2 hVW1'
    have hinf_fr : Module.finrank F ↥(V.subspace k2 ⊓ U.subspace k2) = i.val + 1 :=
      finrank_inf_of_ne (V.mono (by simp [k2, k3, Fin.le_def]))
        (hV3_U3 ▸ U.mono (by simp [k2, k3, Fin.le_def])) hB_ne
        (V.finrank_eq k2) (U.finrank_eq k2) (V.finrank_eq k3)
    have hinf_ne_V1 : V.subspace k2 ⊓ U.subspace k2 ≠ V.subspace k1 := by
      intro heq
      have hV1_le_U2 : V.subspace k1 ≤ U.subspace k2 := heq.symm.le.trans inf_le_right
      have hsup_le_U2 : V.subspace k1 ⊔ U.subspace k1 ≤ U.subspace k2 :=
        sup_le hV1_le_U2 (U.mono (by simp [k1, k2, Fin.le_def]))
      have hW2'_eq_U2 : W2'.subspace k2 = U.subspace k2 := by
        rw [← h2.1 k2 (by simp [k2]), hW1'_eq_sup]
        exact eq_of_le_of_finrank_eq hsup_le_U2
          (by rw [← hW1'_eq_sup, W1'.finrank_eq k2, U.finrank_eq k2])
      have hk2j : k2 = ⟨j.val + 1, by omega⟩ := Fin.ext (by simp [k2]; omega)
      rw [hk2j] at hW2'_eq_U2
      exact h3.2 hW2'_eq_U2
    have hinf_ne_U1 : V.subspace k2 ⊓ U.subspace k2 ≠ U.subspace k1 := by
      intro heq
      have hU1_le_V2 : U.subspace k1 ≤ V.subspace k2 := heq.symm.le.trans inf_le_left
      have hsup_le_V2 : V.subspace k1 ⊔ U.subspace k1 ≤ V.subspace k2 :=
        sup_le (V.mono (by simp [k1, k2, Fin.le_def])) hU1_le_V2
      have hV2_eq_W1' : V.subspace k2 = W1'.subspace k2 := by
        rw [hW1'_eq_sup]
        exact (eq_of_le_of_finrank_eq hsup_le_V2
          (by rw [← hW1'_eq_sup, W1'.finrank_eq k2, V.finrank_eq k2])).symm
      have hk2j : k2 = ⟨j.val + 1, by omega⟩ := Fin.ext (by simp [k2]; omega)
      rw [hk2j] at hV2_eq_W1'
      exact h1.2 hV2_eq_W1'
    have hV0_le_inf : V.subspace k0 ≤ V.subspace k2 ⊓ U.subspace k2 :=
      le_inf (V.mono (by simp [k0, k2, Fin.le_def])) (hV0_U0 ▸ U.mono (by simp [k0, k2, Fin.le_def]))
    let X := V.subspace k2 ⊓ U.subspace k2
    let W1 : CompleteFlag F n :=
      { subspace := fun k => if k.val = i.val + 1 then X else V.subspace k
        mono := by
          intro a b hab
          by_cases ha : a.val = i.val + 1
          · by_cases hb : b.val = i.val + 1
            · simp [ha, hb]
            · simp only [ha, hb, ite_true, ite_false]
              exact inf_le_left.trans (V.mono (by simp [k2, Fin.le_def]; omega))
          · by_cases hb : b.val = i.val + 1
            · simp only [ha, hb, ite_true, ite_false]
              exact (V.mono (by simp [k0, Fin.le_def]; omega)).trans hV0_le_inf
            · simp only [ha, hb, ite_false]
              exact V.mono hab
        finrank_eq := by
          intro k
          by_cases hk : k.val = i.val + 1
          · rw [if_pos hk, hk]; exact hinf_fr
          · rw [if_neg hk]; exact V.finrank_eq k }
    let W2 : CompleteFlag F n :=
      { subspace := fun k => if k.val = i.val + 1 then X else U.subspace k
        mono := by
          intro a b hab
          by_cases ha : a.val = i.val + 1
          · by_cases hb : b.val = i.val + 1
            · simp [ha, hb]
            · simp only [ha, hb, ite_true, ite_false]
              exact inf_le_right.trans (U.mono (by simp [k2, Fin.le_def]; omega))
          · by_cases hb : b.val = i.val + 1
            · simp only [ha, hb, ite_true, ite_false]
              exact (U.mono (by simp [k0, Fin.le_def]; omega)).trans (hV0_U0 ▸ hV0_le_inf)
            · simp only [ha, hb, ite_false]
              exact U.mono hab
        finrank_eq := by
          intro k
          by_cases hk : k.val = i.val + 1
          · rw [if_pos hk, hk]; exact hinf_fr
          · rw [if_neg hk]; exact U.finrank_eq k }
    refine ⟨W1, W2, ?_, ?_, ?_⟩
    · refine ⟨fun k hk => by simp [W1, hk], ?_⟩
      simp only [W1, ite_true]
      exact hinf_ne_V1.symm
    · refine ⟨fun k hk => ?_, ?_⟩
      · by_cases hk1 : k.val = i.val + 1
        · simp [W1, W2, hk1]
        · simp only [W1, W2, hk1, ite_false]
          rw [h1.1 k hk, h2.1 k hk1, h3.1 k hk]
      · simp only [W1, W2, show j.val + 1 ≠ i.val + 1 by omega, ite_false]
        have hk2j : k2 = ⟨j.val + 1, by omega⟩ := Fin.ext (by simp [k2]; omega)
        rwa [← hk2j]
    · refine ⟨fun k hk => by simp [W2, hk], ?_⟩
      simp only [W2, ite_true]
      exact hinf_ne_U1
  -- Uniqueness of intermediate flags in (i,j,i) and (j,i,j) paths given endpoints (V, U)
  have uniq_iji : ∀ (W1 W2 W1b W2b U : CompleteFlag F n),
      AdjFlag i V W1 → AdjFlag j W1 W2 → AdjFlag i W2 U →
      AdjFlag i V W1b → AdjFlag j W1b W2b → AdjFlag i W2b U →
      W1 = W1b ∧ W2 = W2b := by
    intro W1 W2 W1b W2b U h1 h2 h3 h1b h2b h3b
    have hV3_U3 : V.subspace k3 = U.subspace k3 := by
      rw [h1.1 k3 (by simp [k3]), h2.1 k3 (by simp [k3]; omega), h3.1 k3 (by simp [k3])]
    have hB_ne : V.subspace k2 ≠ U.subspace k2 := by
      rw [h1.1 k2 (by simp [k2]), ← h3.1 k2 (by simp [k2])]
      have hk2j : k2 = ⟨j.val + 1, by omega⟩ := Fin.ext (by simp [k2]; omega)
      rw [hk2j]; exact h2.2
    have hinf_fr : Module.finrank F ↥(V.subspace k2 ⊓ U.subspace k2) = i.val + 1 :=
      finrank_inf_of_ne (V.mono (by simp [k2, k3, Fin.le_def]))
        (hV3_U3 ▸ U.mono (by simp [k2, k3, Fin.le_def])) hB_ne
        (V.finrank_eq k2) (U.finrank_eq k2) (V.finrank_eq k3)
    have hW1_eq : W1.subspace k1 = V.subspace k2 ⊓ U.subspace k2 := by
      apply eq_of_le_of_finrank_eq (le_inf
        (by rw [h1.1 k2 (by simp [k2])]; exact W1.mono (by simp [k1, k2, Fin.le_def]))
        (by rw [h2.1 k1 (by simp [k1]; omega), ← h3.1 k2 (by simp [k2])]; exact W2.mono (by simp [k1, k2, Fin.le_def])))
      rw [W1.finrank_eq k1, hinf_fr]
    have hW1b_eq : W1b.subspace k1 = V.subspace k2 ⊓ U.subspace k2 := by
      apply eq_of_le_of_finrank_eq (le_inf
        (by rw [h1b.1 k2 (by simp [k2])]; exact W1b.mono (by simp [k1, k2, Fin.le_def]))
        (by rw [h2b.1 k1 (by simp [k1]; omega), ← h3b.1 k2 (by simp [k2])]; exact W2b.mono (by simp [k1, k2, Fin.le_def])))
      rw [W1b.finrank_eq k1, hinf_fr]
    constructor
    · apply CompleteFlag.ext
      intro k
      by_cases hk : k.val = i.val + 1
      · have hkeq : k = k1 := Fin.ext hk
        rw [hkeq, hW1_eq, hW1b_eq]
      · rw [← h1.1 k hk, h1b.1 k hk]
    · apply CompleteFlag.ext
      intro k
      by_cases hk : k.val = i.val + 1
      · have hkeq : k = k1 := Fin.ext hk
        rw [hkeq, ← h2.1 k1 (by simp [k1]; omega), ← h2b.1 k1 (by simp [k1]; omega), hW1_eq, hW1b_eq]
      · rw [h3.1 k hk, ← h3b.1 k hk]
  have uniq_jij : ∀ (W1' W2' W1'b W2'b U : CompleteFlag F n),
      AdjFlag j V W1' → AdjFlag i W1' W2' → AdjFlag j W2' U →
      AdjFlag j V W1'b → AdjFlag i W1'b W2'b → AdjFlag j W2'b U →
      W1' = W1'b ∧ W2' = W2'b := by
    intro W1' W2' W1'b W2'b U h1 h2 h3 h1b h2b h3b
    have hV0_U0 : V.subspace k0 = U.subspace k0 := by
      rw [h1.1 k0 (by simp [k0]; omega), h2.1 k0 (by simp [k0]), h3.1 k0 (by simp [k0]; omega)]
    have hA_ne : V.subspace k1 ≠ U.subspace k1 := by
      rw [h1.1 k1 (by simp [k1]; omega), ← h3.1 k1 (by simp [k1]; omega)]
      exact h2.2
    have hsup_fr : Module.finrank F ↥(V.subspace k1 ⊔ U.subspace k1) = i.val + 2 :=
      finrank_sup_of_ne (V.mono (by simp [k0, k1, Fin.le_def]))
        (hV0_U0 ▸ U.mono (by simp [k0, k1, Fin.le_def])) hA_ne
        (V.finrank_eq k1) (U.finrank_eq k1) (V.finrank_eq k0)
    have hW1'_eq : W1'.subspace k2 = V.subspace k1 ⊔ U.subspace k1 := by
      symm
      apply eq_of_le_of_finrank_eq (sup_le
        (by rw [h1.1 k1 (by simp [k1]; omega)]; exact W1'.mono (by simp [k1, k2, Fin.le_def]))
        (by rw [h2.1 k2 (by simp [k2]), ← h3.1 k1 (by simp [k1]; omega)]; exact W2'.mono (by simp [k1, k2, Fin.le_def])))
      rw [hsup_fr, W1'.finrank_eq k2]
    have hW1'b_eq : W1'b.subspace k2 = V.subspace k1 ⊔ U.subspace k1 := by
      symm
      apply eq_of_le_of_finrank_eq (sup_le
        (by rw [h1b.1 k1 (by simp [k1]; omega)]; exact W1'b.mono (by simp [k1, k2, Fin.le_def]))
        (by rw [h2b.1 k2 (by simp [k2]), ← h3b.1 k1 (by simp [k1]; omega)]; exact W2'b.mono (by simp [k1, k2, Fin.le_def])))
      rw [hsup_fr, W1'b.finrank_eq k2]
    constructor
    · apply CompleteFlag.ext
      intro k
      by_cases hk : k.val = j.val + 1
      · have hkeq : k = k2 := Fin.ext (by simp [k2]; omega)
        rw [hkeq, hW1'_eq, hW1'b_eq]
      · rw [← h1.1 k hk, h1b.1 k hk]
    · apply CompleteFlag.ext
      intro k
      by_cases hk : k.val = j.val + 1
      · have hkeq : k = k2 := Fin.ext (by simp [k2]; omega)
        rw [hkeq, ← h2.1 k2 (by simp [k2]), ← h2b.1 k2 (by simp [k2]), hW1'_eq, hW1'b_eq]
      · rw [h3.1 k hk, ← h3b.1 k hk]
  apply Finset.sum_bij (fun p hp =>
    let hp1 := Finset.mem_sigma.mp hp
    let hp0 := Finset.mem_sigma.mp hp1.1
    let h1 := (mem_adjFinset i V p.1.1).mp hp0.1
    let h2 := (mem_adjFinset j p.1.1 p.1.2).mp hp0.2
    let h3 := (mem_adjFinset i p.1.2 p.2).mp hp1.2
    let ex := fwd p.1.1 p.1.2 p.2 h1 h2 h3
    ⟨⟨ex.choose, ex.choose_spec.choose⟩, p.2⟩)
  · intro p hp
    have hp1 := Finset.mem_sigma.mp hp
    have hp0 := Finset.mem_sigma.mp hp1.1
    have h1 := (mem_adjFinset i V p.1.1).mp hp0.1
    have h2 := (mem_adjFinset j p.1.1 p.1.2).mp hp0.2
    have h3 := (mem_adjFinset i p.1.2 p.2).mp hp1.2
    have hs := (fwd p.1.1 p.1.2 p.2 h1 h2 h3).choose_spec.choose_spec
    exact Finset.mem_sigma.mpr ⟨Finset.mem_sigma.mpr ⟨(mem_adjFinset j V _).mpr hs.1,
      (mem_adjFinset i _ _).mpr hs.2.1⟩, (mem_adjFinset j _ p.2).mpr hs.2.2.1⟩
  · intro p1 hp1 p2 hp2 heq
    have hU : p1.2 = p2.2 := congrArg Sigma.snd heq
    have h1a := (mem_adjFinset i V p1.1.1).mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hp1).1).1
    have h2a := (mem_adjFinset j p1.1.1 p1.1.2).mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hp1).1).2
    have h3a := (mem_adjFinset i p1.1.2 p1.2).mp (Finset.mem_sigma.mp hp1).2
    have h1b := (mem_adjFinset i V p2.1.1).mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hp2).1).1
    have h2b := (mem_adjFinset j p2.1.1 p2.1.2).mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hp2).1).2
    have h3b := (mem_adjFinset i p2.1.2 p2.2).mp (Finset.mem_sigma.mp hp2).2
    have ⟨hW1, hW2⟩ := uniq_iji p1.1.1 p1.1.2 p2.1.1 p2.1.2 p1.2 h1a h2a h3a h1b h2b (hU ▸ h3b)
    rcases p1 with ⟨⟨a1, a2⟩, u1⟩
    rcases p2 with ⟨⟨b1, b2⟩, u2⟩
    simp at hU hW1 hW2
    subst hU; subst hW1; subst hW2; rfl
  · intro q hq
    have hq1 := Finset.mem_sigma.mp hq
    have hq0 := Finset.mem_sigma.mp hq1.1
    have h1 := (mem_adjFinset j V q.1.1).mp hq0.1
    have h2 := (mem_adjFinset i q.1.1 q.1.2).mp hq0.2
    have h3 := (mem_adjFinset j q.1.2 q.2).mp hq1.2
    obtain ⟨W1, W2, hW1, hW2, hW3⟩ := bwd q.1.1 q.1.2 q.2 h1 h2 h3
    refine ⟨⟨⟨W1, W2⟩, q.2⟩,
      Finset.mem_sigma.mpr ⟨Finset.mem_sigma.mpr ⟨(mem_adjFinset i V W1).mpr hW1,
        (mem_adjFinset j W1 W2).mpr hW2⟩, (mem_adjFinset i W2 q.2).mpr hW3⟩, ?_⟩
    have hs := (fwd W1 W2 q.2 hW1 hW2 hW3).choose_spec.choose_spec
    rcases q with ⟨⟨q1, q2⟩, u⟩
    have ⟨hA, hB⟩ := uniq_jij _ _ q1 q2 u hs.1 hs.2.1 hs.2.2.1 h1 h2 h3
    exact Sigma.ext (Sigma.ext hA (heq_of_eq hB)) HEq.rfl
  · intro _ _; rfl

-- Part 2: n = 2 rank-2 isomorphism
private lemma completeFlag2_ext {F : Type*} [Field F] {V W : CompleteFlag F 2}
    (h : V.subspace ⟨1, by decide⟩ = W.subspace ⟨1, by decide⟩) : V = W := by
  apply CompleteFlag.ext
  intro k
  fin_cases k
  · have hV : V.subspace ⟨0, by decide⟩ = ⊥ :=
      Submodule.finrank_eq_zero.mp (V.finrank_eq ⟨0, by decide⟩)
    have hW : W.subspace ⟨0, by decide⟩ = ⊥ :=
      Submodule.finrank_eq_zero.mp (W.finrank_eq ⟨0, by decide⟩)
    exact hV.trans hW.symm
  · exact h
  · have hV : V.subspace ⟨2, by decide⟩ = ⊤ :=
      eq_of_le_of_finrank_eq le_top (by rw [V.finrank_eq ⟨2, by decide⟩, finrank_top, Module.finrank_fin_fun])
    have hW : W.subspace ⟨2, by decide⟩ = ⊤ :=
      eq_of_le_of_finrank_eq le_top (by rw [W.finrank_eq ⟨2, by decide⟩, finrank_top, Module.finrank_fin_fun])
    exact hV.trans hW.symm

private lemma gl2_two_transitive {F : Type*} [Field F]
    (V1 V2 W1 W2 : CompleteFlag F 2) (hV : V1 ≠ V2) (hW : W1 ≠ W2) :
    ∃ g : (Fin 2 → F) ≃ₗ[F] (Fin 2 → F), flagAction g V1 = W1 ∧ flagAction g V2 = W2 := by
  have hV1_ne : V1.subspace ⟨1, by decide⟩ ≠ ⊥ := by
    intro h; have := V1.finrank_eq ⟨1, by decide⟩; rw [h, finrank_bot] at this; exact absurd this (by decide)
  have hV2_ne : V2.subspace ⟨1, by decide⟩ ≠ ⊥ := by
    intro h; have := V2.finrank_eq ⟨1, by decide⟩; rw [h, finrank_bot] at this; exact absurd this (by decide)
  have hW1_ne : W1.subspace ⟨1, by decide⟩ ≠ ⊥ := by
    intro h; have := W1.finrank_eq ⟨1, by decide⟩; rw [h, finrank_bot] at this; exact absurd this (by decide)
  have hW2_ne : W2.subspace ⟨1, by decide⟩ ≠ ⊥ := by
    intro h; have := W2.finrank_eq ⟨1, by decide⟩; rw [h, finrank_bot] at this; exact absurd this (by decide)
  obtain ⟨v1, hv1, hv1_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV1_ne
  obtain ⟨v2, hv2, hv2_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV2_ne
  obtain ⟨w1, hw1, hw1_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW1_ne
  obtain ⟨w2, hw2, hw2_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW2_ne
  have hv1_eq : Submodule.span F {v1} = V1.subspace ⟨1, by decide⟩ :=
    eq_of_le_of_finrank_eq (span_singleton_le hv1)
      (by rw [my_finrank_span_singleton hv1_ne, V1.finrank_eq ⟨1, by decide⟩])
  have hv2_eq : Submodule.span F {v2} = V2.subspace ⟨1, by decide⟩ :=
    eq_of_le_of_finrank_eq (span_singleton_le hv2)
      (by rw [my_finrank_span_singleton hv2_ne, V2.finrank_eq ⟨1, by decide⟩])
  have hw1_eq : Submodule.span F {w1} = W1.subspace ⟨1, by decide⟩ :=
    eq_of_le_of_finrank_eq (span_singleton_le hw1)
      (by rw [my_finrank_span_singleton hw1_ne, W1.finrank_eq ⟨1, by decide⟩])
  have hw2_eq : Submodule.span F {w2} = W2.subspace ⟨1, by decide⟩ :=
    eq_of_le_of_finrank_eq (span_singleton_le hw2)
      (by rw [my_finrank_span_singleton hw2_ne, W2.finrank_eq ⟨1, by decide⟩])
  have hv_li : LinearIndependent F (![v1, v2] : Fin 2 → (Fin 2 → F)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 : c 0 • v1 + c 1 • v2 = 0 := by simpa [Fin.sum_univ_two] using hc
    have hc1 : c 1 = 0 := by
      by_contra h1
      have hv2_in_V1 : v2 ∈ V1.subspace ⟨1, by decide⟩ := by
        have : v2 = (-(c 1)⁻¹ * c 0) • v1 := by
          ext j
          have hj := congrFun h0 j
          simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hj ⊢
          have : c 1 * v2 j = -(c 0 * v1 j) := eq_neg_of_add_eq_zero_right hj
          calc v2 j = (c 1)⁻¹ * (c 1 * v2 j) := by rw [inv_mul_cancel_left₀ h1]
            _ = (c 1)⁻¹ * -(c 0 * v1 j) := by rw [this]
            _ = -(c 1)⁻¹ * c 0 * v1 j := by ring
        rw [this]
        exact (V1.subspace ⟨1, by decide⟩).smul_mem _ hv1
      have hsub : V2.subspace ⟨1, by decide⟩ = V1.subspace ⟨1, by decide⟩ :=
        eq_of_le_of_finrank_eq (hv2_eq ▸ span_singleton_le hv2_in_V1)
          (by rw [V2.finrank_eq, V1.finrank_eq])
      exact hV (completeFlag2_ext hsub.symm)
    have hc0 : c 0 = 0 := by
      rw [hc1, zero_smul, add_zero, smul_eq_zero] at h0
      exact h0.resolve_right hv1_ne
    fin_cases i <;> assumption
  have hw_li : LinearIndependent F (![w1, w2] : Fin 2 → (Fin 2 → F)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 : c 0 • w1 + c 1 • w2 = 0 := by simpa [Fin.sum_univ_two] using hc
    have hc1 : c 1 = 0 := by
      by_contra h1
      have hw2_in_W1 : w2 ∈ W1.subspace ⟨1, by decide⟩ := by
        have : w2 = (-(c 1)⁻¹ * c 0) • w1 := by
          ext j
          have hj := congrFun h0 j
          simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hj ⊢
          have : c 1 * w2 j = -(c 0 * w1 j) := eq_neg_of_add_eq_zero_right hj
          calc w2 j = (c 1)⁻¹ * (c 1 * w2 j) := by rw [inv_mul_cancel_left₀ h1]
            _ = (c 1)⁻¹ * -(c 0 * w1 j) := by rw [this]
            _ = -(c 1)⁻¹ * c 0 * w1 j := by ring
        rw [this]
        exact (W1.subspace ⟨1, by decide⟩).smul_mem _ hw1
      have hsub : W2.subspace ⟨1, by decide⟩ = W1.subspace ⟨1, by decide⟩ :=
        eq_of_le_of_finrank_eq (hw2_eq ▸ span_singleton_le hw2_in_W1)
          (by rw [W2.finrank_eq, W1.finrank_eq])
      exact hW (completeFlag2_ext hsub.symm)
    have hc0 : c 0 = 0 := by
      rw [hc1, zero_smul, add_zero, smul_eq_zero] at h0
      exact h0.resolve_right hw1_ne
    fin_cases i <;> assumption
  have hv_span : ⊤ ≤ Submodule.span F (Set.range (![v1, v2] : Fin 2 → (Fin 2 → F))) := by
    have hfr : Module.finrank F (Submodule.span F (Set.range (![v1, v2] : Fin 2 → (Fin 2 → F)))) = 2 := by
      rw [finrank_span_eq_card hv_li, Fintype.card_fin]
    have htop : Submodule.span F (Set.range (![v1, v2] : Fin 2 → (Fin 2 → F))) = ⊤ :=
      eq_of_le_of_finrank_eq le_top (by rw [hfr, finrank_top, Module.finrank_fin_fun])
    rw [htop]
  have hw_span : ⊤ ≤ Submodule.span F (Set.range (![w1, w2] : Fin 2 → (Fin 2 → F))) := by
    have hfr : Module.finrank F (Submodule.span F (Set.range (![w1, w2] : Fin 2 → (Fin 2 → F)))) = 2 := by
      rw [finrank_span_eq_card hw_li, Fintype.card_fin]
    have htop : Submodule.span F (Set.range (![w1, w2] : Fin 2 → (Fin 2 → F))) = ⊤ :=
      eq_of_le_of_finrank_eq le_top (by rw [hfr, finrank_top, Module.finrank_fin_fun])
    rw [htop]
  let bv : Module.Basis (Fin 2) F (Fin 2 → F) := Module.Basis.mk hv_li hv_span
  let bw : Module.Basis (Fin 2) F (Fin 2 → F) := Module.Basis.mk hw_li hw_span
  let g : (Fin 2 → F) ≃ₗ[F] (Fin 2 → F) := bv.equiv bw (Equiv.refl (Fin 2))
  refine ⟨g, completeFlag2_ext ?_, completeFlag2_ext ?_⟩
  · simp only [flagAction, ← hv1_eq, ← hw1_eq, Submodule.map_span, Set.image_singleton]
    have hg0 : g.toLinearMap v1 = w1 := by
      have : v1 = bv 0 := by simp [bv]
      rw [this]; simp [g, bw]
    rw [hg0]
  · simp only [flagAction, ← hv2_eq, ← hw2_eq, Submodule.map_span, Set.image_singleton]
    have hg1 : g.toLinearMap v2 = w2 := by
      have : v2 = bv 1 := by simp [bv]
      rw [this]; simp [g, bw]
    rw [hg1]

private noncomputable def stdFlag2 (F : Type*) [Field F] (j : Fin 2) : CompleteFlag F 2 where
  subspace k :=
    if k.val = 0 then ⊥
    else if k.val = 1 then Submodule.span F {Pi.single j (1 : F)}
    else ⊤
  mono := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  finrank_eq := by
    intro k
    fin_cases k
    · simp
    · show Module.finrank F ↥(Submodule.span F {(Pi.single j (1 : F) : Fin 2 → F)}) = 1
      exact my_finrank_span_singleton (fun h => (one_ne_zero (α := F)) (by simpa using congrFun h j))
    · simp

private lemma gl2_equivariant_rank2 {F : Type*} [Field F] [Fintype F]
    (Φ : Module.End ℤ (CompleteFlag F 2 → ℤ))
    (hΦ : ∀ g : (Fin 2 → F) ≃ₗ[F] (Fin 2 → F), Φ ∘ₗ flagPullback g = flagPullback g ∘ₗ Φ) :
    ∃! ab : ℤ × ℤ,
      Φ = ab.1 • (1 : Module.End ℤ (CompleteFlag F 2 → ℤ)) +
        ab.2 • heckeOp (F := F) (n := 2) ⟨0, by decide⟩ := by
  classical
  haveI : Finite (CompleteFlag F 2) :=
    Finite.of_injective
      (fun U : CompleteFlag F 2 => fun k : Fin 3 => (U.subspace k : Set (Fin 2 → F)))
      (fun U W h => by
        cases U; cases W; congr 1; funext k; exact SetLike.coe_injective (congrFun h k))
  letI : Fintype (CompleteFlag F 2) := Fintype.ofFinite _
  let V0 : CompleteFlag F 2 := stdFlag2 F 0
  let V1 : CompleteFlag F 2 := stdFlag2 F 1
  have hV01 : V0 ≠ V1 := by
    intro h
    have h1 := congrArg (fun V : CompleteFlag F 2 => V.subspace ⟨1, by decide⟩) h
    have hmem : (Pi.single (0 : Fin 2) (1 : F) : Fin 2 → F) ∈ V1.subspace ⟨1, by decide⟩ := by
      rw [← h1]; simp [V0, stdFlag2, Submodule.mem_span_singleton_self]
    have hmem' : (Pi.single (0 : Fin 2) (1 : F) : Fin 2 → F) ∈
        Submodule.span F {(Pi.single (1 : Fin 2) (1 : F) : Fin 2 → F)} := by
      simpa [V1, stdFlag2] using hmem
    rw [Submodule.mem_span_singleton] at hmem'
    rcases hmem' with ⟨c, hc⟩
    have h0 := congrFun hc 0
    simp at h0
  let δ : CompleteFlag F 2 → (CompleteFlag F 2 → ℤ) := fun W U => if U = W then 1 else 0
  have hpull_δ : ∀ (g : (Fin 2 → F) ≃ₗ[F] (Fin 2 → F)) (W : CompleteFlag F 2),
      flagPullback g (δ (flagAction g W)) = δ W := by
    intro g W
    funext U
    simp only [flagPullback, LinearMap.coe_mk, AddHom.coe_mk, δ]
    by_cases hUW : U = W
    · subst hUW; simp
    · have hne : flagAction g U ≠ flagAction g W := by
        intro h
        have := congrArg (flagAction g.symm) h
        rw [flagAction_apply_symm, flagAction_apply_symm] at this
        exact hUW this
      simp [hUW, hne]
  have hΦ_δ : ∀ (g : (Fin 2 → F) ≃ₗ[F] (Fin 2 → F)) (W U : CompleteFlag F 2),
      Φ (δ W) U = Φ (δ (flagAction g W)) (flagAction g U) := by
    intro g W U
    have h1 := congrFun (congrArg (fun L => L (δ (flagAction g W))) (hΦ g)) U
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hpull_δ g W] at h1
    exact h1
  let a : ℤ := Φ (δ V0) V0
  let b : ℤ := Φ (δ V0) V1
  have hdiag : ∀ V : CompleteFlag F 2, Φ (δ V) V = a := by
    intro V
    have hne : ∃ V' : CompleteFlag F 2, V ≠ V' := by
      by_cases h : V = V0
      · exact ⟨V1, h ▸ hV01⟩
      · exact ⟨V0, h⟩
    rcases hne with ⟨V', hVV'⟩
    obtain ⟨g, hg1, _⟩ := gl2_two_transitive V V' V0 V1 hVV' hV01
    rw [hΦ_δ g V V, hg1]
  have hoff : ∀ V W : CompleteFlag F 2, V ≠ W → Φ (δ W) V = b := by
    intro V W hVW
    obtain ⟨g, hg1, hg2⟩ := gl2_two_transitive W V V0 V1 hVW.symm hV01
    rw [hΦ_δ g W V, hg1, hg2]
  have hadj2 : ∀ V W : CompleteFlag F 2, W ∈ adjFinset ⟨0, by decide⟩ V ↔ W ≠ V := by
    intro V W
    rw [mem_adjFinset]
    constructor
    · intro h heq; subst heq; exact h.2 rfl
    · intro hne
      refine ⟨?_, fun heq => hne (completeFlag2_ext heq.symm)⟩
      intro k hk
      fin_cases k
      · exact (Submodule.finrank_eq_zero.mp (V.finrank_eq ⟨0, by decide⟩)).trans
          (Submodule.finrank_eq_zero.mp (W.finrank_eq ⟨0, by decide⟩)).symm
      · exact absurd rfl hk
      · exact (eq_of_le_of_finrank_eq le_top (by rw [V.finrank_eq ⟨2, by decide⟩, finrank_top, Module.finrank_fin_fun])).trans
          (eq_of_le_of_finrank_eq le_top (by rw [W.finrank_eq ⟨2, by decide⟩, finrank_top, Module.finrank_fin_fun])).symm
  refine ⟨(a, b), ?_, ?_⟩
  · apply LinearMap.ext
    intro f
    funext V
    have hf : f = ∑ W : CompleteFlag F 2, f W • δ W := by
      funext U
      simp [Finset.sum_apply, δ]
    conv_lhs => rw [hf]
    rw [map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, LinearMap.add_apply,
      LinearMap.smul_apply, Module.End.one_apply, Pi.add_apply, heckeOp, LinearMap.coe_mk,
      AddHom.coe_mk]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ V), hdiag V]
    rw [mul_comm (f V) a]
    congr 1
    rw [Finset.mul_sum]
    have herase : Finset.univ.erase V = adjFinset ⟨0, by decide⟩ V := by
      ext W; rw [Finset.mem_erase, and_iff_left (Finset.mem_univ W), hadj2 V W]
    rw [herase]
    apply Finset.sum_congr rfl
    intro W hW
    have hVW : V ≠ W := ((hadj2 V W).mp hW).symm
    rw [hoff V W hVW, mul_comm]
  · rintro ⟨a', b'⟩ hEq
    have hV0_eval := congrFun (congrArg (fun L => L (δ V0)) hEq) V0
    have hV1_eval := congrFun (congrArg (fun L => L (δ V0)) hEq) V1
    simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, heckeOp, LinearMap.coe_mk, AddHom.coe_mk] at hV0_eval hV1_eval
    have hsum0 : ∑ W ∈ adjFinset ⟨0, by decide⟩ V0, δ V0 W = 0 := by
      apply Finset.sum_eq_zero
      intro W hW
      have hne : W ≠ V0 := (hadj2 V0 W).mp hW
      simp [δ, hne]
    have hsum1 : ∑ W ∈ adjFinset ⟨0, by decide⟩ V1, δ V0 W = 1 := by
      rw [← Finset.add_sum_erase _ _ ((hadj2 V1 V0).mpr hV01)]
      have hrest : ∑ W ∈ (adjFinset ⟨0, by decide⟩ V1).erase V0, δ V0 W = 0 := by
        apply Finset.sum_eq_zero
        intro W hW
        have hne : W ≠ V0 := (Finset.mem_erase.mp hW).1
        simp [δ, hne]
      simp [δ, hrest]
    rw [hsum0] at hV0_eval
    rw [hsum1] at hV1_eval
    simp only [δ, ite_true, ite_false, hV01.symm, mul_one, mul_zero, add_zero, zero_add] at hV0_eval hV1_eval
    exact Prod.ext hV0_eval.symm hV1_eval.symm

-- Part 3: Specialization at q = 1 in ℤ[S_n]
private lemma weylGen_relations (n : ℕ) :
    (∀ i : Fin (n - 1),
      weylGen n i * weylGen n i =
        ((1 : ℤ) - 1) • weylGen n i + (1 : ℤ) • (1 : MonoidAlgebra ℤ (Equiv.Perm (Fin n)))) ∧
    (∀ i j : Fin (n - 1), i.val + 1 < j.val →
      weylGen n i * weylGen n j = weylGen n j * weylGen n i) ∧
    (∀ i j : Fin (n - 1), j.val = i.val + 1 →
      weylGen n i * weylGen n j * weylGen n i =
        weylGen n j * weylGen n i * weylGen n j) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    simp only [sub_self, zero_smul, one_smul, zero_add, weylGen, ← map_mul]
    have hsq : Equiv.swap (⟨i.val, by omega⟩ : Fin n) ⟨i.val + 1, by omega⟩ *
        Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ = 1 := by
      ext x; simp
    rw [hsq, map_one]
  · intro i j hij
    simp only [weylGen, ← map_mul]
    congr 1
    ext x
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
    split_ifs <;> first | rfl | (exfalso; simp only [Fin.ext_iff] at *; omega)
  · intro i j hij
    simp only [weylGen, ← map_mul]
    congr 1
    ext x
    let a : Fin n := ⟨i.val, by omega⟩
    let b : Fin n := ⟨i.val + 1, by omega⟩
    let c : Fin n := ⟨i.val + 2, by omega⟩
    have hi0 : (⟨i.val, by omega⟩ : Fin n) = a := rfl
    have hi1 : (⟨i.val + 1, by omega⟩ : Fin n) = b := rfl
    have hj0 : (⟨j.val, by omega⟩ : Fin n) = b := Fin.ext (by simp [b]; omega)
    have hj1 : (⟨j.val + 1, by omega⟩ : Fin n) = c := Fin.ext (by simp [c]; omega)
    have hab : a ≠ b := by intro h; have := congrArg Fin.val h; simp [a, b] at this
    have hac : a ≠ c := by intro h; have := congrArg Fin.val h; simp [a, c] at this
    have hbc : b ≠ c := by intro h; have := congrArg Fin.val h; simp [b, c] at this
    rw [hi0, hi1, hj0, hj1]
    simp only [Equiv.Perm.mul_apply]
    by_cases hxa : x = a
    · subst hxa; simp [Equiv.swap_apply_of_ne_of_ne, hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
    · by_cases hxb : x = b
      · subst hxb; simp [Equiv.swap_apply_of_ne_of_ne, hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
      · by_cases hxc : x = c
        · subst hxc; simp [Equiv.swap_apply_of_ne_of_ne, hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
        · simp [Equiv.swap_apply_of_ne_of_ne, hxa, hxb, hxc]

theorem OMA.solution : type_of% @OMA.S_mo_225740.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro F _ _ n
    exact ⟨heckeOp_equivariant, heckeOp_sq, heckeOp_comm_far, heckeOp_braid⟩
  · intro F _ _ Φ hΦ
    exact gl2_equivariant_rank2 Φ hΦ
  · exact weylGen_relations
