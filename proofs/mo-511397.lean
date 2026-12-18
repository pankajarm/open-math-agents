import OMAStatements.S_mo_511397

open OMA.S_mo_511397

private lemma aux_double_translate
    {F G V : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
    (K : Subgroup G) (π : GroupRep F G V) (v : V) (ℓ : V →ₗ[F] F)
    (hsupp : ∀ g : G, g ∉ K → matrixCoeff π v ℓ g = 0)
    (g1 g2 g : G) (hg : g1 * g * g2 ∉ K) :
    matrixCoeff π (π.act g2 v) (ℓ.comp (π.act g1)) g = 0 := by
  unfold matrixCoeff
  simp only [LinearMap.comp_apply]
  rw [← π.act_mul g g2 v, ← π.act_mul g1 (g * g2) v, ← mul_assoc]
  exact hsupp (g1 * g * g2) hg

private lemma aux_vec_comb
    {F G V : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
    (K : Subgroup G) (π : GroupRep F G V) (v : V) (ℓ : V →ₗ[F] F)
    (hsupp : ∀ g : G, g ∉ K → matrixCoeff π v ℓ g = 0)
    (h : G) (vComb : List (F × G)) (g : G)
    (hmem : ∀ q ∈ vComb, h * g * q.2 ∉ K) :
    matrixCoeff π (linCombVec π v vComb) (ℓ.comp (π.act h)) g = 0 := by
  induction vComb with
  | nil =>
    simp [linCombVec, matrixCoeff]
  | cons hd tl ih =>
    rcases hd with ⟨c, q2⟩
    unfold linCombVec matrixCoeff
    simp only [map_add, map_smul, smul_eq_mul]
    have h1 : (ℓ.comp (π.act h)) (π.act g (π.act q2 v)) = 0 :=
      aux_double_translate K π v ℓ hsupp h q2 g (hmem (c, q2) (List.mem_cons_self ..))
    have h2 : (ℓ.comp (π.act h)) (π.act g (linCombVec π v tl)) = 0 :=
      ih (fun q hq => hmem q (List.mem_cons_of_mem _ hq))
    rw [h1, h2, mul_zero, add_zero]

private lemma aux_dual_comb
    {F G V : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
    (K : Subgroup G) (π : GroupRep F G V) (v : V) (ℓ : V →ₗ[F] F)
    (hsupp : ∀ g : G, g ∉ K → matrixCoeff π v ℓ g = 0)
    (vComb lComb : List (F × G)) (g : G)
    (hmem : ∀ p ∈ lComb, ∀ q ∈ vComb, p.2 * g * q.2 ∉ K) :
    matrixCoeff π (linCombVec π v vComb) (linCombDual π ℓ lComb) g = 0 := by
  induction lComb with
  | nil =>
    simp [linCombDual, matrixCoeff]
  | cons hd tl ih =>
    rcases hd with ⟨d, h⟩
    unfold linCombDual matrixCoeff
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    have h1 : (ℓ.comp (π.act h)) (π.act g (linCombVec π v vComb)) = 0 :=
      aux_vec_comb K π v ℓ hsupp h vComb g (fun q hq => hmem (d, h) (List.mem_cons_self ..) q hq)
    have h2 : (linCombDual π ℓ tl) (π.act g (linCombVec π v vComb)) = 0 :=
      ih (fun p hp q hq => hmem p (List.mem_cons_of_mem _ hp) q hq)
    rw [h1, h2, mul_zero, add_zero]

theorem OMA.solution : type_of% @OMA.S_mo_511397.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F G W _ _ _ _ K _ σ w lam
    let f : CInd K σ :=
      { toFun := fun g => if h : g ∈ K then σ.act ⟨g, h⟩ w else 0
        equivariant := fun k g => by
          by_cases hg : g ∈ K
          · have hkg : (k : G) * g ∈ K := K.mul_mem k.2 hg
            simp only [hg, hkg, dite_true]
            have hmul : (⟨(k : G) * g, hkg⟩ : K) = k * ⟨g, hg⟩ := rfl
            rw [hmul, σ.act_mul]
          · have hkg : (k : G) * g ∉ K := by
              intro hmem
              apply hg
              have hinv : (k : G)⁻¹ * ((k : G) * g) ∈ K := K.mul_mem (K.inv_mem k.2) hmem
              simpa [inv_mul_cancel_left] using hinv
            simp only [hg, hkg, dite_false, map_zero]
        finSuppModK := by
          refine ⟨[1], fun g hg => ?_⟩
          refine ⟨1, List.mem_cons_self .., ?_⟩
          by_cases hmem : g ∈ K
          · simpa using hmem
          · exfalso
            apply hg
            simp [hmem] }
    let Λ : CInd K σ → F := fun φ => lam (φ.toFun 1)
    refine ⟨f, Λ, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨fun f1 f2 f3 h => ?_, fun c f1 f2 h => ?_⟩
      · simp only [Λ, h 1, map_add]
      · simp only [Λ, h 1, map_smul, smul_eq_mul]
    · intro g hg
      simp only [Λ, cIndAct, one_mul, f, hg, dite_false, map_zero]
    · intro k
      simp only [Λ, cIndAct, one_mul, f, k.2, dite_true]
    · intro hne
      have h1 : (1 : G) ∈ K := K.one_mem
      have hval : Λ (cIndAct 1 f) = lam w := by
        simp only [Λ, cIndAct, one_mul, f, h1, dite_true]
        have hone : (⟨1, h1⟩ : K) = 1 := rfl
        rw [hone, σ.act_one]
      rw [hval]
      exact hne
    · intro k1 k2 g hg
      have hnot : (k1 : G) * g * (k2 : G) ∉ K := by
        intro hmem
        apply hg
        have h1 : (k1 : G)⁻¹ * ((k1 : G) * g * (k2 : G)) * (k2 : G)⁻¹ ∈ K :=
          K.mul_mem (K.mul_mem (K.inv_mem k1.2) hmem) (K.inv_mem k2.2)
        simpa [mul_assoc, inv_mul_cancel_left] using h1
      simp only [Λ, cIndAct, one_mul, f, hnot, dite_false, map_zero]
  · intro F G W _ _ _ _ K σ f t lam
    rcases f.finSuppModK with ⟨S, hS⟩
    refine ⟨S, fun g hg => ?_⟩
    apply hS (t * g)
    intro hzero
    apply hg
    simp only [cIndAct, hzero, map_zero]
  · intro F G V _ _ _ _ K π v ℓ hsupp
    refine ⟨fun g1 g2 g hg => aux_double_translate K π v ℓ hsupp g1 g2 g hg,
            fun vComb lComb g hmem => aux_dual_comb K π v ℓ hsupp vComb lComb g hmem⟩
  · intro F G V _ _ _ _ K π v ℓ hsupp hℓ
    refine ⟨?_, ?_⟩
    · intro g hg hfix
      have h0 : matrixCoeff π v ℓ g = 0 := hsupp g hg
      unfold matrixCoeff at h0
      rw [hfix] at h0
      exact hℓ h0
    · refine ⟨fun u x => ℓ (π.act x u), ?_, ?_, ?_⟩
      · intro g x u
        dsimp only
        rw [π.act_mul]
      · intro x hx
        exact hsupp x hx
      · dsimp only
        rw [π.act_one]
        exact hℓ
