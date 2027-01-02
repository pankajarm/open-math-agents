import OMAStatements.S_mo_390844_c2

/-!
Proof of `OMA.S_mo_390844_c2.main`.
Credit: @pankajarm; parent statement statements/mo-390844.lean by @marcusbuffett (pull request
72256); parent proof proofs/mo-390844.lean originally by @marcusbuffett (pull request 72281) and
shortened by @Bl0b-glitch (pull request 427968).
-/

namespace OMA.S_mo_390844_c2

open Matrix

/-! ### Part 1: Parent conjunct (existential nonzero transversal characterization) -/

private lemma parent_main :
    ∀ (d p : ℕ) (E : Matrix (Fin d) (Fin p) ℂ),
      (∃ D : Matrix (Fin d) (Fin p) ℂ, D.rank = p ∧ (D ⊙ E).rank = p) ↔
        ∃ f : Fin p → Fin d, Function.Injective f ∧ ∀ j, E (f j) j ≠ 0 := by
  intro d p E
  constructor
  · rintro ⟨D, _, h⟩
    have hspan := Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range (D ⊙ E).row)
    rw [← rank_eq_finrank_span_row, h] at hspan
    obtain ⟨g, hg, -, hl⟩ := hspan
    choose f hf using hg
    have hd := ((isUnit_iff_isUnit_det (of g)).1 (linearIndependent_rows_iff_isUnit.1 hl)).ne_zero
    rw [det_apply] at hd
    obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
    refine ⟨f ∘ s, fun i j hij => s.injective (hl.injective ?_), fun j h0 => ?_⟩
    · simp_all [← hf]
    · exact Finset.prod_ne_zero_iff.1 (right_ne_zero_of_smul hs) j (Finset.mem_univ j)
        (by simp_all [← hf])
  · rintro ⟨f, hf, hE⟩
    have key (M : Matrix (Fin d) (Fin p) ℂ) (h : ∀ i j, M (f i) j = 0 ↔ i ≠ j) : M.rank = p := by
      have hM : M.submatrix f id = diagonal fun j => M (f j) j := by
        ext i j
        by_cases hij : i = j <;> simp_all
      exact M.rank_le_width.antisymm
        (by simpa [hM, rank_diagonal, h] using M.rank_submatrix_le f id)
    exact ⟨submatrix 1 id f, key _ (by simp [one_apply, hf.eq_iff]),
      key _ (by simp [one_apply, hf.eq_iff]; grind)⟩

/-! ### Part 2: Rank-injectivity equivalence and partial-injection extensions -/

private lemma rank_eq_iff_injective_mulVec {K : Type} [Field K] {d p : ℕ}
    (M : Matrix (Fin d) (Fin p) K) :
    M.rank = p ↔ Function.Injective M.mulVec := by
  have hrm : M.rank + Module.finrank K (LinearMap.ker M.mulVecLin) = p := by
    have h := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    simpa [Matrix.rank, Module.finrank_pi] using h
  constructor
  · intro hr
    have hker0 : Module.finrank K (LinearMap.ker M.mulVecLin) = 0 := by omega
    have hbot : LinearMap.ker M.mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp hker0
    exact LinearMap.ker_eq_bot.mp hbot
  · intro hinj
    have hbot : LinearMap.ker M.mulVecLin = ⊥ := LinearMap.ker_eq_bot.mpr hinj
    rw [hbot, finrank_bot, add_zero] at hrm
    exact hrm

private lemma exists_inj_fixing_one {d p : ℕ} (hpd : p ≤ d) (i0 : Fin d) (j0 : Fin p) :
    ∃ f : Fin p → Fin d, Function.Injective f ∧ f j0 = i0 := by
  let e1 : Fin p → Fin d := Fin.castLE hpd
  let σ : Equiv.Perm (Fin d) := Equiv.swap (e1 j0) i0
  refine ⟨σ ∘ e1, σ.injective.comp (Fin.castLE_injective hpd), ?_⟩
  simp [σ]

private lemma exists_inj_fixing_two {d p : ℕ} (hpd : p ≤ d)
    {i1 i2 : Fin d} {j1 j2 : Fin p} (hi : i1 ≠ i2) (hj : j1 ≠ j2) :
    ∃ f : Fin p → Fin d, Function.Injective f ∧ f j1 = i1 ∧ f j2 = i2 := by
  obtain ⟨f1, hf1_inj, hf1_j1⟩ := exists_inj_fixing_one hpd i1 j1
  have hne : i1 ≠ f1 j2 := by
    intro h
    exact hj (hf1_inj (hf1_j1.trans h))
  let τ : Equiv.Perm (Fin d) := Equiv.swap (f1 j2) i2
  refine ⟨τ ∘ f1, τ.injective.comp hf1_inj, ?_, ?_⟩
  · simp only [Function.comp_apply, hf1_j1, τ]
    exact Equiv.swap_apply_of_ne_of_ne hne hi
  · simp [τ]

/-! ### Part 3: Universal full-column-rank Hadamard-multiplier characterization -/

private lemma universal_tfae (K : Type) [Field K] (d p : ℕ) (hp : 1 ≤ p) (hpd : p ≤ d)
    (E : Matrix (Fin d) (Fin p) K) :
    List.TFAE
      [∀ D : Matrix (Fin d) (Fin p) K, D.rank = p → (D ⊙ E).rank = p,
       ∃ (u : Fin d → K) (v : Fin p → K),
         (∀ i, u i ≠ 0) ∧ (∀ j, v j ≠ 0) ∧ ∀ i j, E i j = u i * v j,
       (∀ i j, E i j ≠ 0) ∧ E.rank = 1] := by
  have h21 : (∃ (u : Fin d → K) (v : Fin p → K),
      (∀ i, u i ≠ 0) ∧ (∀ j, v j ≠ 0) ∧ ∀ i j, E i j = u i * v j) →
      (∀ D : Matrix (Fin d) (Fin p) K, D.rank = p → (D ⊙ E).rank = p) := by
    rintro ⟨u, v, hu, hv, hE⟩ D hD
    have hDE : D ⊙ E = diagonal u * D * diagonal v := by
      ext i j
      simp [hadamard_apply, diagonal_mul, mul_diagonal, hE i j]
      ring
    have hdet_u : (diagonal u).det ≠ 0 := by
      rw [det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => hu i
    have hdet_v : (diagonal v).det ≠ 0 := by
      rw [det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun j _ => hv j
    rw [hDE, rank_mul_eq_left_of_det_ne_zero _ _ hdet_v,
      rank_mul_eq_right_of_det_ne_zero _ _ hdet_u, hD]
  have h12 : (∀ D : Matrix (Fin d) (Fin p) K, D.rank = p → (D ⊙ E).rank = p) →
      (∃ (u : Fin d → K) (v : Fin p → K),
        (∀ i, u i ≠ 0) ∧ (∀ j, v j ≠ 0) ∧ ∀ i j, E i j = u i * v j) := by
    intro hall
    classical
    have hne0 : ∀ i j, E i j ≠ 0 := by
      intro i0 j0 h0
      obtain ⟨f, hf_inj, hf_j0⟩ := exists_inj_fixing_one hpd i0 j0
      let D : Matrix (Fin d) (Fin p) K := fun r c => if r = f c then 1 else 0
      have hD_rank : D.rank = p := by
        rw [rank_eq_iff_injective_mulVec]
        intro x y hxy
        ext c
        have hrow := congrFun hxy (f c)
        simp only [mulVec, dotProduct, D] at hrow
        have hsum : ∀ z : Fin p → K,
            ∑ k : Fin p, (if f c = f k then (1 : K) else 0) * z k = z c := by
          intro z
          rw [Finset.sum_eq_single c]
          · simp
          · intro k _ hkc
            have hne : f c ≠ f k := fun h => hkc (hf_inj h).symm
            simp [hne]
          · simp
        rw [hsum x, hsum y] at hrow
        exact hrow
      have hDE_rank : (D ⊙ E).rank = p := hall D hD_rank
      have hDE_inj := (rank_eq_iff_injective_mulVec (D ⊙ E)).mp hDE_rank
      have hzero : (D ⊙ E) *ᵥ Pi.single j0 (1 : K) = (D ⊙ E) *ᵥ (0 : Fin p → K) := by
        ext r
        simp only [mulVec, dotProduct, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
        rw [Finset.sum_eq_single j0]
        · rw [hadamard_apply]
          simp only [D, Pi.single_eq_same, mul_one]
          by_cases hr : r = i0
          · subst hr
            simp [h0]
          · simp [hf_j0, hr]
        · intro k _ hkj
          simp [Pi.single_eq_of_ne hkj]
        · simp
      have hpeq := hDE_inj hzero
      have h10 : (1 : K) = 0 := by
        have := congrFun hpeq j0
        simp at this
      exact one_ne_zero h10
    have hminor : ∀ i1 i2 j1 j2, E i1 j1 * E i2 j2 = E i1 j2 * E i2 j1 := by
      intro i1 i2 j1 j2
      by_contra hne_det
      have hi : i1 ≠ i2 := by
        rintro rfl
        exact hne_det (by ring)
      have hj : j1 ≠ j2 := by
        rintro rfl
        exact hne_det (by ring)
      obtain ⟨f, hf_inj, hf1, hf2⟩ := exists_inj_fixing_two hpd hi hj
      let D : Matrix (Fin d) (Fin p) K := fun r c =>
        if r = i1 ∧ c = j1 then (E i1 j1)⁻¹
        else if r = i1 ∧ c = j2 then (E i1 j2)⁻¹
        else if r = i2 ∧ c = j1 then (E i2 j1)⁻¹
        else if r = i2 ∧ c = j2 then (E i2 j2)⁻¹
        else if r = f c ∧ c ≠ j1 ∧ c ≠ j2 then 1
        else 0
      have hD_rank : D.rank = p := by
        rw [rank_eq_iff_injective_mulVec]
        have hker : ∀ x : Fin p → K, D *ᵥ x = 0 → x = 0 := by
          intro x hx
          have hother : ∀ c : Fin p, c ≠ j1 → c ≠ j2 → x c = 0 := by
            intro c hc1 hc2
            have hfc1 : f c ≠ i1 := fun h => hc1 (hf_inj (h.trans hf1.symm))
            have hfc2 : f c ≠ i2 := fun h => hc2 (hf_inj (h.trans hf2.symm))
            have hrow := congrFun hx (f c)
            simp only [mulVec, dotProduct, Pi.zero_apply] at hrow
            rw [Finset.sum_eq_single c] at hrow
            · simp only [D, hfc1, hfc2, ↓reduceIte, hc1, hc2, ne_eq, not_false_eq_true,
                and_self, one_mul] at hrow
              exact hrow
            · intro k _ hkc
              have hne : f c ≠ f k := fun h => hkc (hf_inj h).symm
              simp [D, hfc1, hfc2, hne]
            · simp
          have hrow1 : (E i1 j1)⁻¹ * x j1 + (E i1 j2)⁻¹ * x j2 = 0 := by
            have hrow := congrFun hx i1
            simp only [mulVec, dotProduct, Pi.zero_apply] at hrow
            have hsum : ∑ k : Fin p, D i1 k * x k =
                D i1 j1 * x j1 + D i1 j2 * x j2 := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j1)]
              have hj2_mem : j2 ∈ Finset.univ.erase j1 :=
                Finset.mem_erase.mpr ⟨hj.symm, Finset.mem_univ j2⟩
              rw [← Finset.add_sum_erase _ _ hj2_mem]
              have hrest : ∑ k ∈ (Finset.univ.erase j1).erase j2, D i1 k * x k = 0 := by
                refine Finset.sum_eq_zero fun k hk => ?_
                have hk2 : k ≠ j2 := (Finset.mem_erase.mp hk).1
                have hk1 : k ≠ j1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
                rw [hother k hk1 hk2, mul_zero]
              rw [hrest, add_zero]
            rw [hsum] at hrow
            simpa [D, hi, hj, hj.symm] using hrow
          have hrow2 : (E i2 j1)⁻¹ * x j1 + (E i2 j2)⁻¹ * x j2 = 0 := by
            have hrow := congrFun hx i2
            simp only [mulVec, dotProduct, Pi.zero_apply] at hrow
            have hsum : ∑ k : Fin p, D i2 k * x k =
                D i2 j1 * x j1 + D i2 j2 * x j2 := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j1)]
              have hj2_mem : j2 ∈ Finset.univ.erase j1 :=
                Finset.mem_erase.mpr ⟨hj.symm, Finset.mem_univ j2⟩
              rw [← Finset.add_sum_erase _ _ hj2_mem]
              have hrest : ∑ k ∈ (Finset.univ.erase j1).erase j2, D i2 k * x k = 0 := by
                refine Finset.sum_eq_zero fun k hk => ?_
                have hk2 : k ≠ j2 := (Finset.mem_erase.mp hk).1
                have hk1 : k ≠ j1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
                rw [hother k hk1 hk2, mul_zero]
              rw [hrest, add_zero]
            rw [hsum] at hrow
            simpa [D, hi.symm, hj, hj.symm] using hrow
          have hcomb : ((E i1 j1)⁻¹ * (E i2 j2)⁻¹ - (E i1 j2)⁻¹ * (E i2 j1)⁻¹) * x j1 = 0 := by
            calc ((E i1 j1)⁻¹ * (E i2 j2)⁻¹ - (E i1 j2)⁻¹ * (E i2 j1)⁻¹) * x j1
                = (E i2 j2)⁻¹ * ((E i1 j1)⁻¹ * x j1 + (E i1 j2)⁻¹ * x j2) -
                  (E i1 j2)⁻¹ * ((E i2 j1)⁻¹ * x j1 + (E i2 j2)⁻¹ * x j2) := by ring
              _ = 0 := by rw [hrow1, hrow2]; ring
          have hcoeff_ne : (E i1 j1)⁻¹ * (E i2 j2)⁻¹ - (E i1 j2)⁻¹ * (E i2 j1)⁻¹ ≠ 0 := by
            intro h0
            have hmul : (E i1 j1 * E i2 j2 * E i1 j2 * E i2 j1) *
                ((E i1 j1)⁻¹ * (E i2 j2)⁻¹ - (E i1 j2)⁻¹ * (E i2 j1)⁻¹) = 0 := by
              rw [h0, mul_zero]
            have hsimp : (E i1 j1 * E i2 j2 * E i1 j2 * E i2 j1) *
                ((E i1 j1)⁻¹ * (E i2 j2)⁻¹ - (E i1 j2)⁻¹ * (E i2 j1)⁻¹) =
                E i1 j2 * E i2 j1 - E i1 j1 * E i2 j2 := by
              field_simp [hne0 i1 j1, hne0 i2 j2, hne0 i1 j2, hne0 i2 j1]
            rw [hsimp] at hmul
            exact hne_det (sub_eq_zero.mp hmul).symm
          have hx1 : x j1 = 0 := (mul_eq_zero.mp hcomb).resolve_left hcoeff_ne
          have hx2 : x j2 = 0 := by
            rw [hx1, mul_zero, zero_add] at hrow1
            exact (mul_eq_zero.mp hrow1).resolve_left (inv_ne_zero (hne0 i1 j2))
          ext c
          by_cases hc1 : c = j1
          · subst hc1; exact hx1
          · by_cases hc2 : c = j2
            · subst hc2; exact hx2
            · exact hother c hc1 hc2
        intro x y hxy
        have hsub : D *ᵥ (x - y) = 0 := by
          rw [mulVec_sub, hxy, sub_self]
        exact sub_eq_zero.mp (hker (x - y) hsub)
      have hDE_rank : (D ⊙ E).rank = p := hall D hD_rank
      have hDE_inj := (rank_eq_iff_injective_mulVec (D ⊙ E)).mp hDE_rank
      let v : Fin p → K := Pi.single j1 1 - Pi.single j2 1
      have hv_zero : (D ⊙ E) *ᵥ v = (D ⊙ E) *ᵥ (0 : Fin p → K) := by
        ext r
        simp only [mulVec, dotProduct, v, Pi.sub_apply, Pi.zero_apply, mul_zero,
          Finset.sum_const_zero]
        rw [Finset.sum_congr rfl (fun k _ => mul_sub ((D ⊙ E) r k) _ _),
          Finset.sum_sub_distrib,
          Finset.sum_eq_single j1 (fun k _ hk => by simp [Pi.single_eq_of_ne hk]) (by simp),
          Finset.sum_eq_single j2 (fun k _ hk => by simp [Pi.single_eq_of_ne hk]) (by simp)]
        simp only [Pi.single_eq_same, mul_one, hadamard_apply]
        by_cases hr1 : r = i1
        · subst hr1
          simp only [D, true_and, ↓reduceIte, hj.symm,
            inv_mul_cancel₀ (hne0 r j1), inv_mul_cancel₀ (hne0 r j2), sub_self]
        · by_cases hr2 : r = i2
          · subst hr2
            simp only [D, hr1, false_and, ↓reduceIte, true_and, hj.symm,
              inv_mul_cancel₀ (hne0 r j1), inv_mul_cancel₀ (hne0 r j2), sub_self]
          · simp [D, hr1, hr2]
      have hveq := hDE_inj hv_zero
      have h10 : (1 : K) = 0 := by
        have := congrFun hveq j1
        simp [v, Pi.single_eq_of_ne hj] at this
      exact one_ne_zero h10
    let i0 : Fin d := ⟨0, by omega⟩
    let j0 : Fin p := ⟨0, by omega⟩
    refine ⟨fun i => E i j0, fun j => E i0 j / E i0 j0, fun i => hne0 i j0,
      fun j => div_ne_zero (hne0 i0 j) (hne0 i0 j0), fun i j => ?_⟩
    have hm := hminor i i0 j j0
    field_simp [hne0 i0 j0]
    exact hm
  have h23 : (∃ (u : Fin d → K) (v : Fin p → K),
      (∀ i, u i ≠ 0) ∧ (∀ j, v j ≠ 0) ∧ ∀ i j, E i j = u i * v j) →
      ((∀ i j, E i j ≠ 0) ∧ E.rank = 1) := by
    rintro ⟨u, v, hu, hv, hE⟩
    have hne : ∀ i j, E i j ≠ 0 := fun i j => by rw [hE i j]; exact mul_ne_zero (hu i) (hv j)
    refine ⟨hne, ?_⟩
    have hEq : E = vecMulVec u v := by
      ext i j
      exact hE i j
    have hle : E.rank ≤ 1 := by
      rw [hEq]
      exact rank_vecMulVec_le u v
    have hge : 1 ≤ E.rank := by
      by_contra hlt
      have hr0 : E.rank = 0 := by omega
      have hbot : LinearMap.range E.mulVecLin = ⊥ :=
        Submodule.finrank_eq_zero.mp hr0
      let i0 : Fin d := ⟨0, by omega⟩
      let j0 : Fin p := ⟨0, by omega⟩
      have hmem : E.mulVecLin (Pi.single j0 1) ∈ (⊥ : Submodule K (Fin d → K)) := by
        rw [← hbot]
        exact ⟨Pi.single j0 1, rfl⟩
      rw [Submodule.mem_bot] at hmem
      have h0 : E i0 j0 = 0 := by
        have := congrFun hmem i0
        simpa [mulVecLin_apply, mulVec_single_one] using this
      exact hne i0 j0 h0
    omega
  have h32 : ((∀ i j, E i j ≠ 0) ∧ E.rank = 1) →
      (∃ (u : Fin d → K) (v : Fin p → K),
        (∀ i, u i ≠ 0) ∧ (∀ j, v j ≠ 0) ∧ ∀ i j, E i j = u i * v j) := by
    rintro ⟨hne, hr1⟩
    let i0 : Fin d := ⟨0, by omega⟩
    let j0 : Fin p := ⟨0, by omega⟩
    let u : Fin d → K := fun i => E i j0
    have hu_ne : ∀ i, u i ≠ 0 := fun i => hne i j0
    have hu_vec_ne : u ≠ 0 := fun h0 => hu_ne i0 (congrFun h0 i0)
    have hu_mem : u ∈ LinearMap.range E.mulVecLin := by
      refine ⟨Pi.single j0 1, ?_⟩
      ext i
      simp [u]
    have hspan_le : Submodule.span K ({u} : Set (Fin d → K)) ≤ LinearMap.range E.mulVecLin :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu_mem)
    have hspan_eq : Submodule.span K ({u} : Set (Fin d → K)) = LinearMap.range E.mulVecLin := by
      apply Submodule.eq_of_le_of_finrank_eq hspan_le
      rw [finrank_span_singleton hu_vec_ne]
      exact hr1.symm
    have hex_v : ∀ j : Fin p, ∃ c : K, c • u = E.mulVecLin (Pi.single j 1) := by
      intro j
      have hmem : E.mulVecLin (Pi.single j 1) ∈ Submodule.span K ({u} : Set (Fin d → K)) := by
        rw [hspan_eq]
        exact ⟨Pi.single j 1, rfl⟩
      exact Submodule.mem_span_singleton.mp hmem
    choose v hv using hex_v
    have hE_eq : ∀ i j, E i j = u i * v j := by
      intro i j
      have h := congrFun (hv j) i
      simp only [Pi.smul_apply, smul_eq_mul, mulVecLin_apply, mulVec_single_one,
        col_apply] at h
      rw [← h, mul_comm]
    refine ⟨u, v, hu_ne, fun j hv0 => ?_, hE_eq⟩
    have h0 := hE_eq i0 j
    rw [hv0, mul_zero] at h0
    exact hne i0 j h0
  tfae_have 1 → 2 := h12
  tfae_have 2 → 1 := h21
  tfae_have 2 → 3 := h23
  tfae_have 3 → 2 := h32
  tfae_finish

/-! ### Part 4: Resolution of thread follow-up remarks -/

private lemma nonconstant_universal_multiplier (d p : ℕ) (hp : 1 ≤ p) (hpd : p ≤ d) (hd : 2 ≤ d) :
    ∃ E : Matrix (Fin d) (Fin p) ℂ,
      (∀ D : Matrix (Fin d) (Fin p) ℂ, D.rank = p → (D ⊙ E).rank = p) ∧
      (∀ c : ℂ, ∃ i j, E i j ≠ c) := by
  let u : Fin d → ℂ := fun i => if i.val = 0 then 1 else 2
  let v : Fin p → ℂ := fun _ => 1
  let E : Matrix (Fin d) (Fin p) ℂ := fun i j => u i * v j
  have htfae := universal_tfae ℂ d p hp hpd E
  have hiff : (∀ D : Matrix (Fin d) (Fin p) ℂ, D.rank = p → (D ⊙ E).rank = p) ↔
      ∃ (u : Fin d → ℂ) (v : Fin p → ℂ),
        (∀ i, u i ≠ 0) ∧ (∀ j, v j ≠ 0) ∧ ∀ i j, E i j = u i * v j :=
    htfae.out 0 1
  have huniv : ∀ D : Matrix (Fin d) (Fin p) ℂ, D.rank = p → (D ⊙ E).rank = p := by
    refine hiff.mpr ⟨u, v, ?_, fun _ => one_ne_zero, fun _ _ => rfl⟩
    intro i
    dsimp only [u]
    split_ifs <;> norm_num
  refine ⟨E, huniv, fun c => ?_⟩
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  let j0 : Fin p := ⟨0, by omega⟩
  by_cases hc : c = 1
  · refine ⟨i1, j0, ?_⟩
    subst hc
    simp [E, u, v, i1]
  · refine ⟨i0, j0, ?_⟩
    simp [E, u, v, i0, Ne.symm hc]

private lemma exp_matrix_universal_iff (d p : ℕ) (hp : 1 ≤ p) (hpd : p ≤ d)
    (ω : Fin d → ℝ) (δ : Fin p → ℝ) :
    let E : Matrix (Fin d) (Fin p) ℂ :=
      fun i j => Complex.exp (-Complex.I * (ω i : ℂ) * (δ j : ℂ))
    (∀ D : Matrix (Fin d) (Fin p) ℂ, D.rank = p → (D ⊙ E).rank = p) ↔
      ∀ i1 i2 j1 j2, ∃ k : ℤ, (ω i1 - ω i2) * (δ j1 - δ j2) = 2 * Real.pi * (k : ℝ) := by
  intro E
  have htfae := universal_tfae ℂ d p hp hpd E
  have hiff : (∀ D : Matrix (Fin d) (Fin p) ℂ, D.rank = p → (D ⊙ E).rank = p) ↔
      ∃ (u : Fin d → ℂ) (v : Fin p → ℂ),
        (∀ i, u i ≠ 0) ∧ (∀ j, v j ≠ 0) ∧ ∀ i j, E i j = u i * v j :=
    htfae.out 0 1
  rw [hiff]
  have hminor_iff :
      (∀ i1 i2 j1 j2, E i1 j1 * E i2 j2 = E i1 j2 * E i2 j1) ↔
        ∀ i1 i2 j1 j2, ∃ k : ℤ, (ω i1 - ω i2) * (δ j1 - δ j2) = 2 * Real.pi * (k : ℝ) := by
    constructor
    · intro hm i1 i2 j1 j2
      have h := hm i1 i2 j1 j2
      simp only [E, ← Complex.exp_add] at h
      rw [Complex.exp_eq_exp_iff_exists_int] at h
      obtain ⟨k, hk⟩ := h
      have him := congrArg Complex.im hk
      simp only [Complex.add_im, Complex.mul_im, Complex.neg_im, Complex.neg_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.intCast_re, Complex.intCast_im, Complex.mul_re, Complex.re_ofNat,
        Complex.im_ofNat, mul_zero, zero_mul, add_zero, zero_add, mul_one, sub_zero,
        neg_zero] at him
      refine ⟨-k, ?_⟩
      push_cast
      linarith
    · intro hk i1 i2 j1 j2
      obtain ⟨k, hkeq⟩ := hk i1 i2 j1 j2
      simp only [E, ← Complex.exp_add]
      rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨-k, ?_⟩
      have hC : (((ω i1 - ω i2) * (δ j1 - δ j2) : ℝ) : ℂ) =
          ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) := by exact_mod_cast hkeq
      push_cast at hC ⊢
      linear_combination -Complex.I * hC
  rw [← hminor_iff]
  constructor
  · rintro ⟨u, v, _, _, hE⟩ i1 i2 j1 j2
    rw [hE i1 j1, hE i2 j2, hE i1 j2, hE i2 j1]
    ring
  · intro hm
    let i0 : Fin d := ⟨0, by omega⟩
    let j0 : Fin p := ⟨0, by omega⟩
    have hne : ∀ i j, E i j ≠ 0 := fun i j => Complex.exp_ne_zero _
    refine ⟨fun i => E i j0, fun j => E i0 j / E i0 j0, fun i => hne i j0,
      fun j => div_ne_zero (hne i0 j) (hne i0 j0), fun i j => ?_⟩
    have h := hm i i0 j j0
    field_simp [hne i0 j0]
    exact h

private lemma exp_matrix_counterexample (d p : ℕ) (hp2 : 2 ≤ p) (hpd : p ≤ d) :
    let E : Matrix (Fin d) (Fin p) ℂ :=
      fun i j => Complex.exp (-Complex.I * (((i.val : ℝ) + 1 : ℝ) : ℂ) *
        (((j.val : ℝ) + 1 : ℝ) : ℂ))
    ∃ D : Matrix (Fin d) (Fin p) ℂ, D.rank = p ∧ (D ⊙ E).rank < p := by
  intro E
  have hiff := exp_matrix_universal_iff d p (by omega) hpd
    (fun i : Fin d => (i.val : ℝ) + 1) (fun j : Fin p => (j.val : ℝ) + 1)
  have hnot : ¬ ∀ D : Matrix (Fin d) (Fin p) ℂ, D.rank = p → (D ⊙ E).rank = p := by
    intro hall
    have hk := hiff.mp hall ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩
    obtain ⟨k, hkeq⟩ := hk
    have h1 : (1 : ℝ) = 2 * Real.pi * (k : ℝ) := by
      simpa using hkeq
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hk_pos : (0 : ℝ) < (k : ℝ) := by nlinarith
    have hk_lt : (k : ℝ) < 1 := by nlinarith
    have hk1 : 0 < k := by exact_mod_cast hk_pos
    have hk2 : k < 1 := by exact_mod_cast hk_lt
    omega
  have hex : ∃ D : Matrix (Fin d) (Fin p) ℂ, D.rank = p ∧ (D ⊙ E).rank ≠ p := by
    by_contra hall
    exact hnot fun D hD => by_contra fun hne => hall ⟨D, hD, hne⟩
  obtain ⟨D, hD, hne⟩ := hex
  exact ⟨D, hD, lt_of_le_of_ne (D ⊙ E).rank_le_width hne⟩

end OMA.S_mo_390844_c2

open OMA.S_mo_390844_c2

theorem OMA.solution : type_of% @OMA.S_mo_390844_c2.main :=
  ⟨parent_main, universal_tfae,
    ⟨nonconstant_universal_multiplier, exp_matrix_universal_iff, exp_matrix_counterexample⟩⟩
