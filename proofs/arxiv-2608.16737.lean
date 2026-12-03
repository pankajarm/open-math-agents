import OMAStatements.S_arxiv_2608_16737

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_16737.main := by
  intro h b hb k
  by_cases hk0 : k = 0
  · subst hk0
    simp
  by_cases hlt : h < k
  · have hemp : (Finset.univ : Finset (Fin h)).powersetCard k = ∅ :=
      Finset.powersetCard_eq_empty.mpr (by simpa using hlt)
    rw [hemp, Finset.sum_empty, Nat.choose_eq_zero_of_lt hlt]
    simp
  have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
  have hkh : k ≤ h := not_lt.mp hlt
  have hh_pos : 0 < h := lt_of_lt_of_le hk_pos hkh
  have hh_real : (0 : ℝ) < h := Nat.cast_pos.mpr hh_pos
  let e : (Fin h → ℝ) → ℝ := fun x => ∑ T ∈ Finset.univ.powersetCard k, ∏ i ∈ T, x i
  let S : ℝ := ∑ i, b i
  change e b ≤ (h.choose k : ℝ) * (S / h) ^ k
  by_contra hgt
  push Not at hgt
  let Δ : Set (Fin h → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = S}
  have hΔ_closed : IsClosed Δ := by
    have hΔ_eq : Δ = (⋂ i : Fin h, (fun x : Fin h → ℝ => x i) ⁻¹' Set.Ici 0) ∩
        ((fun x : Fin h → ℝ => ∑ i, x i) ⁻¹' {S}) := by
      ext x; simp [Δ]
    rw [hΔ_eq]
    refine IsClosed.inter ?_ ?_
    · exact isClosed_iInter fun i => isClosed_Ici.preimage (continuous_apply i)
    · exact isClosed_singleton.preimage (continuous_finsetSum _ fun i _ => continuous_apply i)
  have hΔ_sub : Δ ⊆ Set.pi Set.univ (fun _ => Set.Icc 0 S) := by
    intro x hx i _
    refine ⟨hx.1 i, ?_⟩
    rw [← hx.2]
    exact Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)
  have hΔ_compact : IsCompact Δ :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hΔ_closed hΔ_sub
  have hΔ_nonempty : Δ.Nonempty := ⟨b, hb, rfl⟩
  let ε : ℝ := (e b - (h.choose k : ℝ) * (S / h) ^ k) / (2 * (∑ i, (b i) ^ 2 + 1))
  have hden_pos : 0 < 2 * (∑ i, (b i) ^ 2 + 1) := by
    have : (0 : ℝ) ≤ ∑ i, (b i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    linarith
  have hε_pos : 0 < ε := div_pos (by linarith) hden_pos
  let F : (Fin h → ℝ) → ℝ := fun x => e x - ε * ∑ i, (x i) ^ 2
  have hF_cont : Continuous F := by
    refine Continuous.sub ?_ ?_
    · exact continuous_finsetSum _ fun T _ => continuous_finsetProd _ fun i _ => continuous_apply i
    · exact continuous_const.mul (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2)
  obtain ⟨x, hxΔ, hxmax⟩ := hΔ_compact.exists_isMaxOn hΔ_nonempty hF_cont.continuousOn
  have hconst : ∀ i j : Fin h, x i = x j := by
    intro i j
    by_contra hne
    have hij : i ≠ j := fun h => hne (congrArg x h)
    let m : ℝ := (x i + x j) / 2
    let y : Fin h → ℝ := fun r => if r = i ∨ r = j then m else x r
    have hy_nonneg : ∀ r, 0 ≤ y r := fun r => by
      dsimp only [y, m]
      split_ifs
      · linarith [hxΔ.1 i, hxΔ.1 j]
      · exact hxΔ.1 r
    have hy_sum : ∑ r, y r = S := by
      have hdiff : ∑ r, (y r - x r) = 0 := by
        have hsub : ∑ r ∈ (Finset.univ : Finset (Fin h)), (y r - x r) =
            ∑ r ∈ ({i, j} : Finset (Fin h)), (y r - x r) := by
          refine (Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_).symm
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
          simp [y, hr.1, hr.2]
        rw [hsub, Finset.sum_pair hij]
        simp only [y, true_or, or_true, ↓reduceIte, m]
        ring
      rw [Finset.sum_sub_distrib] at hdiff
      linarith [hxΔ.2]
    have hyΔ : y ∈ Δ := ⟨hy_nonneg, hy_sum⟩
    have hsq_lt : ∑ r, (y r) ^ 2 < ∑ r, (x r) ^ 2 := by
      have hdiff : ∑ r, ((x r) ^ 2 - (y r) ^ 2) = (x i - x j) ^ 2 / 2 := by
        have hsub : ∑ r ∈ (Finset.univ : Finset (Fin h)), ((x r) ^ 2 - (y r) ^ 2) =
            ∑ r ∈ ({i, j} : Finset (Fin h)), ((x r) ^ 2 - (y r) ^ 2) := by
          refine (Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_).symm
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
          simp [y, hr.1, hr.2]
        rw [hsub, Finset.sum_pair hij]
        simp only [y, true_or, or_true, ↓reduceIte, m]
        ring
      rw [Finset.sum_sub_distrib] at hdiff
      have hpos : 0 < (x i - x j) ^ 2 / 2 := by
        have : x i - x j ≠ 0 := sub_ne_zero.mpr hne
        positivity
      linarith
    have he_le : e x ≤ e y := by
      let σ : Equiv.Perm (Fin h) := Equiv.swap i j
      have hbij : ∀ f : Finset (Fin h) → ℝ,
          ∑ T ∈ Finset.univ.powersetCard k, f (T.map σ.toEmbedding) =
            ∑ T ∈ Finset.univ.powersetCard k, f T := fun f => by
        refine Finset.sum_bij (fun T _ => T.map σ.toEmbedding) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro T hT
          rw [Finset.mem_powersetCard] at hT ⊢
          exact ⟨Finset.subset_univ _, by rw [Finset.card_map, hT.2]⟩
        · intro T₁ _ T₂ _ heq
          ext r
          have := Finset.ext_iff.mp heq (σ r)
          simpa using this
        · intro T hT
          refine ⟨T.map σ.toEmbedding, ?_, ?_⟩
          · rw [Finset.mem_powersetCard] at hT ⊢
            exact ⟨Finset.subset_univ _, by rw [Finset.card_map, hT.2]⟩
          · ext r
            simp [σ]
      have h2x : 2 * e x = ∑ T ∈ Finset.univ.powersetCard k,
          (∏ r ∈ T, x r + ∏ r ∈ T.map σ.toEmbedding, x r) := by
        rw [Finset.sum_add_distrib, hbij (fun T => ∏ r ∈ T, x r)]
        dsimp only [e]; ring
      have h2y : 2 * e y = ∑ T ∈ Finset.univ.powersetCard k,
          (∏ r ∈ T, y r + ∏ r ∈ T.map σ.toEmbedding, y r) := by
        rw [Finset.sum_add_distrib, hbij (fun T => ∏ r ∈ T, y r)]
        dsimp only [e]; ring
      have hsum_le : 2 * e x ≤ 2 * e y := by
        rw [h2x, h2y]
        refine Finset.sum_le_sum fun T _ => ?_
        have hprod_map : ∀ z : Fin h → ℝ,
            ∏ r ∈ T.map σ.toEmbedding, z r = ∏ r ∈ T, z (σ r) := fun z =>
          Finset.prod_map T σ.toEmbedding z
        rw [hprod_map x, hprod_map y]
        by_cases hi : i ∈ T <;> by_cases hj : j ∈ T
        · let R := (T.erase i).erase j
          have hjR : j ∈ T.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
          have hT_eq : ∀ z : Fin h → ℝ, ∏ r ∈ T, z r = z i * z j * ∏ r ∈ R, z r := fun z => by
            rw [← Finset.mul_prod_erase T z hi, ← Finset.mul_prod_erase (T.erase i) z hjR]
            ring
          have hT_swap : ∀ z : Fin h → ℝ, ∏ r ∈ T, z (σ r) = z i * z j * ∏ r ∈ R, z r := fun z => by
            rw [← Finset.mul_prod_erase T (fun r => z (σ r)) hi,
                ← Finset.mul_prod_erase (T.erase i) (fun r => z (σ r)) hjR]
            have hR : ∏ r ∈ R, z (σ r) = ∏ r ∈ R, z r := by
              refine Finset.prod_congr rfl fun r hr => ?_
              have h1 : r ≠ j := (Finset.mem_erase.mp hr).1
              have h2 : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
              simp [σ, Equiv.swap_apply_of_ne_of_ne h2 h1]
            rw [hR]
            simp only [σ, Equiv.swap_apply_left, Equiv.swap_apply_right]
            ring
          have hyR : ∏ r ∈ R, y r = ∏ r ∈ R, x r := by
            refine Finset.prod_congr rfl fun r hr => ?_
            have h1 : r ≠ j := (Finset.mem_erase.mp hr).1
            have h2 : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
            simp [y, h1, h2]
          have hR_nn : 0 ≤ ∏ r ∈ R, x r := Finset.prod_nonneg fun r _ => hxΔ.1 r
          rw [hT_eq x, hT_swap x, hT_eq y, hT_swap y, hyR]
          simp only [y, true_or, or_true, ↓reduceIte, m]
          have hsq : x i * x j ≤ ((x i + x j) / 2) * ((x i + x j) / 2) := by
            nlinarith [sq_nonneg (x i - x j)]
          nlinarith
        · let R := T.erase i
          have hT_eq : ∀ z : Fin h → ℝ, ∏ r ∈ T, z r = z i * ∏ r ∈ R, z r := fun z =>
            (Finset.mul_prod_erase T z hi).symm
          have hT_swap : ∀ z : Fin h → ℝ, ∏ r ∈ T, z (σ r) = z j * ∏ r ∈ R, z r := fun z => by
            rw [← Finset.mul_prod_erase T (fun r => z (σ r)) hi]
            simp only [σ, Equiv.swap_apply_left]
            congr 1
            refine Finset.prod_congr rfl fun r hr => ?_
            have h1 : r ≠ i := (Finset.mem_erase.mp hr).1
            have h2 : r ≠ j := fun h => hj (h ▸ Finset.mem_erase.mp hr |>.2)
            simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
          have hyR : ∏ r ∈ R, y r = ∏ r ∈ R, x r := by
            refine Finset.prod_congr rfl fun r hr => ?_
            have h1 : r ≠ i := (Finset.mem_erase.mp hr).1
            have h2 : r ≠ j := fun h => hj (h ▸ (Finset.mem_erase.mp hr).2)
            simp [y, h1, h2]
          rw [hT_eq x, hT_swap x, hT_eq y, hT_swap y, hyR]
          simp only [y, true_or, or_true, ↓reduceIte, m]
          ring_nf; rfl
        · let R := T.erase j
          have hT_eq : ∀ z : Fin h → ℝ, ∏ r ∈ T, z r = z j * ∏ r ∈ R, z r := fun z =>
            (Finset.mul_prod_erase T z hj).symm
          have hT_swap : ∀ z : Fin h → ℝ, ∏ r ∈ T, z (σ r) = z i * ∏ r ∈ R, z r := fun z => by
            rw [← Finset.mul_prod_erase T (fun r => z (σ r)) hj]
            simp only [σ, Equiv.swap_apply_right]
            congr 1
            refine Finset.prod_congr rfl fun r hr => ?_
            have h1 : r ≠ j := (Finset.mem_erase.mp hr).1
            have h2 : r ≠ i := fun h => hi (h ▸ (Finset.mem_erase.mp hr).2)
            simp [Equiv.swap_apply_of_ne_of_ne h2 h1]
          have hyR : ∏ r ∈ R, y r = ∏ r ∈ R, x r := by
            refine Finset.prod_congr rfl fun r hr => ?_
            have h1 : r ≠ j := (Finset.mem_erase.mp hr).1
            have h2 : r ≠ i := fun h => hi (h ▸ (Finset.mem_erase.mp hr).2)
            simp [y, h1, h2]
          rw [hT_eq x, hT_swap x, hT_eq y, hT_swap y, hyR]
          simp only [y, true_or, or_true, ↓reduceIte, m]
          ring_nf; rfl
        · have hyT : ∀ r ∈ T, y r = x r := fun r hr => by
            have h1 : r ≠ i := fun h => hi (h ▸ hr)
            have h2 : r ≠ j := fun h => hj (h ▸ hr)
            simp [y, h1, h2]
          have hσT : ∀ r ∈ T, σ r = r := fun r hr => by
            have h1 : r ≠ i := fun h => hi (h ▸ hr)
            have h2 : r ≠ j := fun h => hj (h ▸ hr)
            simp [σ, Equiv.swap_apply_of_ne_of_ne h1 h2]
          have h1 : ∏ r ∈ T, y r = ∏ r ∈ T, x r := Finset.prod_congr rfl hyT
          have h2 : ∏ r ∈ T, y (σ r) = ∏ r ∈ T, x (σ r) :=
            Finset.prod_congr rfl fun r hr => by rw [hσT r hr, hyT r hr]
          linarith
      linarith
    have hFlt : F x < F y := by
      dsimp only [F]
      nlinarith
    exact not_lt.mpr (hxmax hyΔ) hFlt
  let i0 : Fin h := ⟨0, hh_pos⟩
  have hx_val : ∀ i : Fin h, x i = S / h := by
    have hsum : (h : ℝ) * x i0 = S := by
      have hxsum : ∑ i : Fin h, x i = S := hxΔ.2
      have : ∑ i : Fin h, x i = ∑ _i : Fin h, x i0 := Finset.sum_congr rfl fun i _ => hconst i i0
      rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hxsum
      exact hxsum
    intro i
    rw [hconst i i0, ← hsum, mul_div_cancel_left₀ _ (ne_of_gt hh_real)]
  have hex : e x = (h.choose k : ℝ) * (S / h) ^ k := by
    dsimp only [e]
    have hprod : ∀ T ∈ (Finset.univ : Finset (Fin h)).powersetCard k,
        ∏ i ∈ T, x i = (S / h) ^ k := fun T hT => by
      rw [Finset.mem_powersetCard] at hT
      calc ∏ i ∈ T, x i = ∏ _i ∈ T, (S / h) := Finset.prod_congr rfl fun i _ => hx_val i
        _ = (S / h) ^ T.card := Finset.prod_const _
        _ = (S / h) ^ k := by rw [hT.2]
    rw [Finset.sum_congr rfl hprod, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hFx_le : F x ≤ (h.choose k : ℝ) * (S / h) ^ k := by
    dsimp only [F]
    rw [hex]
    have hsq_nn : 0 ≤ ∑ i, (x i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    nlinarith
  have hFb_gt : (h.choose k : ℝ) * (S / h) ^ k < F b := by
    dsimp only [F, ε]
    have h1 : (e b - (h.choose k : ℝ) * (S / h) ^ k) / (2 * (∑ i, (b i) ^ 2 + 1)) *
        ∑ i, (b i) ^ 2 ≤ (e b - (h.choose k : ℝ) * (S / h) ^ k) / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    linarith
  exact not_lt.mpr (hxmax ⟨hb, rfl⟩) (lt_of_le_of_lt hFx_le hFb_gt)
