import OMAStatements.S_arxiv_2509_04607

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_04607.main := by
  intro Λ Ξ _ _ _ _ _ _ p hp hrank Γ hanti hfin hinf
  have hker_ne : ∃ x : Λ, p x = 0 ∧ x ≠ 0 := by
    by_contra hall
    push_neg at hall
    have hinj : Function.Injective p := by
      intro a b hab
      have h0 : p (a - b) = 0 := by rw [map_sub, hab, sub_self]
      exact sub_eq_zero.mp (hall (a - b) h0)
    let e : Λ ≃ₗ[ℤ] Ξ :=
      { toFun := p
        map_add' := p.map_add
        map_smul' := fun c a => by simp [map_zsmul]
        invFun := Function.surjInv hp
        left_inv := fun a => hinj (Function.surjInv_eq hp (p a))
        right_inv := Function.surjInv_eq hp }
    have heq : Module.finrank ℤ Λ = Module.finrank ℤ Ξ := e.finrank_eq
    omega
  obtain ⟨x, hpx, hx0⟩ := hker_ne
  have hkx_ne : ∀ k : ℕ, 0 < k → (k : ℤ) • x ≠ 0 := fun k hk => by
    intro h
    have hkZ : (k : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    rcases smul_eq_zero.mp h with h1 | h2
    · exact hkZ h1
    · exact hx0 h2
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
  have hex_not : ∀ k : Fin M, ∃ N : ℕ, ((k.val + 1 : ℕ) : ℤ) • x ∉ Γ N := by
    intro k
    by_contra hall
    push_neg at hall
    have hmem : ((k.val + 1 : ℕ) : ℤ) • x ∈ ⨅ n, Γ n := AddSubgroup.mem_iInf.mpr hall
    rw [hinf, AddSubgroup.mem_bot] at hmem
    exact hkx_ne (k.val + 1) (Nat.succ_pos _) hmem
  choose N hN using hex_not
  let N₀ : ℕ := Finset.univ.sup N
  refine ⟨N₀, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have hnot_mem : ∀ k : ℕ, 1 ≤ k → k ≤ M → (k : ℤ) • x ∉ Γ n := by
    intro k hk1 hkM hmem
    let kf : Fin M := ⟨k - 1, by omega⟩
    have hle : N kf ≤ n := (Finset.le_sup (f := N) (Finset.mem_univ kf)).trans hn
    have hsub : Γ n ≤ Γ (N kf) := hanti hle
    have hk_eq : kf.val + 1 = k := by dsimp [kf]; omega
    exact hN kf (hk_eq ▸ hsub hmem)
  haveI : Finite (Λ ⧸ Γ n) := AddSubgroup.finite_quotient_of_finiteIndex
  haveI : Fintype (Λ ⧸ Γ n) := Fintype.ofFinite (Λ ⧸ Γ n)
  let φ : (Λ ⧸ Γ n) →+ (Ξ ⧸ (Γ n).map p) :=
    QuotientAddGroup.map (Γ n) ((Γ n).map p) p (by
      intro a ha
      exact ⟨a, ha, rfl⟩)
  have hφ_surj : Function.Surjective φ := by
    intro y
    obtain ⟨ξ, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨a, rfl⟩ := hp ξ
    exact ⟨QuotientAddGroup.mk a, rfl⟩
  let eiso : ((Λ ⧸ Γ n) ⧸ φ.ker) ≃+ (Ξ ⧸ (Γ n).map p) :=
    QuotientAddGroup.quotientKerEquivOfSurjective φ hφ_surj
  have hcard_quot : Nat.card ((Λ ⧸ Γ n) ⧸ φ.ker) = ((Γ n).map p).index := by
    rw [AddSubgroup.index, Nat.card_congr eiso.toEquiv]
  have hlagrange : Nat.card (φ.ker) * ((Γ n).map p).index = (Γ n).index := by
    rw [← hcard_quot, AddSubgroup.index]
    have h := AddSubgroup.card_mul_index φ.ker
    rw [AddSubgroup.index] at h
    simpa [mul_comm] using h
  have hker_card : M + 1 ≤ Nat.card φ.ker := by
    let f : Fin (M + 1) → φ.ker := fun i =>
      ⟨QuotientAddGroup.mk ((i.val : ℤ) • x), by
        rw [AddMonoidHom.mem_ker]
        change QuotientAddGroup.mk (p ((i.val : ℤ) • x)) = 0
        rw [map_zsmul, hpx, smul_zero]
        rfl⟩
    have hf_inj : Function.Injective f := by
      intro i j hij
      have hmk : (QuotientAddGroup.mk ((i.val : ℤ) • x) : Λ ⧸ Γ n) =
          QuotientAddGroup.mk ((j.val : ℤ) • x) := congrArg Subtype.val hij
      rw [QuotientAddGroup.eq] at hmk
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hsub : (((j.val - i.val : ℕ) : ℤ) • x) ∈ Γ n := by
          have heq : -((i.val : ℤ) • x) + ((j.val : ℤ) • x) = ((j.val - i.val : ℕ) : ℤ) • x := by
            rw [Nat.cast_sub (le_of_lt hlt), sub_smul]; abel
          rwa [← heq]
        exact hnot_mem (j.val - i.val) (by omega) (by omega) hsub
      · have hsub : (((i.val - j.val : ℕ) : ℤ) • x) ∈ Γ n := by
          have heq : -(-((i.val : ℤ) • x) + ((j.val : ℤ) • x)) = ((i.val - j.val : ℕ) : ℤ) • x := by
            rw [Nat.cast_sub (le_of_lt hgt), sub_smul]; abel
          rw [← heq]
          exact (Γ n).neg_mem hmk
        exact hnot_mem (i.val - j.val) (by omega) (by omega) hsub
    haveI : Fintype φ.ker := Fintype.ofFinite φ.ker
    rw [Nat.card_eq_fintype_card]
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective f hf_inj
  have hidx_pos : 0 < ((Γ n).index : ℝ) := by
    have hpos : 0 < (Γ n).index := Nat.pos_of_ne_zero (AddSubgroup.index_ne_zero_of_finite)
    exact_mod_cast hpos
  have hker_pos : (0 : ℝ) < (Nat.card φ.ker : ℝ) := by
    have : 0 < Nat.card φ.ker := by omega
    exact_mod_cast this
  have hratio : (((Γ n).map p).index : ℝ) / ((Γ n).index : ℝ) ≤ 1 / ((M : ℝ) + 1) := by
    have hlagR : (Nat.card φ.ker : ℝ) * (((Γ n).map p).index : ℝ) = ((Γ n).index : ℝ) := by
      exact_mod_cast hlagrange
    have hker_ge : ((M : ℝ) + 1) ≤ (Nat.card φ.ker : ℝ) := by
      exact_mod_cast hker_card
    have h1 : (((Γ n).map p).index : ℝ) / ((Γ n).index : ℝ) = 1 / (Nat.card φ.ker : ℝ) := by
      rw [← hlagR]
      have hmap_ne : (((Γ n).map p).index : ℝ) ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hlagR
        linarith
      field_simp [hker_pos.ne', hmap_ne]
    rw [h1]
    exact one_div_le_one_div_of_le (by positivity) hker_ge
  exact lt_of_le_of_lt hratio hM
