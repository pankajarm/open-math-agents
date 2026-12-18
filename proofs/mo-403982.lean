import OMAStatements.S_mo_403982

open OMA.S_mo_403982

namespace OMA.P_mo_403982

/-! ### Part 1: Natural map & `𝔪`-torsion factorization -/

private lemma residue_smul_one {R : Type} [CommRing R] [IsLocalRing R] (r : R) :
    r • (1 : IsLocalRing.ResidueField R) = IsLocalRing.residue R r := by
  rw [Algebra.smul_def, mul_one]
  rfl

private lemma part1a (R : Type) [CommRing R] [IsLocalRing R]
    (M : Type) [AddCommGroup M] [Module R M] :
    socle R M ≤ localCohomZero R M ∧
    Function.Injective (evalMap R M) ∧
    LinearMap.range (evalMap R M) = socle R M ∧
    (∀ f : IsLocalRing.ResidueField R →ₗ[R] M, evalMap R M f ∈ localCohomZero R M) ∧
    ((∀ x ∈ localCohomZero R M, ∃ f : IsLocalRing.ResidueField R →ₗ[R] M, evalMap R M f = x) ↔
      localCohomZero R M = socle R M) := by
  have hle : socle R M ≤ localCohomZero R M := by
    intro x hx
    refine ⟨1, fun r hr => ?_⟩
    rw [pow_one] at hr
    exact hx r hr
  have hinj : Function.Injective (evalMap R M) := by
    intro f g hfg
    ext z
    rcases IsLocalRing.residue_surjective z with ⟨r, rfl⟩
    rw [← residue_smul_one r, map_smul, map_smul]
    exact congrArg (r • ·) hfg
  have hrange : LinearMap.range (evalMap R M) = socle R M := by
    ext x
    simp only [LinearMap.mem_range]
    constructor
    · rintro ⟨f, rfl⟩ r hr
      change r • f 1 = 0
      have h0 : IsLocalRing.residue R r = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hr
      rw [← map_smul, residue_smul_one, h0, map_zero]
    · intro hx
      let f : IsLocalRing.ResidueField R →ₗ[R] M :=
        Submodule.liftQ (IsLocalRing.maximalIdeal R) (LinearMap.toSpanSingleton R M x) (by
          intro r hr
          rw [LinearMap.mem_ker]
          exact hx r hr)
      refine ⟨f, ?_⟩
      change (1 : R) • x = x
      exact one_smul R x
  refine ⟨hle, hinj, hrange, fun f => hle (hrange ▸ ⟨f, rfl⟩), ?_⟩
  constructor
  · intro hsurj
    apply le_antisymm _ hle
    intro x hx
    rw [← hrange]
    exact hsurj x hx
  · intro heq x hx
    rw [heq, ← hrange] at hx
    exact hx

private lemma part1b (R : Type) [CommRing R] [IsLocalRing R] :
    Nonempty ((IsLocalRing.ResidueField R →ₗ[R] IsLocalRing.ResidueField R) ≃+*
      IsLocalRing.ResidueField R) ∧
    Function.Bijective (evalMap R (IsLocalRing.ResidueField R)) := by
  have ⟨_, hinj, hrange, _, _⟩ := part1a R (IsLocalRing.ResidueField R)
  have hsurj : Function.Surjective (evalMap R (IsLocalRing.ResidueField R)) := by
    intro z
    have hz : z ∈ socle R (IsLocalRing.ResidueField R) := by
      intro r hr
      rw [Algebra.smul_def]
      change IsLocalRing.residue R r * z = 0
      have h0 : IsLocalRing.residue R r = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hr
      rw [h0, zero_mul]
    rw [← hrange] at hz
    exact hz
  have hbij : Function.Bijective (evalMap R (IsLocalRing.ResidueField R)) := ⟨hinj, hsurj⟩
  refine ⟨⟨RingEquiv.ofBijective
    ({ toFun := evalMap R (IsLocalRing.ResidueField R)
       map_one' := rfl
       map_mul' := fun f g => by
         change f (g 1) = f 1 * g 1
         rcases IsLocalRing.residue_surjective (g 1) with ⟨r, hr⟩
         rw [← hr, ← residue_smul_one r, map_smul, residue_smul_one, Algebra.smul_def, mul_comm]
         rfl
       map_zero' := rfl
       map_add' := fun _ _ => rfl } :
      (IsLocalRing.ResidueField R →ₗ[R] IsLocalRing.ResidueField R) →+* IsLocalRing.ResidueField R) hbij⟩, hbij⟩

/-! ### Part 2: Koszul cochain complex & compactness -/

private lemma koszulSign_swap {d : ℕ} (I : Finset (Fin d)) {i j : Fin d}
    (hi : i ∈ I) (hj : j ∈ I) (hne : i ≠ j) :
    koszulSign i I * koszulSign j (I.erase i) = -(koszulSign j I * koszulSign i (I.erase j)) := by
  unfold koszulSign
  rw [← pow_add, ← pow_add]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- i < j: j ∉ I.filter (· < i), and i ∈ I.filter (· < j)
    have h1 : (I.erase j).filter (· < i) = I.filter (· < i) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨_, hk⟩, hki⟩; exact ⟨hk, hki⟩
      · rintro ⟨hk, hki⟩; exact ⟨⟨ne_of_lt (lt_trans hki hlt), hk⟩, hki⟩
    have h2 : I.filter (· < j) = insert i ((I.erase i).filter (· < j)) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨hk, hkj⟩
        by_cases hki : k = i
        · left; exact hki
        · right; exact ⟨⟨hki, hk⟩, hkj⟩
      · rintro (rfl | ⟨⟨_, hk⟩, hkj⟩)
        · exact ⟨hi, hlt⟩
        · exact ⟨hk, hkj⟩
    have hnot : i ∉ (I.erase i).filter (· < j) := by simp
    rw [h1, h2, Finset.card_insert_of_notMem hnot]
    have hexp : (I.filter (· < i)).card + ((I.erase i).filter (· < j)).card + 1 =
        ((I.erase i).filter (· < j)).card + 1 + (I.filter (· < i)).card := by omega
    rw [← hexp, pow_succ]
    ring
  · -- j < i: symmetric
    have h1 : (I.erase i).filter (· < j) = I.filter (· < j) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨_, hk⟩, hkj⟩; exact ⟨hk, hkj⟩
      · rintro ⟨hk, hkj⟩; exact ⟨⟨ne_of_lt (lt_trans hkj hgt), hk⟩, hkj⟩
    have h2 : I.filter (· < i) = insert j ((I.erase j).filter (· < i)) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨hk, hki⟩
        by_cases hkj : k = j
        · left; exact hkj
        · right; exact ⟨⟨hkj, hk⟩, hki⟩
      · rintro (rfl | ⟨⟨_, hk⟩, hki⟩)
        · exact ⟨hj, hgt⟩
        · exact ⟨hk, hki⟩
    have hnot : j ∉ (I.erase j).filter (· < i) := by simp
    rw [h1, h2, Finset.card_insert_of_notMem hnot]
    have hexp : ((I.erase j).filter (· < i)).card + 1 + (I.filter (· < j)).card =
        (I.filter (· < j)).card + ((I.erase j).filter (· < i)).card + 1 := by omega
    rw [hexp, pow_succ]
    ring

private lemma part2a (d : ℕ) (R : Type) [CommRing R] [IsLocalRing R] (x : Fin d → R)
    (M : Type) [AddCommGroup M] [Module R M] (p : ℕ) (f : KoszulCochain d M p) :
    koszulCodiff x M (p + 1) (koszulCodiff x M p f) = 0 := by
  funext I
  change ∑ i ∈ I.1.attach,
      koszulSign i.1 I.1 • (x i.1 •
        ∑ j ∈ (I.1.erase i.1).attach,
          koszulSign j.1 (I.1.erase i.1) • (x j.1 • f ⟨(I.1.erase i.1).erase j.1, _⟩)) = 0
  let S := (I.1 ×ˢ I.1).filter (fun ab => ab.1 ≠ ab.2)
  let term (ab : Fin d × Fin d) : M :=
    if h : ab.1 ∈ I.1 ∧ ab.2 ∈ I.1 ∧ ab.1 ≠ ab.2 then
      (koszulSign ab.1 I.1 * koszulSign ab.2 (I.1.erase ab.1)) •
        ((x ab.1 * x ab.2) • f ⟨(I.1.erase ab.1).erase ab.2, by
          have h1 := Finset.card_erase_of_mem h.1
          have h2 := Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h.2.2.symm, h.2.1⟩)
          rw [h2, h1, I.2]; omega⟩)
    else 0
  have hrewrite :
      (∑ i ∈ I.1.attach,
        koszulSign i.1 I.1 • (x i.1 •
          ∑ j ∈ (I.1.erase i.1).attach,
            koszulSign j.1 (I.1.erase i.1) • (x j.1 • f ⟨(I.1.erase i.1).erase j.1, by
              have h1 := Finset.card_erase_of_mem i.2
              have h2 := Finset.card_erase_of_mem j.2
              rw [h2, h1, I.2]; omega⟩))) =
      ∑ ab ∈ S, term ab := by
    have hinner : ∀ i : { k // k ∈ I.1 },
        koszulSign i.1 I.1 • (x i.1 •
          ∑ j ∈ (I.1.erase i.1).attach,
            koszulSign j.1 (I.1.erase i.1) • (x j.1 • f ⟨(I.1.erase i.1).erase j.1, by
              have h1 := Finset.card_erase_of_mem i.2
              have h2 := Finset.card_erase_of_mem j.2
              rw [h2, h1, I.2]; omega⟩)) =
        ∑ j ∈ I.1.erase i.1, term (i.1, j) := by
      intro i
      rw [Finset.smul_sum, Finset.smul_sum]
      rw [← Finset.sum_attach (I.1.erase i.1) (fun j => term (i.1, j))]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj := Finset.mem_erase.mp j.2
      have hcond : i.1 ∈ I.1 ∧ j.1 ∈ I.1 ∧ i.1 ≠ j.1 := ⟨i.2, hj.2, hj.1.symm⟩
      simp only [term, dif_pos hcond]
      rw [mul_smul, mul_smul, smul_comm (x i.1) (koszulSign j.1 (I.1.erase i.1))]
    rw [Finset.sum_congr rfl (fun i _ => hinner i), Finset.sum_attach I.1 (fun i => ∑ j ∈ I.1.erase i, term (i, j))]
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => (p.1, p.2)) ?_ ?_ ?_ ?_
    · intro ⟨i, j⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_erase] at hp
      simp only [S, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hp.1, hp.2.2⟩, hp.2.1.symm⟩
    · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
      simp only [Prod.mk.injEq] at h
      exact Sigma.ext h.1 (heq_of_eq h.2)
    · intro ⟨i, j⟩ hp
      simp only [S, Finset.mem_filter, Finset.mem_product] at hp
      exact ⟨⟨i, j⟩, Finset.mem_sigma.mpr ⟨hp.1.1, Finset.mem_erase.mpr ⟨hp.2.symm, hp.1.2⟩⟩, rfl⟩
    · intro _ _; rfl
  rw [hrewrite]
  have hanti : ∀ ab ∈ S, term (ab.2, ab.1) = -term ab := by
    intro ⟨a, b⟩ hab
    simp only [S, Finset.mem_filter, Finset.mem_product] at hab
    have h1 : a ∈ I.1 ∧ b ∈ I.1 ∧ a ≠ b := ⟨hab.1.1, hab.1.2, hab.2⟩
    have h2 : b ∈ I.1 ∧ a ∈ I.1 ∧ b ≠ a := ⟨hab.1.2, hab.1.1, hab.2.symm⟩
    simp only [term, dif_pos h1, dif_pos h2]
    have hsign := koszulSign_swap I.1 hab.1.1 hab.1.2 hab.2
    have hsign' : koszulSign b I.1 * koszulSign a (I.1.erase b) = -(koszulSign a I.1 * koszulSign b (I.1.erase a)) := by
      rw [hsign, neg_neg]
    have herase : (I.1.erase b).erase a = (I.1.erase a).erase b := Finset.erase_right_comm
    have hf_eq : f ⟨(I.1.erase b).erase a, by
        have h1' := Finset.card_erase_of_mem hab.1.2
        have h2' := Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.2, hab.1.1⟩)
        rw [h2', h1', I.2]; omega⟩ =
      f ⟨(I.1.erase a).erase b, by
        have h1' := Finset.card_erase_of_mem hab.1.1
        have h2' := Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.2.symm, hab.1.2⟩)
        rw [h2', h1', I.2]; omega⟩ := congrArg f (Subtype.ext herase)
    rw [hsign', neg_smul, mul_comm (x b) (x a), hf_eq]
  -- Partition S into S_lt (a < b) and S_gt (b < a)
  let Slt := S.filter (fun ab => ab.1 < ab.2)
  let Sgt := S.filter (fun ab => ab.2 < ab.1)
  have hS : S = Slt ∪ Sgt := by
    ext ⟨a, b⟩
    simp only [S, Slt, Sgt, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨h1, h2⟩
      rcases lt_or_gt_of_ne h2 with h | h
      · exact Or.inl ⟨⟨h1, h2⟩, h⟩
      · exact Or.inr ⟨⟨h1, h2⟩, h⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj : Disjoint Slt Sgt := by
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ h1 h2
    simp only [Slt, Sgt, Finset.mem_filter] at h1 h2
    exact absurd (lt_trans h1.2 h2.2) (lt_irrefl a)
  rw [hS, Finset.sum_union hdisj]
  have hbij_gt : ∑ ab ∈ Sgt, term ab = ∑ ab ∈ Slt, -term ab := by
    refine Finset.sum_bij (fun ab _ => (ab.2, ab.1)) ?_ ?_ ?_ ?_
    · intro ⟨a, b⟩ h
      simp only [S, Slt, Sgt, Finset.mem_filter, Finset.mem_product] at h ⊢
      exact ⟨⟨⟨h.1.1.2, h.1.1.1⟩, h.1.2.symm⟩, h.2⟩
    · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1
    · intro ⟨a, b⟩ h
      simp only [S, Slt, Sgt, Finset.mem_filter, Finset.mem_product] at h
      refine ⟨(b, a), ?_, rfl⟩
      simp only [S, Sgt, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨⟨h.1.1.2, h.1.1.1⟩, h.1.2.symm⟩, h.2⟩
    · intro ⟨a, b⟩ h
      have hS_mem : (b, a) ∈ S := by
        simp only [S, Sgt, Finset.mem_filter, Finset.mem_product] at h ⊢
        exact ⟨⟨h.1.1.2, h.1.1.1⟩, h.1.2.symm⟩
      exact hanti (b, a) hS_mem
  rw [hbij_gt, Finset.sum_neg_distrib, add_neg_cancel]

private lemma not_linearIndependent_fin_succ (K : Type) [Field K] :
    ∀ (n : ℕ) (v : Fin (n + 1) → (Fin n → K)), ¬ LinearIndependent K v
  | 0, v, hv => by
    have h0 : v 0 = 0 := funext fun i => Fin.elim0 i
    exact hv.ne_zero 0 h0
  | n + 1, v, hv => by
    by_cases hall : ∀ i : Fin (n + 2), v i 0 = 0
    · let w : Fin (n + 1) → (Fin n → K) := fun i j => v i.castSucc j.succ
      apply not_linearIndependent_fin_succ K n w
      rw [linearIndependent_iff'] at hv ⊢
      intro s g hsum i hi
      have hsum' : ∑ k ∈ s.map ⟨Fin.castSucc, Fin.castSucc_injective _⟩,
          (if h : ∃ j : Fin (n + 1), j.castSucc = k then g h.choose else 0) • v k = 0 := by
        rw [Finset.sum_map]
        funext r
        rw [Finset.sum_apply, Pi.zero_apply]
        refine Fin.cases ?_ ?_ r
        · simp [hall]
        · intro j
          have hj := congrFun hsum j
          rw [Finset.sum_apply, Pi.zero_apply] at hj
          rw [← hj]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hex : ∃ t : Fin (n + 1), t.castSucc = k.castSucc := ⟨k, rfl⟩
          have hch : hex.choose = k := Fin.castSucc_injective _ hex.choose_spec
          simp [hex, hch, w]
      have h0 := hv _ _ hsum' i.castSucc (Finset.mem_map.mpr ⟨i, hi, rfl⟩)
      have hex : ∃ t : Fin (n + 1), t.castSucc = i.castSucc := ⟨i, rfl⟩
      have hch : hex.choose = i := Fin.castSucc_injective _ hex.choose_spec
      simpa [hex, hch] using h0
    · push_neg at hall
      rcases hall with ⟨i₀, hi₀⟩
      let w : Fin (n + 1) → (Fin n → K) := fun i j =>
        v (i₀.succAbove i) j.succ - (v (i₀.succAbove i) 0 * (v i₀ 0)⁻¹) • v i₀ j.succ
      apply not_linearIndependent_fin_succ K n w
      rw [linearIndependent_iff'] at hv ⊢
      intro s g hsum i hi
      let c₀ : K := - ∑ k ∈ s, g k * (v (i₀.succAbove k) 0 * (v i₀ 0)⁻¹)
      let g' : Fin (n + 2) → K := fun m =>
        if h : m = i₀ then c₀
        else if h' : ∃ k : Fin (n + 1), i₀.succAbove k = m then g h'.choose else 0
      have hsum' : ∑ m ∈ insert i₀ (s.map ⟨i₀.succAbove, i₀.succAbove_right_injective⟩), g' m • v m = 0 := by
        rw [Finset.sum_insert (by simp [Fin.succAbove_ne]), Finset.sum_map]
        funext r
        rw [Pi.add_apply, Finset.sum_apply, Pi.zero_apply]
        have hg'0 : g' i₀ = c₀ := dif_pos rfl
        rw [hg'0]
        refine Fin.cases ?_ ?_ r
        · simp only [Pi.smul_apply, smul_eq_mul, c₀, neg_mul, Finset.sum_mul, Function.Embedding.coeFn_mk]
          have hterm : ∀ k ∈ s, g' (i₀.succAbove k) * v (i₀.succAbove k) 0 =
              g k * (v (i₀.succAbove k) 0 * (v i₀ 0)⁻¹) * v i₀ 0 := by
            intro k _
            have hne : i₀.succAbove k ≠ i₀ := Fin.succAbove_ne i₀ k
            have hex : ∃ t : Fin (n + 1), i₀.succAbove t = i₀.succAbove k := ⟨k, rfl⟩
            have hch : hex.choose = k := i₀.succAbove_right_injective hex.choose_spec
            simp only [g', dif_neg hne, dif_pos hex, hch]
            rw [mul_assoc, mul_assoc, inv_mul_cancel₀ hi₀, mul_one]
          rw [Finset.sum_congr rfl hterm, neg_add_cancel]
        · intro j
          have hj := congrFun hsum j
          rw [Finset.sum_apply, Pi.zero_apply] at hj
          rw [← hj]
          simp only [Pi.smul_apply, smul_eq_mul, c₀, neg_mul, Finset.sum_mul, w, mul_sub,
            Function.Embedding.coeFn_mk]
          rw [Finset.sum_sub_distrib, sub_eq_add_neg, add_comm]
          congr 1
          · refine Finset.sum_congr rfl fun k _ => ?_
            have hne : i₀.succAbove k ≠ i₀ := Fin.succAbove_ne i₀ k
            have hex : ∃ t : Fin (n + 1), i₀.succAbove t = i₀.succAbove k := ⟨k, rfl⟩
            have hch : hex.choose = k := i₀.succAbove_right_injective hex.choose_spec
            simp only [g', dif_neg hne, dif_pos hex, hch]
          · congr 1
            refine Finset.sum_congr rfl fun k _ => ?_
            ring
      have h0 := hv _ _ hsum' (i₀.succAbove i) (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨i, hi, rfl⟩))
      have hne : i₀.succAbove i ≠ i₀ := Fin.succAbove_ne i₀ i
      have hex : ∃ t : Fin (n + 1), i₀.succAbove t = i₀.succAbove i := ⟨i, rfl⟩
      have hch : hex.choose = i := i₀.succAbove_right_injective hex.choose_spec
      simpa [g', dif_neg hne, dif_pos hex, hch] using h0

private lemma finrank_fun_eq_card (K : Type) [Field K] (α : Type) [Fintype α] :
    Module.finrank K (α → K) = Fintype.card α := by
  have hrank : Module.rank K (α → K) = Fintype.card α := by
    apply le_antisymm
    · rw [Module.rank_def]
      refine ciSup_le fun ⟨s, hs⟩ => ?_
      by_contra hlt
      push_neg at hlt
      have hne_fin : Nonempty (Fin (Fintype.card α + 1) ↪ s) := by
        by_cases hfin : Finite s
        · let := Fintype.ofFinite s
          rw [Cardinal.mk_fintype, Nat.cast_lt] at hlt
          exact ⟨(Fin.castLEEmb (Nat.succ_le_of_lt hlt)).trans (Fintype.equivFin s).symm.toEmbedding⟩
        · have : Infinite s := not_finite_iff_infinite.mp hfin
          exact ⟨⟨fun i => Infinite.natEmbedding s i.val, fun i j h => Fin.ext ((Infinite.natEmbedding s).injective h)⟩⟩
      rcases hne_fin with ⟨f⟩
      let e := Fintype.equivFin α
      let v : Fin (Fintype.card α + 1) → (Fin (Fintype.card α) → K) :=
        fun i j => (f i).1 (e.symm j)
      apply not_linearIndependent_fin_succ K (Fintype.card α) v
      have hv_lin : LinearIndependent K (fun i => (f i).1) := hs.comp f f.injective
      rw [linearIndependent_iff'] at hv_lin ⊢
      intro t g hsum i hi
      apply hv_lin t g _ i hi
      funext a
      have ha := congrFun hsum (e a)
      simpa [v, Finset.sum_apply] using ha
    · have h := (Pi.basisFun K α).linearIndependent.cardinal_le_rank
      simpa [Cardinal.mk_fintype] using h
  rw [Module.finrank, hrank, Cardinal.toNat_natCast]

private lemma part2b (d : ℕ) (R : Type) [CommRing R] [IsLocalRing R] (x : Fin d → R)
    (hx : ∀ i : Fin d, x i ∈ IsLocalRing.maximalIdeal R) :
    (∀ (p : ℕ) (f : KoszulCochain d (IsLocalRing.ResidueField R) p),
      koszulCodiff x (IsLocalRing.ResidueField R) p f = 0) ∧
    (∀ p : ℕ,
      Module.finrank (IsLocalRing.ResidueField R)
        (KoszulCochain d (IsLocalRing.ResidueField R) p) = Nat.choose d p) ∧
    ∑ p ∈ Finset.range (d + 1),
      Module.finrank (IsLocalRing.ResidueField R)
        (KoszulCochain d (IsLocalRing.ResidueField R) p) = 2 ^ d := by
  have hzero : ∀ (p : ℕ) (f : KoszulCochain d (IsLocalRing.ResidueField R) p),
      koszulCodiff x (IsLocalRing.ResidueField R) p f = 0 := by
    intro p f
    funext I
    change ∑ i ∈ I.1.attach, koszulSign i.1 I.1 • (x i.1 • f ⟨I.1.erase i.1, _⟩) = 0
    apply Finset.sum_eq_zero
    intro i _
    have hxi : x i.1 • f ⟨I.1.erase i.1, by have hc := Finset.card_erase_of_mem i.2; rw [I.2] at hc; exact hc⟩ = 0 := by
      rw [Algebra.smul_def]
      change IsLocalRing.residue R (x i.1) * _ = 0
      have h0 : IsLocalRing.residue R (x i.1) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hx i.1)
      rw [h0, zero_mul]
    rw [hxi, smul_zero]
  have hdim : ∀ p : ℕ,
      Module.finrank (IsLocalRing.ResidueField R)
        (KoszulCochain d (IsLocalRing.ResidueField R) p) = Nat.choose d p := by
    intro p
    change Module.finrank (IsLocalRing.ResidueField R) ({ I : Finset (Fin d) // I.card = p } → IsLocalRing.ResidueField R) = _
    rw [finrank_fun_eq_card, Fintype.card_subtype]
    have hfilt : (Finset.univ.filter (fun I : Finset (Fin d) => I.card = p)) =
        Finset.powersetCard p (Finset.univ : Finset (Fin d)) := by
      ext I; simp [Finset.mem_powersetCard]
    rw [hfilt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  refine ⟨hzero, hdim, ?_⟩
  rw [Finset.sum_congr rfl (fun p _ => hdim p), Nat.sum_range_choose]

private lemma part2c (d : ℕ) (R : Type) [CommRing R] [IsLocalRing R] (x : Fin d → R)
    (M : Type) [AddCommGroup M] [Module R M]
    (hmax : IsLocalRing.maximalIdeal R = Ideal.span (Set.range x)) :
    LinearMap.ker (koszulCodiff x M 0) =
      Submodule.comap (LinearMap.proj (R := R) (φ := fun _ : { I : Finset (Fin d) // I.card = 0 } => M)
        ⟨∅, Finset.card_empty⟩) (socle R M) := by
  ext f
  simp only [LinearMap.mem_ker, Submodule.mem_comap, LinearMap.proj_apply]
  constructor
  · intro hf r hr
    rw [hmax] at hr
    refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb => by rw [add_smul, ha, hb, add_zero])
      (fun c a _ ha => by rw [smul_eq_mul, mul_smul, ha, smul_zero]) hr
    rintro _ ⟨i, rfl⟩
    have hi := congrFun hf ⟨{i}, Finset.card_singleton i⟩
    change (∑ j ∈ ({i} : Finset (Fin d)).attach,
      koszulSign j.1 {i} • (x j.1 • f ⟨({i} : Finset (Fin d)).erase j.1, _⟩)) = 0 at hi
    have hattach : ({i} : Finset (Fin d)).attach = {⟨i, Finset.mem_singleton_self i⟩} := by
      ext ⟨j, hj⟩; simp [Finset.mem_singleton.mp hj]
    rw [hattach, Finset.sum_singleton] at hi
    have hsign : koszulSign i {i} = 1 := by
      unfold koszulSign
      have : ({i} : Finset (Fin d)).filter (· < i) = ∅ := by ext j; simp; rintro rfl; exact le_refl j
      rw [this, Finset.card_empty, pow_zero]
    rw [hsign, one_zsmul] at hi
    have hempty : (⟨({i} : Finset (Fin d)).erase i, by simp⟩ : { I : Finset (Fin d) // I.card = 0 }) =
        ⟨∅, Finset.card_empty⟩ := Subtype.ext (Finset.erase_singleton i)
    rw [hempty] at hi
    exact hi
  · intro hf
    funext I
    rcases Finset.card_eq_one.mp I.2 with ⟨i, hi⟩
    change ∑ j ∈ I.1.attach, koszulSign j.1 I.1 • (x j.1 • f ⟨I.1.erase j.1, _⟩) = 0
    apply Finset.sum_eq_zero
    intro j _
    have hempty : (⟨I.1.erase j.1, by have hc := Finset.card_erase_of_mem j.2; rw [I.2] at hc; exact hc⟩ :
        { J : Finset (Fin d) // J.card = 0 }) = ⟨∅, Finset.card_empty⟩ :=
      Subtype.ext (Finset.card_eq_zero.mp (by have hc := Finset.card_erase_of_mem j.2; rw [I.2] at hc; exact hc))
    rw [hempty]
    have hxj : x j.1 ∈ IsLocalRing.maximalIdeal R := by
      rw [hmax]; exact Ideal.subset_span ⟨j.1, rfl⟩
    have hf' : ∀ r ∈ IsLocalRing.maximalIdeal R, r • f ⟨∅, Finset.card_empty⟩ = 0 := hf
    rw [hf' (x j.1) hxj, smul_zero]

private lemma part2d (d p : ℕ) (R ι : Type) [CommRing R] [DecidableEq ι]
    (M : ι → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] :
    Nonempty ((Π₀ i : ι, KoszulCochain d (M i) p) ≃ₗ[R]
      KoszulCochain d (Π₀ i : ι, M i) p) := by
  let toF : (Π₀ i : ι, KoszulCochain d (M i) p) →ₗ[R] KoszulCochain d (Π₀ i : ι, M i) p :=
    { toFun := fun g I => DFinsupp.mapRange (fun i f => f I) (fun _ => rfl) g
      map_add' := fun g₁ g₂ => by
        funext I; apply DFinsupp.ext; intro i; rfl
      map_smul' := fun r g => by
        funext I; apply DFinsupp.ext; intro i; rfl }
  have hbij : Function.Bijective toF := by
    constructor
    · intro g₁ g₂ h
      apply DFinsupp.ext; intro i; funext I
      exact congrArg (fun k => k I i) h
    · intro h
      refine ⟨∑ J : { I : Finset (Fin d) // I.card = p },
        DFinsupp.mapRange (fun i m K => if K = J then m else 0)
          (fun _ => by funext K; change (if K = J then (0 : M _) else 0) = 0; simp) (h J), ?_⟩
      funext I; apply DFinsupp.ext; intro i
      change (DFinsupp.mapRange (fun i f => f I) (fun _ => rfl)
        (∑ J : { I : Finset (Fin d) // I.card = p },
          DFinsupp.mapRange (fun i m K => if K = J then m else 0)
            (fun _ => by funext K; change (if K = J then (0 : M _) else 0) = 0; simp) (h J))) i = h I i
      rw [DFinsupp.mapRange_apply, DFinsupp.finsetSum_apply]
      change (∑ J : { I : Finset (Fin d) // I.card = p },
        (DFinsupp.mapRange (fun i m K => if K = J then m else 0) _ (h J) i : { I : Finset (Fin d) // I.card = p } → M i)) I = h I i
      rw [Finset.sum_apply, Finset.sum_eq_single I]
      · simp [DFinsupp.mapRange_apply]
      · intro J _ hne; simp [DFinsupp.mapRange_apply, hne.symm]
      · intro hmem; exact absurd (Finset.mem_univ I) hmem
  exact ⟨LinearEquiv.ofBijective toF hbij⟩

/-! ### Part 3: Regular (`d = 0`) vs. Artinian necessity criterion -/

private lemma part3a (R : Type) [CommRing R] [IsLocalRing R]
    (hmax : IsLocalRing.maximalIdeal R = ⊥)
    (M : Type) [AddCommGroup M] [Module R M] :
    localCohomZero R M = ⊤ ∧ Function.Bijective (evalMap R M) := by
  have ⟨hle, hinj, hrange, _, _⟩ := part1a R M
  have hsoc : socle R M = ⊤ := by
    rw [eq_top_iff]
    intro x _ r hr
    rw [hmax, Submodule.mem_bot] at hr
    rw [hr, zero_smul]
  refine ⟨top_le_iff.mp (hsoc ▸ hle), hinj, ?_⟩
  intro x
  have hx : x ∈ LinearMap.range (evalMap R M) := by rw [hrange, hsoc]; trivial
  exact hx

private lemma part3b (R : Type) [CommRing R] [IsLocalRing R]
    (_ : localCohomZero R R = ⊤)
    (hsurj : ∀ x : R, ∃ f : IsLocalRing.ResidueField R →ₗ[R] R, evalMap R R f = x) :
    IsLocalRing.maximalIdeal R = ⊥ := by
  have ⟨_, _, hrange, _, _⟩ := part1a R R
  rw [Submodule.eq_bot_iff]
  intro r hr
  have h1 : (1 : R) ∈ socle R R := by
    rw [← hrange]
    exact hsurj 1
  have := h1 r hr
  simpa using this

/-! ### Part 4: Sharp non-regular `0`-dim Gorenstein / CI counterexample `DualNum k` -/

private lemma dualNum_mem_maxIdeal_iff (k : Type) [Field k] (a : DualNum k) :
    a ∈ IsLocalRing.maximalIdeal (DualNum k) ↔ a.re = 0 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro hnu
    by_contra hre
    apply hnu
    refine IsUnit.of_mul_eq_one ⟨a.re⁻¹, -(a.im * (a.re⁻¹ * a.re⁻¹))⟩ ?_
    refine congrArg₂ DualNum.mk (mul_inv_cancel₀ hre) ?_
    calc a.re * -(a.im * (a.re⁻¹ * a.re⁻¹)) + a.im * a.re⁻¹
        = -(a.re * a.re⁻¹) * (a.im * a.re⁻¹) + a.im * a.re⁻¹ := by ring
      _ = 0 := by rw [mul_inv_cancel₀ hre]; ring
  · intro hre hu
    rcases hu with ⟨u, hu⟩
    have h1 : (u.val * u.inv).re = 1 := congrArg DualNum.re u.val_inv
    change u.val.re * u.inv.re = 1 at h1
    rw [hu, hre, zero_mul] at h1
    exact zero_ne_one h1

private lemma dualNum_mem_span_eps_iff (k : Type) [Field k] (a : DualNum k) :
    a ∈ Ideal.span ({(⟨0, 1⟩ : DualNum k)} : Set (DualNum k)) ↔ a.re = 0 := by
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    have hre := congrArg DualNum.re hc
    change a.re = 0 * c.re at hre
    simpa using hre
  · intro hre
    refine ⟨⟨a.im, 0⟩, ?_⟩
    cases a with
    | mk re im =>
      dsimp at hre; subst hre
      exact congrArg₂ DualNum.mk (by change (0 : k) = 0 * im; ring) (by change im = 0 * 0 + 1 * im; ring)

private lemma part4 (k : Type) [Field k] :
    let ε : DualNum k := ⟨0, 1⟩
    ε ^ 2 = 0 ∧
    IsLocalRing.maximalIdeal (DualNum k) = Ideal.span {ε} ∧
    localCohomZero (DualNum k) (DualNum k) = ⊤ ∧
    socle (DualNum k) (DualNum k) = Ideal.span {ε} ∧
    Module.finrank k (DualNum k) = 2 ∧
    Module.finrank k (DualNum k →ₗ[DualNum k] DualNum k) = 2 ∧
    Module.finrank k (IsLocalRing.ResidueField (DualNum k) →ₗ[DualNum k] DualNum k) = 1 ∧
    ¬ (∀ x : DualNum k, ∃ f : IsLocalRing.ResidueField (DualNum k) →ₗ[DualNum k] DualNum k,
      evalMap (DualNum k) (DualNum k) f = x) ∧
    (let diff : ℕ → (DualNum k →ₗ[DualNum k] DualNum k) :=
      fun _ => LinearMap.mul (DualNum k) (DualNum k) ε
     (∀ i : ℕ, LinearMap.ker (diff (i + 1)) = LinearMap.range (diff i)) ∧
     Module.finrank k (IsLocalRing.ResidueField (DualNum k)) = 1) := by
  intro ε
  have heps2 : ε ^ 2 = 0 := by
    rw [sq]
    exact congrArg₂ DualNum.mk (by change (0 : k) * 0 = 0; ring) (by change (0 : k) * 1 + 1 * 0 = 0; ring)
  have hmax : IsLocalRing.maximalIdeal (DualNum k) = Ideal.span {ε} := by
    ext a
    rw [dualNum_mem_maxIdeal_iff, dualNum_mem_span_eps_iff]
  have hlc : localCohomZero (DualNum k) (DualNum k) = ⊤ := by
    rw [eq_top_iff]
    intro a _
    refine ⟨2, fun r hr => ?_⟩
    rw [hmax, Ideal.span_singleton_pow, heps2, Ideal.span_singleton_zero, Submodule.mem_bot] at hr
    rw [hr, zero_smul]
  have hsoc : socle (DualNum k) (DualNum k) = Ideal.span {ε} := by
    ext a
    rw [dualNum_mem_span_eps_iff]
    constructor
    · intro ha
      have h1 := ha ε (by rw [hmax]; exact Ideal.subset_span rfl)
      have him := congrArg DualNum.im h1
      change (0 : k) * a.im + 1 * a.re = 0 at him
      simpa using him
    · intro hre r hr
      rw [dualNum_mem_maxIdeal_iff] at hr
      exact congrArg₂ DualNum.mk
        (by change r.re * a.re = 0; rw [hr, zero_mul])
        (by change r.re * a.im + r.im * a.re = 0; rw [hr, hre]; ring)
  have hdim_R : Module.finrank k (DualNum k) = 2 := by
    let e : DualNum k ≃ₗ[k] (Fin 2 → k) :=
      { toFun := fun a i => if i = 0 then a.re else a.im
        invFun := fun f => ⟨f 0, f 1⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun f => by ext i; fin_cases i <;> rfl
        map_add' := fun _ _ => by ext i; fin_cases i <;> rfl
        map_smul' := fun _ _ => by ext i; fin_cases i <;> rfl }
    rw [e.finrank_eq, finrank_fun_eq_card, Fintype.card_fin]
  have hdim_End : Module.finrank k (DualNum k →ₗ[DualNum k] DualNum k) = 2 := by
    let e : (DualNum k →ₗ[DualNum k] DualNum k) ≃ₗ[k] DualNum k :=
      { toFun := fun f => f 1
        invFun := fun a => LinearMap.mul (DualNum k) (DualNum k) a
        left_inv := fun f => by
          apply LinearMap.ext; intro x
          change f 1 * x = f x
          rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
        right_inv := fun a => by
          change a * 1 = a; exact mul_one a
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    rw [e.finrank_eq, hdim_R]
  have hdim_Hom : Module.finrank k (IsLocalRing.ResidueField (DualNum k) →ₗ[DualNum k] DualNum k) = 1 := by
    have ⟨_, hinj, hrange, _, _⟩ := part1a (DualNum k) (DualNum k)
    let liftC (c : k) : IsLocalRing.ResidueField (DualNum k) →ₗ[DualNum k] DualNum k :=
      Submodule.liftQ (IsLocalRing.maximalIdeal (DualNum k))
        (LinearMap.toSpanSingleton (DualNum k) (DualNum k) ⟨0, c⟩) (by
          intro r hr
          rw [dualNum_mem_maxIdeal_iff] at hr
          rw [LinearMap.mem_ker]
          exact congrArg₂ DualNum.mk
            (by change r.re * 0 = 0; ring)
            (by change r.re * c + r.im * 0 = 0; rw [hr]; ring))
    have hlift_ev : ∀ c : k, evalMap (DualNum k) (DualNum k) (liftC c) = ⟨0, c⟩ := fun c => by
      change (1 : DualNum k) • (⟨0, c⟩ : DualNum k) = ⟨0, c⟩
      exact one_smul _ _
    let e : (IsLocalRing.ResidueField (DualNum k) →ₗ[DualNum k] DualNum k) ≃ₗ[k] k :=
      { toFun := fun f => (evalMap (DualNum k) (DualNum k) f).im
        invFun := liftC
        left_inv := fun f => by
          apply hinj
          have hf_mem : evalMap (DualNum k) (DualNum k) f ∈ socle (DualNum k) (DualNum k) :=
            hrange ▸ ⟨f, rfl⟩
          rw [hsoc, dualNum_mem_span_eps_iff] at hf_mem
          rw [hlift_ev]
          dsimp only
          cases h : evalMap (DualNum k) (DualNum k) f with
          | mk re im =>
            rw [h] at hf_mem
            dsimp at hf_mem
            rw [hf_mem]
        right_inv := fun c => by
          change (evalMap (DualNum k) (DualNum k) (liftC c)).im = c
          rw [hlift_ev]
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    rw [e.finrank_eq]
    have e1 : k ≃ₗ[k] (Fin 1 → k) :=
      { toFun := fun c _ => c
        invFun := fun f => f 0
        left_inv := fun _ => rfl
        right_inv := fun f => by ext i; fin_cases i; rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    rw [e1.finrank_eq, finrank_fun_eq_card, Fintype.card_fin]
  have hnot_surj : ¬ (∀ x : DualNum k, ∃ f : IsLocalRing.ResidueField (DualNum k) →ₗ[DualNum k] DualNum k,
      evalMap (DualNum k) (DualNum k) f = x) := by
    intro h
    have ⟨_, _, hrange, _, _⟩ := part1a (DualNum k) (DualNum k)
    have h1 : (1 : DualNum k) ∈ socle (DualNum k) (DualNum k) := hrange ▸ h 1
    rw [hsoc, dualNum_mem_span_eps_iff] at h1
    exact one_ne_zero h1
  have hres_dim : Module.finrank k (IsLocalRing.ResidueField (DualNum k)) = 1 := by
    let reMap : DualNum k →ₗ[k] k :=
      { toFun := DualNum.re
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let toK : IsLocalRing.ResidueField (DualNum k) →ₗ[k] k :=
      Submodule.liftQ ((IsLocalRing.maximalIdeal (DualNum k)).restrictScalars k) reMap (by
        intro a ha
        rw [LinearMap.mem_ker]
        exact (dualNum_mem_maxIdeal_iff k a).mp ha)
    have hbij : Function.Bijective toK := by
      constructor
      · intro z₁ z₂ h
        rcases IsLocalRing.residue_surjective z₁ with ⟨a₁, rfl⟩
        rcases IsLocalRing.residue_surjective z₂ with ⟨a₂, rfl⟩
        change a₁.re = a₂.re at h
        rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, dualNum_mem_maxIdeal_iff]
        change a₁.re - a₂.re = 0
        rw [h, sub_self]
      · intro c
        exact ⟨IsLocalRing.residue (DualNum k) ⟨c, 0⟩, rfl⟩
    rw [(LinearEquiv.ofBijective toK hbij).finrank_eq]
    have hk1 : Module.finrank k k = 1 := by
      have e1 : k ≃ₗ[k] (Fin 1 → k) :=
        { toFun := fun c _ => c
          invFun := fun f => f 0
          left_inv := fun _ => rfl
          right_inv := fun f => by ext i; fin_cases i; rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      rw [e1.finrank_eq, finrank_fun_eq_card, Fintype.card_fin]
    exact hk1
  refine ⟨heps2, hmax, hlc, hsoc, hdim_R, hdim_End, hdim_Hom, hnot_surj, ?_, hres_dim⟩
  intro _
  ext a
  simp only [LinearMap.mem_ker, LinearMap.mem_range, LinearMap.mul_apply']
  constructor
  · intro ha
    have hre : a.re = 0 := by
      have him := congrArg DualNum.im ha
      change (0 : k) * a.im + 1 * a.re = 0 at him
      simpa using him
    refine ⟨⟨a.im, 0⟩, ?_⟩
    cases a with
    | mk re im =>
      dsimp at hre; subst hre
      exact congrArg₂ DualNum.mk (by change (0 : k) * im = 0; ring) (by change (0 : k) * 0 + 1 * im = im; ring)
  · rintro ⟨b, rfl⟩
    exact congrArg₂ DualNum.mk
      (by change (0 : k) * (0 * b.re) = 0; ring)
      (by change (0 : k) * (0 * b.im + 1 * b.re) + 1 * (0 * b.re) = 0; ring)

end OMA.P_mo_403982

theorem OMA.solution : type_of% @OMA.S_mo_403982.main :=
  ⟨OMA.P_mo_403982.part1a,
   OMA.P_mo_403982.part1b,
   OMA.P_mo_403982.part2a,
   OMA.P_mo_403982.part2b,
   OMA.P_mo_403982.part2c,
   OMA.P_mo_403982.part2d,
   OMA.P_mo_403982.part3a,
   OMA.P_mo_403982.part3b,
   OMA.P_mo_403982.part4⟩
