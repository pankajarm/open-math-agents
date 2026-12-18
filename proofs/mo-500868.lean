import OMAStatements.S_mo_500868

open OMA.S_mo_500868

namespace MO500868Proof

/-! ### Part 1: Coinvariant Factorization of the Full Norm -/

private lemma norm_smul_eq {G M : Type} [Group G] [Fintype (⊤ : Subgroup G)]
    [CommGroup M] [MulDistribMulAction G M] (g : G) (x : M) :
    normHom (⊤ : Subgroup G) M (g • x) = normHom (⊤ : Subgroup G) M x := by
  apply Subtype.ext
  change (∏ h : (⊤ : Subgroup G), (h : G) • (g • x)) = ∏ h : (⊤ : Subgroup G), (h : G) • x
  refine Finset.prod_bij (fun h _ => ⟨h.1 * g, trivial⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun a₁ _ a₂ _ h => Subtype.ext (mul_right_cancel (congrArg Subtype.val h)))
    (fun b _ => ⟨⟨b.1 * g⁻¹, trivial⟩, Finset.mem_univ _, Subtype.ext (by simp)⟩)
    (fun h _ => by rw [← mul_smul])

private lemma augSubgroup_le_ker_norm {G M : Type} [Group G] [Fintype (⊤ : Subgroup G)]
    [CommGroup M] [MulDistribMulAction G M] :
    augSubgroup G M ≤ MonoidHom.ker (normHom (⊤ : Subgroup G) M) := by
  rw [augSubgroup, Subgroup.closure_le]
  rintro y ⟨g, x, rfl⟩
  rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, norm_smul_eq, mul_inv_cancel]

/-! ### Part 2: Norm-Induced Transition on `H₀` -/

private lemma normH_smul_eq {G : Type} [Group G] (H : Subgroup G) [H.Normal] [Fintype H]
    (M : Type) [CommGroup M] [MulDistribMulAction G M] (g : G) (x : M) :
    normHom H M (g • x) = (QuotientGroup.mk g : G ⧸ H) • normHom H M x := by
  apply Subtype.ext
  -- RHS = Quotient.out (QuotientGroup.mk g) • ∏ h : H, h • x
  have hq : g⁻¹ * Quotient.out (QuotientGroup.mk g : G ⧸ H) ∈ H := by
    rw [← QuotientGroup.eq]
    exact (Quotient.out_eq (QuotientGroup.mk g : G ⧸ H)).symm
  have hact : Quotient.out (QuotientGroup.mk g : G ⧸ H) • (normHom H M x).1 =
      g • (normHom H M x).1 := by
    calc Quotient.out (QuotientGroup.mk g : G ⧸ H) • (normHom H M x).1
        = (g * (g⁻¹ * Quotient.out (QuotientGroup.mk g : G ⧸ H))) • (normHom H M x).1 := by
          congr 1; simp
      _ = g • ((g⁻¹ * Quotient.out (QuotientGroup.mk g : G ⧸ H)) • (normHom H M x).1) :=
          mul_smul _ _ _
      _ = g • (normHom H M x).1 := by rw [(normHom H M x).2 _ hq]
  change (∏ h : H, (h : G) • (g • x)) = Quotient.out (QuotientGroup.mk g : G ⧸ H) • (normHom H M x).1
  rw [hact]
  change (∏ h : H, (h : G) • (g • x)) =
    MulDistribMulAction.toMonoidHom M g (∏ h : H, (h : G) • x)
  rw [map_prod]
  refine Finset.prod_bij (fun h _ => ⟨g⁻¹ * h.1 * g, by
      simpa [mul_assoc] using ‹H.Normal›.conj_mem h.1 h.2 g⁻¹⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun a₁ _ a₂ _ h => Subtype.ext (by
      have hv : g⁻¹ * a₁.1 * g = g⁻¹ * a₂.1 * g := congrArg Subtype.val h
      exact mul_left_cancel (mul_right_cancel hv)))
    (fun b _ => ⟨⟨g * b.1 * g⁻¹, ‹H.Normal›.conj_mem b.1 b.2 g⟩, Finset.mem_univ _,
      Subtype.ext (by simp [mul_assoc])⟩)
    (fun h _ => by
      change (h : G) • (g • x) = g • ((g⁻¹ * (h : G) * g) • x)
      rw [← mul_smul, ← mul_smul]
      congr 1
      simp [mul_assoc])

private lemma exists_normH0_trans {G : Type} [Group G] (H : Subgroup G) [H.Normal] [Fintype H]
    (M : Type) [CommGroup M] [MulDistribMulAction G M] :
    ∃ trans : H0 G M →* H0 (G ⧸ H) (fixedSubgroup H M),
      ∀ x : M, trans (QuotientGroup.mk x) = QuotientGroup.mk (normHom H M x) := by
  let φ : M →* H0 (G ⧸ H) (fixedSubgroup H M) :=
    (QuotientGroup.mk' (augSubgroup (G ⧸ H) (fixedSubgroup H M))).comp (normHom H M)
  have hker : augSubgroup G M ≤ φ.ker := by
    rw [augSubgroup, Subgroup.closure_le]
    rintro y ⟨g, x, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker]
    change QuotientGroup.mk (normHom H M ((g • x) * x⁻¹)) = 1
    rw [QuotientGroup.eq_one_iff, map_mul, map_inv, normH_smul_eq]
    exact Subgroup.subset_closure ⟨QuotientGroup.mk g, normHom H M x, rfl⟩
  refine ⟨QuotientGroup.lift (augSubgroup G M) φ hker, fun x => rfl⟩

/-! ### Part 3: Norm Transitivity Across Towers -/

private lemma norm_transitivity {G : Type} [Group G] (H : Subgroup G) [H.Normal]
    [Fintype (⊤ : Subgroup G)] [Fintype H] [Fintype (⊤ : Subgroup (G ⧸ H))]
    (M : Type) [CommGroup M] [MulDistribMulAction G M] (x : M) :
    ((normHom (⊤ : Subgroup (G ⧸ H)) (fixedSubgroup H M) (normHom H M x)).1 : M) =
      (normHom (⊤ : Subgroup G) M x).1 := by
  have hcoe_prod : ∀ {α : Type} (s : Finset α) (f : α → fixedSubgroup H M),
      ((∏ a ∈ s, f a : fixedSubgroup H M) : M) = ∏ a ∈ s, (f a : M) := by
    intro α s f
    exact map_prod (fixedSubgroup H M).subtype f s
  change ((∏ q : (⊤ : Subgroup (G ⧸ H)), (q : G ⧸ H) • normHom H M x : fixedSubgroup H M) : M) =
    ∏ g : (⊤ : Subgroup G), (g : G) • x
  rw [hcoe_prod]
  have hterm : ∀ q : (⊤ : Subgroup (G ⧸ H)),
      (((q : G ⧸ H) • normHom H M x : fixedSubgroup H M) : M) =
      ∏ h : H, (Quotient.out q.1 * h.1) • x := by
    intro q
    change Quotient.out q.1 • (∏ h : H, (h : G) • x) = _
    change MulDistribMulAction.toMonoidHom M (Quotient.out q.1) (∏ h : H, (h : G) • x) = _
    rw [map_prod]
    refine Finset.prod_congr rfl fun h _ => ?_
    change Quotient.out q.1 • (h.1 • x) = (Quotient.out q.1 * h.1) • x
    rw [← mul_smul]
  simp_rw [hterm]
  rw [← Fintype.prod_prod_type']
  refine Finset.prod_bij (fun p _ => ⟨Quotient.out p.1.1 * p.2.1, trivial⟩)
    (fun _ _ => Finset.mem_univ _)
    ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨⟨q₁, _⟩, ⟨h₁, hh₁⟩⟩ _ ⟨⟨q₂, _⟩, ⟨h₂, hh₂⟩⟩ _ heq
    have hv : Quotient.out q₁ * h₁ = Quotient.out q₂ * h₂ := congrArg Subtype.val heq
    have hq : q₁ = q₂ := by
      have hmk := congrArg (QuotientGroup.mk (s := H)) hv
      simp only [QuotientGroup.mk_mul, Quotient.out_eq,
        (QuotientGroup.eq_one_iff h₁).mpr hh₁, (QuotientGroup.eq_one_iff h₂).mpr hh₂,
        mul_one] at hmk
      exact hmk
    subst hq
    have hh : h₁ = h₂ := mul_left_cancel hv
    subst hh
    rfl
  · rintro ⟨g, _⟩ _
    let q : G ⧸ H := QuotientGroup.mk g
    have hh : (Quotient.out q)⁻¹ * g ∈ H := by
      rw [← QuotientGroup.eq]
      exact Quotient.out_eq q
    refine ⟨(⟨q, trivial⟩, ⟨(Quotient.out q)⁻¹ * g, hh⟩), Finset.mem_univ _, ?_⟩
    apply Subtype.ext
    simp

/-! ### Part 4 & 5: Inverse Limit Base Projection & Finite-Tower Stabilization -/

private lemma invLimit_base_proj (I : Type) [Preorder I] (A : I → Type) [∀ i, CommGroup (A i)]
    (τ : ∀ {i j : I}, i ≤ j → A j →* A i) (U_K : Type) [CommGroup U_K]
    (π : ∀ i : I, A i →* U_K) (hcompat : ∀ {i j : I} (h : i ≤ j) (y : A j), π i (τ h y) = π j y)
    (i₀ : I) (hbot : ∀ j : I, i₀ ≤ j) :
    ∃ π_lim : invLimit I A τ →* U_K,
      (∀ x : invLimit I A τ, π_lim x = π i₀ (x.1 i₀)) ∧
      ((∀ i : I, Function.Injective (π i)) → Function.Injective π_lim) := by
  let π_lim : invLimit I A τ →* U_K :=
    { toFun := fun x => π i₀ (x.1 i₀)
      map_one' := map_one (π i₀)
      map_mul' := fun x y => map_mul (π i₀) (x.1 i₀) (y.1 i₀) }
  refine ⟨π_lim, fun _ => rfl, ?_⟩
  intro hinj x y hxy
  apply Subtype.ext
  funext j
  apply hinj j
  rw [← hcompat (hbot j) (x.1 j), ← hcompat (hbot j) (y.1 j), x.2 (hbot j), y.2 (hbot j)]
  exact hxy

private lemma invLimit_stabilization (I : Type) [Preorder I] (A : I → Type) [∀ i, CommGroup (A i)]
    (τ : ∀ {i j : I}, i ≤ j → A j →* A i)
    (hτ_id : ∀ (i : I) (h : i ≤ i) (y : A i), τ h y = y)
    (hτ_comp : ∀ {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) (y : A k),
      τ hij (τ hjk y) = τ (le_trans hij hjk) y)
    (L_max : I) (htop : ∀ i : I, i ≤ L_max) :
    Nonempty (invLimit I A τ ≃* A L_max) := by
  refine ⟨{
    toFun := fun x => x.1 L_max
    invFun := fun y => ⟨fun i => τ (htop i) y, fun {i j} hij => hτ_comp hij (htop j) y⟩
    left_inv := fun x => by
      apply Subtype.ext
      funext i
      exact x.2 (htop i)
    right_inv := fun y => hτ_id L_max (htop L_max) y
    map_mul' := fun _ _ => rfl
  }⟩

/-! ### Part 6: Profinite Non-Finitely-Generated Obstruction -/

private lemma towerGroup_card (p : ℕ) [Fact (Nat.Prime p)] (n : ℕ) :
    Nat.card (towerGroup p n) = p ^ n := by
  have : NeZero p := ⟨(Fact.out : Nat.Prime p).ne_zero⟩
  let : Fintype (Multiplicative (ZMod p)) := Fintype.ofEquiv (ZMod p) Multiplicative.ofAdd
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]
  have he : Fintype.card (Multiplicative (ZMod p)) = p := by
    rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card]
  rw [he]

private lemma towerProj_surjective (p : ℕ) {n m : ℕ} (h : n ≤ m) :
    Function.Surjective (towerProj p h) := by
  intro v
  refine ⟨fun i => if hi : i.1 < n then v ⟨i.1, hi⟩ else 1, ?_⟩
  ext i
  simp [towerProj, i.2]

private lemma towerGroup_pow_p_eq_one (p n : ℕ) [Fact (Nat.Prime p)] (g : towerGroup p n) :
    g ^ p = 1 := by
  ext i
  change (g i) ^ p = 1
  apply Multiplicative.toAdd.injective
  simp only [toAdd_pow, toAdd_one]
  change (p : ℕ) • (Multiplicative.toAdd (g i) : ZMod p) = 0
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

private lemma profinite_not_top_fg (p : ℕ) [Fact (Nat.Prime p)]
    (S : Finset (invLimit ℕ (towerGroup p) (fun h => towerProj p h))) :
    ∃ (n : ℕ) (π_n : invLimit ℕ (towerGroup p) (fun h => towerProj p h) →* towerGroup p n),
      Function.Surjective π_n ∧
      Subgroup.map π_n (Subgroup.closure (S : Set _)) ≠ ⊤ := by
  classical
  let X := invLimit ℕ (towerGroup p) (fun h => towerProj p h)
  let n := S.card + 1
  let π_n : X →* towerGroup p n :=
    { toFun := fun x => x.1 n
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  refine ⟨n, π_n, ?_, ?_⟩
  · -- Surjectivity of π_n
    intro v
    let x : ∀ k : ℕ, towerGroup p k := fun k i =>
      if hi : i.1 < n then v ⟨i.1, hi⟩ else 1
    have hx : x ∈ invLimit ℕ (towerGroup p) (fun h => towerProj p h) := by
      intro i j hij
      ext a
      rfl
    refine ⟨⟨x, hx⟩, ?_⟩
    ext a
    simp [π_n, x, a.2]
  · -- Properness: |Subgroup.map π_n (Subgroup.closure S)| ≤ p ^ S.card < p ^ (S.card + 1)
    intro htop
    have : NeZero p := ⟨(Fact.out : Nat.Prime p).ne_zero⟩
    have hrange : (Subgroup.map π_n (Subgroup.closure (S : Set X)) : Set (towerGroup p n)) ⊆
        Set.range (fun f : S → ZMod p => ∏ s : S, (π_n s.1) ^ (f s).val) := by
      let H : Subgroup (towerGroup p n) :=
        { carrier := Set.range (fun f : S → ZMod p => ∏ s : S, (π_n s.1) ^ (f s).val)
          one_mem' := ⟨fun _ => 0, by simp⟩
          mul_mem' := by
            rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
            refine ⟨fun s => f s + g s, ?_⟩
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun s _ => ?_
            rw [← pow_add, ZMod.val_add]
            have hp := towerGroup_pow_p_eq_one p n (π_n s.1)
            conv_rhs => rw [← Nat.div_add_mod ((f s).val + (g s).val) p, pow_add, pow_mul, hp,
              one_pow, one_mul]
          inv_mem' := by
            rintro _ ⟨f, rfl⟩
            refine ⟨fun s => -f s, ?_⟩
            rw [← Finset.prod_inv_distrib]
            refine Finset.prod_congr rfl fun s _ => ?_
            apply eq_inv_of_mul_eq_one_left
            rw [← pow_add]
            have hadd : ((-f s).val + (f s).val) % p = 0 := by
              rw [← ZMod.val_add, neg_add_cancel, ZMod.val_zero]
            have hp := towerGroup_pow_p_eq_one p n (π_n s.1)
            rw [← Nat.div_add_mod ((-f s).val + (f s).val) p, hadd, add_zero, pow_mul, hp, one_pow] }
      have hle : Subgroup.map π_n (Subgroup.closure (S : Set X)) ≤ H := by
        rw [Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
        intro s hs
        refine ⟨fun t => if t.1 = s then 1 else 0, ?_⟩
        dsimp only
        rw [Finset.prod_eq_single (⟨s, hs⟩ : S)]
        · have : Fact (1 < p) := ⟨(Fact.out : Nat.Prime p).one_lt⟩
          simp [ZMod.val_one]
        · intro t _ hne
          have hne' : t.1 ≠ s := fun h => hne (Subtype.ext h)
          simp [hne']
        · intro h; exact absurd (Finset.mem_univ _) h
      exact hle
    -- Now since Subgroup.map = ⊤, the map (S → ZMod p) → towerGroup p n is surjective!
    have hsurj : Function.Surjective (fun f : S → ZMod p => ∏ s : S, (π_n s.1) ^ (f s).val) := by
      intro y
      have hy : y ∈ (Subgroup.map π_n (Subgroup.closure (S : Set X)) : Set (towerGroup p n)) := by
        rw [htop]; trivial
      exact hrange hy
    let : Fintype (Multiplicative (ZMod p)) := Fintype.ofEquiv (ZMod p) Multiplicative.ofAdd
    have hcard_le : Fintype.card (towerGroup p n) ≤ Fintype.card (S → ZMod p) :=
      Fintype.card_le_of_surjective _ hsurj
    have h1 : Fintype.card (towerGroup p n) = p ^ n := by
      rw [← Nat.card_eq_fintype_card]; exact towerGroup_card p n
    have h2 : Fintype.card (S → ZMod p) = p ^ S.card := by
      rw [Fintype.card_fun, ZMod.card, Fintype.card_coe]
    rw [h1, h2] at hcard_le
    have hlt : p ^ S.card < p ^ (S.card + 1) :=
      Nat.pow_lt_pow_right (Fact.out : Nat.Prime p).one_lt (Nat.lt_succ_self S.card)
    exact not_le_of_gt hlt hcard_le

end MO500868Proof

theorem OMA.solution : type_of% @OMA.S_mo_500868.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro G M _ _ _ _
    exact MO500868Proof.augSubgroup_le_ker_norm
  · intro G _ H _ _ M _ _
    exact MO500868Proof.exists_normH0_trans H M
  · intro G _ H _ _ _ _ M _ _ x
    exact MO500868Proof.norm_transitivity H M x
  · intro I _ A _ τ U_K _ π hcompat i₀ hbot
    exact MO500868Proof.invLimit_base_proj I A τ U_K π hcompat i₀ hbot
  · intro I _ A _ τ hτ_id hτ_comp L_max htop
    exact MO500868Proof.invLimit_stabilization I A τ hτ_id hτ_comp L_max htop
  · intro p _
    exact ⟨MO500868Proof.towerGroup_card p,
           fun h => MO500868Proof.towerProj_surjective p h,
           MO500868Proof.profinite_not_top_fg p⟩
