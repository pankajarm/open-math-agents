import OMAStatements.S_mo_298232

open OMA.S_mo_298232 Cardinal

private abbrev Omega1 : Type := (aleph.{0} 1).ord.ToType

/-- Fat special tree of height `ω₁`: `ℵ₁` disjoint copies of each branch `[0, α]` (`α < ω₁`). -/
private structure FatTree where
  lv : Omega1
  top : Omega1
  le_top : lv ≤ top
  copy : Omega1

private noncomputable instance : PartialOrder FatTree where
  le a b := a.copy = b.copy ∧ a.top = b.top ∧ a.lv ≤ b.lv
  lt a b := a.copy = b.copy ∧ a.top = b.top ∧ a.lv < b.lv
  le_refl a := ⟨rfl, rfl, le_rfl⟩
  le_trans a b c h1 h2 := ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, le_trans h1.2.2 h2.2.2⟩
  le_antisymm a b h1 h2 := by
    rcases a with ⟨a1, a2, ha, ax⟩
    rcases b with ⟨b1, b2, hb, bx⟩
    dsimp only at h1 h2
    have h1eq : a1 = b1 := le_antisymm h1.2.2 h2.2.2
    subst h1eq
    rcases h1.1 with rfl
    rcases h1.2.1 with rfl
    rfl
  lt_iff_le_not_ge a b := by
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h2, le_of_lt h3⟩, fun ⟨_, _, hle⟩ => not_le_of_gt h3 hle⟩
    · rintro ⟨⟨h1, h2, h3⟩, hnot⟩
      exact ⟨h1, h2, lt_of_le_of_ne h3 fun heq => hnot ⟨h1.symm, h2.symm, heq ▸ le_rfl⟩⟩

private lemma fatTree_lt_iff (a b : FatTree) :
    a < b ↔ a.copy = b.copy ∧ a.top = b.top ∧ a.lv < b.lv := Iff.rfl

private lemma omega1_Iic_countable (α : Omega1) :
    ∃ f : { γ : Omega1 // γ ≤ α } → ℕ, Function.Injective f := by
  have hlt_ord : Ordinal.typein ((· < ·) : Omega1 → Omega1 → Prop) α < (aleph.{0} 1).ord := by
    have h1 := Ordinal.typein_lt_type ((· < ·) : Omega1 → Omega1 → Prop) α
    simpa [Omega1, Ordinal.type_toType] using h1
  have hlt : #(Set.Iio α) < aleph.{0} 1 := by
    have hcard : #(Set.Iio α) = (Ordinal.typein ((· < ·) : Omega1 → Omega1 → Prop) α).card := by
      rw [← Ordinal.card_type ((· < ·) : Set.Iio α → Set.Iio α → Prop)]
      rfl
    rw [hcard]
    exact Cardinal.lt_ord.mp hlt_ord
  have hle_iio : #(Set.Iio α) ≤ ℵ₀ := by
    have h1 : Order.succ ℵ₀ = aleph.{0} 1 := by
      rw [← aleph_zero, succ_aleph, zero_add]
    exact Order.le_of_lt_succ (h1.symm ▸ hlt)
  have hIic_eq : Set.Iic α = insert α (Set.Iio α) := by
    ext γ; simp [le_iff_eq_or_lt]
  have hle_iic : #(Set.Iic α) ≤ ℵ₀ := by
    rw [hIic_eq]
    exact le_trans mk_insert_le (Cardinal.add_le_of_le le_rfl hle_iio (le_of_lt one_lt_aleph0))
  have : Countable (Set.Iic α) := (Cardinal.le_aleph0_iff_set_countable.mp hle_iic).to_subtype
  exact Countable.exists_injective_nat (Set.Iic α)

theorem OMA.solution : type_of% @OMA.S_mo_298232.main := by
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_⟩
  · -- Part 1a: IsSpecial T ↔ countable union of antichains
    intro T _
    constructor
    · rintro ⟨f, hf⟩
      refine ⟨fun n => { t | f t = n }, fun t => ⟨f t, rfl⟩, ?_⟩
      intro n x hx y hy hlt
      exact hf x y hlt (hx.trans hy.symm)
    · rintro ⟨A, hcov, hanti⟩
      refine ⟨fun t => Classical.choose (hcov t), ?_⟩
      intro x y hlt heq
      dsimp only at heq
      have hx : x ∈ A (Classical.choose (hcov x)) := Classical.choose_spec (hcov x)
      have hy : y ∈ A (Classical.choose (hcov y)) := Classical.choose_spec (hcov y)
      rw [← heq] at hy
      exact hanti _ x hx y hy hlt
  · -- Part 1b: IsSpecial T → ¬ HasUncountableChain T
    intro T _ ⟨f, hf⟩ ⟨C, hchain, hcard⟩
    have hinj : Function.Injective (fun x : C => f x.1) := by
      intro x y heq
      by_contra hne
      have hne' : x.1 ≠ y.1 := fun h => hne (Subtype.ext h)
      rcases hchain x.1 x.2 y.1 y.2 with hle | hle
      · exact hf x.1 y.1 (lt_of_le_of_ne hle hne') heq
      · exact hf y.1 x.1 (lt_of_le_of_ne hle hne'.symm) heq.symm
    have hle : #C ≤ ℵ₀ := by
      rw [← mk_nat]
      exact Cardinal.mk_le_of_injective hinj
    have hlt : ℵ₀ < aleph.{0} 1 := by
      rw [← aleph_zero]
      exact aleph_lt_aleph.mpr zero_lt_one
    exact not_lt_of_ge (le_trans hcard hle) hlt
  · -- Part 2: Fat special tree of height ω₁
    refine ⟨FatTree, inferInstance, FatTree.lv, ?_, ?_, ?_, ?_, ?_⟩
    · -- IsSetTree FatTree
      intro t
      constructor
      · exact InvImage.wf (fun a : { s : FatTree // s < t } => a.1.lv)
          (wellFounded_lt (α := Omega1)) |>.mono (fun a b hab => ((fatTree_lt_iff a.1 b.1).mp hab).2.2)
      · intro a b hat hbt
        have ha := (fatTree_lt_iff a t).mp hat
        have hb := (fatTree_lt_iff b t).mp hbt
        rcases le_total a.lv b.lv with hle | hle
        · exact Or.inl ⟨ha.1.trans hb.1.symm, ha.2.1.trans hb.2.1.symm, hle⟩
        · exact Or.inr ⟨hb.1.trans ha.1.symm, hb.2.1.trans ha.2.1.symm, hle⟩
    · -- IsSpecial FatTree
      choose f hf using omega1_Iic_countable
      refine ⟨fun t => f t.top ⟨t.lv, t.le_top⟩, ?_⟩
      intro x y hlt
      have h := (fatTree_lt_iff x y).mp hlt
      intro heq
      rcases x with ⟨x1, x2, hx, xx⟩
      rcases y with ⟨y1, y2, hy, yx⟩
      dsimp only at h heq
      rcases h.2.1 with rfl
      have hsub := hf x2 heq
      exact ne_of_lt h.2.2 (congrArg Subtype.val hsub)
    · -- lv strictly monotone
      intro x y hlt
      exact ((fatTree_lt_iff x y).mp hlt).2.2
    · -- every lower level is attained by a predecessor
      intro t γ hγ
      refine ⟨⟨γ, t.top, le_trans (le_of_lt hγ) t.le_top, t.copy⟩, ?_, rfl⟩
      exact (fatTree_lt_iff _ _).mpr ⟨rfl, rfl, hγ⟩
    · -- every level has cardinality ≥ ℵ₁
      intro β
      have hinj : Function.Injective (fun x : Omega1 =>
          (⟨⟨β, β, le_rfl, x⟩, rfl⟩ : { t : FatTree | t.lv = β })) := by
        intro x y heq
        exact congrArg (fun z : { t : FatTree | t.lv = β } => z.1.copy) heq
      have hle := Cardinal.mk_le_of_injective hinj
      rw [Cardinal.mk_toType, Cardinal.card_ord] at hle
      exact hle
  · -- Part 3a: Density of node extensions in Baumgartner's poset
    intro T _ _ p hp t
    by_cases hmem : ∃ n : Nat, (t, n) ∈ p
    · exact ⟨p, hp, Finset.Subset.refl p, hmem⟩
    · let n : Nat := p.sup Prod.snd + 1
      have hn_not : ∀ x : T, (x, n) ∉ p := by
        intro x hxn
        have hle : n ≤ p.sup Prod.snd := Finset.le_sup (f := Prod.snd) hxn
        omega
      refine ⟨insert (t, n) p, ⟨?_, ?_⟩, Finset.subset_insert _ _, ⟨n, Finset.mem_insert_self _ _⟩⟩
      · intro x n₁ n₂ h1 h2
        rcases Finset.mem_insert.mp h1 with h1 | h1 <;>
        rcases Finset.mem_insert.mp h2 with h2 | h2
        · exact (Prod.mk.inj h1).2.trans (Prod.mk.inj h2).2.symm
        · exfalso; exact hmem ⟨n₂, (Prod.mk.inj h1).1 ▸ h2⟩
        · exfalso; exact hmem ⟨n₁, (Prod.mk.inj h2).1 ▸ h1⟩
        · exact hp.1 x n₁ n₂ h1 h2
      · intro x y m h1 h2
        rcases Finset.mem_insert.mp h1 with h1 | h1 <;>
        rcases Finset.mem_insert.mp h2 with h2 | h2
        · rw [(Prod.mk.inj h1).1, (Prod.mk.inj h2).1]; exact lt_irrefl t
        · exfalso; exact hn_not y ((Prod.mk.inj h1).2 ▸ h2)
        · exfalso; exact hn_not x ((Prod.mk.inj h2).2 ▸ h1)
        · exact hp.2 x y m h1 h2
  · -- Part 3b: Pairwise-compatible filter meeting all D_t yields IsSpecial T
    intro T _ _ G hcompat hcov
    refine ⟨fun t => Classical.choose (Classical.choose_spec (hcov t)).2, ?_⟩
    intro x y hlt heq
    dsimp only at heq
    let px := Classical.choose (hcov x)
    have hpx_G : px ∈ G := (Classical.choose_spec (hcov x)).1
    have hpx_mem : (x, Classical.choose (Classical.choose_spec (hcov x)).2) ∈ px :=
      Classical.choose_spec (Classical.choose_spec (hcov x)).2
    let py := Classical.choose (hcov y)
    have hpy_G : py ∈ G := (Classical.choose_spec (hcov y)).1
    have hpy_mem : (y, Classical.choose (Classical.choose_spec (hcov y)).2) ∈ py :=
      Classical.choose_spec (Classical.choose_spec (hcov y)).2
    rw [← heq] at hpy_mem
    have hcond := hcompat px hpx_G py hpy_G
    exact hcond.2 x y _ (Finset.mem_union_left py hpx_mem)
      (Finset.mem_union_right px hpy_mem) hlt
  · -- Part 4: Uncountable chain → uncountable antichain in Baumgartner's poset
    intro T _ _ ⟨C, hchain, hcard⟩
    let A : Set (Finset (T × Nat)) := (fun x : T => ({(x, 0)} : Finset (T × Nat))) '' C
    refine ⟨A, ?_, ?_, ?_⟩
    · have hinj : Function.Injective (fun x : C =>
          (⟨{(x.1, 0)}, ⟨x.1, x.2, rfl⟩⟩ : A)) := by
        intro x y heq
        have h : ({(x.1, 0)} : Finset (T × Nat)) = {(y.1, 0)} := congrArg Subtype.val heq
        have hmem : (x.1, 0) ∈ ({(y.1, 0)} : Finset (T × Nat)) := h ▸ Finset.mem_singleton_self _
        exact Subtype.ext (Prod.mk.inj (Finset.mem_singleton.mp hmem)).1
      exact le_trans hcard (Cardinal.mk_le_of_injective hinj)
    · rintro _ ⟨x, _, rfl⟩
      refine ⟨?_, ?_⟩
      · intro a n₁ n₂ h1 h2
        rw [Finset.mem_singleton] at h1 h2
        exact (Prod.mk.inj h1).2.trans (Prod.mk.inj h2).2.symm
      · intro a b n h1 h2
        rw [Finset.mem_singleton] at h1 h2
        rw [(Prod.mk.inj h1).1, (Prod.mk.inj h2).1]
        exact lt_irrefl x
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne hcond
      have hxy : x ≠ y := fun h => hne (by rw [h])
      rcases hchain x hx y hy with hle | hle
      · exact hcond.2 x y 0
          (Finset.mem_union_left _ (Finset.mem_singleton_self _))
          (Finset.mem_union_right _ (Finset.mem_singleton_self _))
          (lt_of_le_of_ne hle hxy)
      · exact hcond.2 y x 0
          (Finset.mem_union_right _ (Finset.mem_singleton_self _))
          (Finset.mem_union_left _ (Finset.mem_singleton_self _))
          (lt_of_le_of_ne hle hxy.symm)
