import OMAStatements.S_mo_207749_c2

/-!
# Proof of `mo-207749-c2`: V-poset and rooted-forest characterizations

Source: https://mathoverflow.net/questions/207749
Credit: @pankajarm, @yhay81, @queelius, @keeperxy

Prior edition credits:
- Parent statement `statements/mo-207749.lean` (PR #106339): @yhay81.
- Parent first proof `proofs/mo-207749.lean` (site receipt 38040): @yhay81.
- Parent earlier shorter proof (PR #223813): @queelius.
- Parent current shortest proof on `main`: @keeperxy.
- This completing edition `mo-207749-c2`: @pankajarm.
-/

open OMA.S_mo_207749_c2

namespace MO207749Proof

lemma hasInducedBowtie_of_iso {α β : Type} [PartialOrder α] [PartialOrder β]
    (e : α ≃o β) (h : HasInducedBowtie β) : HasInducedBowtie α := by
  rcases h with ⟨a, b, c, d, hac, had, hbc, hbd, hab, hba, hcd, hdc⟩
  refine ⟨e.symm a, e.symm b, e.symm c, e.symm d, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact e.symm.lt_iff_lt.mpr hac
  · exact e.symm.lt_iff_lt.mpr had
  · exact e.symm.lt_iff_lt.mpr hbc
  · exact e.symm.lt_iff_lt.mpr hbd
  · exact fun hle => hab (e.symm.le_iff_le.mp hle)
  · exact fun hle => hba (e.symm.le_iff_le.mp hle)
  · exact fun hle => hcd (e.symm.le_iff_le.mp hle)
  · exact fun hle => hdc (e.symm.le_iff_le.mp hle)

lemma hasInducedN_of_iso {α β : Type} [PartialOrder α] [PartialOrder β]
    (e : α ≃o β) (h : HasInducedN β) : HasInducedN α := by
  rcases h with ⟨a, b, c, d, hab, hcb, hcd, hac, hca, had, hda, hbd, hdb⟩
  refine ⟨e.symm a, e.symm b, e.symm c, e.symm d, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact e.symm.lt_iff_lt.mpr hab
  · exact e.symm.lt_iff_lt.mpr hcb
  · exact e.symm.lt_iff_lt.mpr hcd
  · exact fun hle => hac (e.symm.le_iff_le.mp hle)
  · exact fun hle => hca (e.symm.le_iff_le.mp hle)
  · exact fun hle => had (e.symm.le_iff_le.mp hle)
  · exact fun hle => hda (e.symm.le_iff_le.mp hle)
  · exact fun hle => hbd (e.symm.le_iff_le.mp hle)
  · exact fun hle => hdb (e.symm.le_iff_le.mp hle)

lemma not_hasInducedBowtie_of_sub {α : Type} [PartialOrder α] (p : α → Prop)
    (h : ¬ HasInducedBowtie α) : ¬ HasInducedBowtie {x : α // p x} := by
  rintro ⟨a, b, c, d, hac, had, hbc, hbd, hab, hba, hcd, hdc⟩
  exact h ⟨a.1, b.1, c.1, d.1, hac, had, hbc, hbd, hab, hba, hcd, hdc⟩

lemma not_hasInducedN_of_sub {α : Type} [PartialOrder α] (p : α → Prop)
    (h : ¬ HasInducedN α) : ¬ HasInducedN {x : α // p x} := by
  rintro ⟨a, b, c, d, hab, hcb, hcd, hac, hca, had, hda, hbd, hdb⟩
  exact h ⟨a.1, b.1, c.1, d.1, hab, hcb, hcd, hac, hca, had, hda, hbd, hdb⟩

lemma isVPoset_forward {α : Type} [PartialOrder α] (h : IsVPoset α) :
    ¬ HasInducedBowtie α ∧ ¬ HasInducedN α := by
  induction h with
  | of_isEmpty α hempty =>
    exact ⟨fun ⟨a, _⟩ => hempty.false a, fun ⟨a, _⟩ => hempty.false a⟩
  | of_iso α β e _ ih =>
    exact ⟨fun hb => ih.1 (hasInducedBowtie_of_iso e hb),
           fun hn => ih.2 (hasInducedN_of_iso e hn)⟩
  | of_sum α β _ _ ihα ihβ =>
    constructor
    · rintro ⟨a, b, c, d, hac, had, hbc, hbd, hab, hba, hcd, hdc⟩
      rcases a with a | a <;> rcases c with c | c
      · rcases b with b | b
        · rcases d with d | d
          · exact ihα.1 ⟨a, b, c, d,
              Sum.inl_lt_inl_iff.mp hac, Sum.inl_lt_inl_iff.mp had,
              Sum.inl_lt_inl_iff.mp hbc, Sum.inl_lt_inl_iff.mp hbd,
              fun h => hab (Sum.inl_le_inl_iff.mpr h),
              fun h => hba (Sum.inl_le_inl_iff.mpr h),
              fun h => hcd (Sum.inl_le_inl_iff.mpr h),
              fun h => hdc (Sum.inl_le_inl_iff.mpr h)⟩
          · exact not_le_of_gt had (by simp at had)
        · exact absurd hbc.le (by simp)
      · exact absurd hac.le (by simp)
      · exact absurd hac.le (by simp)
      · rcases b with b | b
        · exact absurd hbc.le (by simp)
        · rcases d with d | d
          · exact absurd had.le (by simp)
          · exact ihβ.1 ⟨a, b, c, d,
              Sum.inr_lt_inr_iff.mp hac, Sum.inr_lt_inr_iff.mp had,
              Sum.inr_lt_inr_iff.mp hbc, Sum.inr_lt_inr_iff.mp hbd,
              fun h => hab (Sum.inr_le_inr_iff.mpr h),
              fun h => hba (Sum.inr_le_inr_iff.mpr h),
              fun h => hcd (Sum.inr_le_inr_iff.mpr h),
              fun h => hdc (Sum.inr_le_inr_iff.mpr h)⟩
    · rintro ⟨a, b, c, d, hab, hcb, hcd, hac, hca, had, hda, hbd, hdb⟩
      rcases b with b | b
      · rcases a with a | a
        · rcases c with c | c
          · rcases d with d | d
            · exact ihα.2 ⟨a, b, c, d,
                Sum.inl_lt_inl_iff.mp hab, Sum.inl_lt_inl_iff.mp hcb,
                Sum.inl_lt_inl_iff.mp hcd,
                fun h => hac (Sum.inl_le_inl_iff.mpr h),
                fun h => hca (Sum.inl_le_inl_iff.mpr h),
                fun h => had (Sum.inl_le_inl_iff.mpr h),
                fun h => hda (Sum.inl_le_inl_iff.mpr h),
                fun h => hbd (Sum.inl_le_inl_iff.mpr h),
                fun h => hdb (Sum.inl_le_inl_iff.mpr h)⟩
            · exact absurd hcd.le (by simp)
          · exact absurd hcb.le (by simp)
        · exact absurd hab.le (by simp)
      · rcases a with a | a
        · exact absurd hab.le (by simp)
        · rcases c with c | c
          · exact absurd hcb.le (by simp)
          · rcases d with d | d
            · exact absurd hcd.le (by simp)
            · exact ihβ.2 ⟨a, b, c, d,
                Sum.inr_lt_inr_iff.mp hab, Sum.inr_lt_inr_iff.mp hcb,
                Sum.inr_lt_inr_iff.mp hcd,
                fun h => hac (Sum.inr_le_inr_iff.mpr h),
                fun h => hca (Sum.inr_le_inr_iff.mpr h),
                fun h => had (Sum.inr_le_inr_iff.mpr h),
                fun h => hda (Sum.inr_le_inr_iff.mpr h),
                fun h => hbd (Sum.inr_le_inr_iff.mpr h),
                fun h => hdb (Sum.inr_le_inr_iff.mpr h)⟩
  | of_withTop α _ ih =>
    constructor
    · rintro ⟨a, b, c, d, hac, had, hbc, hbd, hab, hba, hcd, hdc⟩
      cases a with
      | top => exact hba le_top
      | coe a =>
        cases b with
        | top => exact hab le_top
        | coe b =>
          cases c with
          | top => exact hdc le_top
          | coe c =>
            cases d with
            | top => exact hcd le_top
            | coe d =>
              exact ih.1 ⟨a, b, c, d,
                WithTop.coe_lt_coe.mp hac, WithTop.coe_lt_coe.mp had,
                WithTop.coe_lt_coe.mp hbc, WithTop.coe_lt_coe.mp hbd,
                fun h => hab (WithTop.coe_le_coe.mpr h),
                fun h => hba (WithTop.coe_le_coe.mpr h),
                fun h => hcd (WithTop.coe_le_coe.mpr h),
                fun h => hdc (WithTop.coe_le_coe.mpr h)⟩
    · rintro ⟨a, b, c, d, hab, hcb, hcd, hac, hca, had, hda, hbd, hdb⟩
      cases a with
      | top => exact hca le_top
      | coe a =>
        cases b with
        | top => exact hdb le_top
        | coe b =>
          cases c with
          | top => exact hac le_top
          | coe c =>
            cases d with
            | top => exact had le_top
            | coe d =>
              exact ih.2 ⟨a, b, c, d,
                WithTop.coe_lt_coe.mp hab, WithTop.coe_lt_coe.mp hcb,
                WithTop.coe_lt_coe.mp hcd,
                fun h => hac (WithTop.coe_le_coe.mpr h),
                fun h => hca (WithTop.coe_le_coe.mpr h),
                fun h => had (WithTop.coe_le_coe.mpr h),
                fun h => hda (WithTop.coe_le_coe.mpr h),
                fun h => hbd (WithTop.coe_le_coe.mpr h),
                fun h => hdb (WithTop.coe_le_coe.mpr h)⟩
  | of_withBot α _ ih =>
    constructor
    · rintro ⟨a, b, c, d, hac, had, hbc, hbd, hab, hba, hcd, hdc⟩
      cases a with
      | bot => exact hab bot_le
      | coe a =>
        cases b with
        | bot => exact hba bot_le
        | coe b =>
          cases c with
          | bot => exact hcd bot_le
          | coe c =>
            cases d with
            | bot => exact hdc bot_le
            | coe d =>
              exact ih.1 ⟨a, b, c, d,
                WithBot.coe_lt_coe.mp hac, WithBot.coe_lt_coe.mp had,
                WithBot.coe_lt_coe.mp hbc, WithBot.coe_lt_coe.mp hbd,
                fun h => hab (WithBot.coe_le_coe.mpr h),
                fun h => hba (WithBot.coe_le_coe.mpr h),
                fun h => hcd (WithBot.coe_le_coe.mpr h),
                fun h => hdc (WithBot.coe_le_coe.mpr h)⟩
    · rintro ⟨a, b, c, d, hab, hcb, hcd, hac, hca, had, hda, hbd, hdb⟩
      cases a with
      | bot => exact hac bot_le
      | coe a =>
        cases b with
        | bot => exact hbd bot_le
        | coe b =>
          cases c with
          | bot => exact hca bot_le
          | coe c =>
            cases d with
            | bot => exact hda bot_le
            | coe d =>
              exact ih.2 ⟨a, b, c, d,
                WithBot.coe_lt_coe.mp hab, WithBot.coe_lt_coe.mp hcb,
                WithBot.coe_lt_coe.mp hcd,
                fun h => hac (WithBot.coe_le_coe.mpr h),
                fun h => hca (WithBot.coe_le_coe.mpr h),
                fun h => had (WithBot.coe_le_coe.mpr h),
                fun h => hda (WithBot.coe_le_coe.mpr h),
                fun h => hbd (WithBot.coe_le_coe.mpr h),
                fun h => hdb (WithBot.coe_le_coe.mpr h)⟩

noncomputable def orderIsoWithTop {α : Type} [PartialOrder α] (t : α) (ht : ∀ x, x ≤ t) :
    WithTop {x : α // x ≠ t} ≃o α := by
  classical
  refine
    { toFun := fun z => match z with
        | ⊤ => t
        | (x : {x : α // x ≠ t}) => x.1
      invFun := fun x => if h : x = t then ⊤ else (⟨x, h⟩ : {x : α // x ≠ t})
      left_inv := fun z => by
        cases z with
        | top => simp
        | coe x => simp [x.2]
      right_inv := fun x => by
        by_cases h : x = t <;> simp [h]
      map_rel_iff' := by
        intro z₁ z₂
        cases z₁ with
        | top =>
          cases z₂ with
          | top => simp
          | coe x₂ =>
            change t ≤ x₂.1 ↔ (⊤ : WithTop {x : α // x ≠ t}) ≤ (x₂ : WithTop {x : α // x ≠ t})
            simp only [top_le_iff, WithTop.coe_ne_top, iff_false]
            intro hle
            exact x₂.2 (le_antisymm (ht x₂.1) hle)
        | coe x₁ =>
          cases z₂ with
          | top =>
            change x₁.1 ≤ t ↔ (x₁ : WithTop {x : α // x ≠ t}) ≤ ⊤
            simp [ht x₁.1]
          | coe x₂ =>
            change x₁.1 ≤ x₂.1 ↔ (x₁ : WithTop {x : α // x ≠ t}) ≤ (x₂ : WithTop {x : α // x ≠ t})
            simp }

noncomputable def orderIsoWithBot {α : Type} [PartialOrder α] (b : α) (hb : ∀ x, b ≤ x) :
    WithBot {x : α // x ≠ b} ≃o α := by
  classical
  refine
    { toFun := fun z => match z with
        | ⊥ => b
        | (x : {x : α // x ≠ b}) => x.1
      invFun := fun x => if h : x = b then ⊥ else (⟨x, h⟩ : {x : α // x ≠ b})
      left_inv := fun z => by
        cases z with
        | bot => simp
        | coe x => simp [x.2]
      right_inv := fun x => by
        by_cases h : x = b <;> simp [h]
      map_rel_iff' := by
        intro z₁ z₂
        cases z₁ with
        | bot =>
          cases z₂ with
          | bot => simp
          | coe x₂ =>
            change b ≤ x₂.1 ↔ (⊥ : WithBot {x : α // x ≠ b}) ≤ (x₂ : WithBot {x : α // x ≠ b})
            simp [hb x₂.1]
        | coe x₁ =>
          cases z₂ with
          | bot =>
            change x₁.1 ≤ b ↔ (x₁ : WithBot {x : α // x ≠ b}) ≤ ⊥
            simp only [le_bot_iff, WithBot.coe_ne_bot, iff_false]
            intro hle
            exact x₁.2 (le_antisymm hle (hb x₁.1))
          | coe x₂ =>
            change x₁.1 ≤ x₂.1 ↔ (x₁ : WithBot {x : α // x ≠ b}) ≤ (x₂ : WithBot {x : α // x ≠ b})
            exact (WithBot.coe_le_coe (a := x₁) (b := x₂)).symm }

noncomputable def orderIsoSumClopen {α : Type} [PartialOrder α] (p : α → Prop)
    (hp : ∀ x y, x ≤ y → (p x ↔ p y)) :
    ({x : α // p x} ⊕ {x : α // ¬ p x}) ≃o α := by
  classical
  refine
    { toFun := fun z => match z with
        | Sum.inl x => x.1
        | Sum.inr x => x.1
      invFun := fun x => if h : p x then Sum.inl ⟨x, h⟩ else Sum.inr ⟨x, h⟩
      left_inv := fun z => by
        cases z with
        | inl x => simp [x.2]
        | inr x => simp [x.2]
      right_inv := fun x => by
        by_cases h : p x <;> simp [h]
      map_rel_iff' := by
        intro z₁ z₂
        cases z₁ with
        | inl x₁ =>
          cases z₂ with
          | inl x₂ =>
            change x₁.1 ≤ x₂.1 ↔
              (Sum.inl x₁ : {x : α // p x} ⊕ {x : α // ¬ p x}) ≤ Sum.inl x₂
            exact (Sum.inl_le_inl_iff (a := x₁) (b := x₂)).symm
          | inr x₂ =>
            change x₁.1 ≤ x₂.1 ↔
              (Sum.inl x₁ : {x : α // p x} ⊕ {x : α // ¬ p x}) ≤ Sum.inr x₂
            simp only [Sum.not_inl_le_inr, iff_false]
            intro hle
            exact x₂.2 ((hp x₁.1 x₂.1 hle).mp x₁.2)
        | inr x₁ =>
          cases z₂ with
          | inl x₂ =>
            change x₁.1 ≤ x₂.1 ↔
              (Sum.inr x₁ : {x : α // p x} ⊕ {x : α // ¬ p x}) ≤ Sum.inl x₂
            simp only [Sum.not_inr_le_inl, iff_false]
            intro hle
            exact x₁.2 ((hp x₁.1 x₂.1 hle).mpr x₂.2)
          | inr x₂ =>
            change x₁.1 ≤ x₂.1 ↔
              (Sum.inr x₁ : {x : α // p x} ⊕ {x : α // ¬ p x}) ≤ Sum.inr x₂
            exact (Sum.inr_le_inr_iff (a := x₁) (b := x₂)).symm }

lemma exists_minimal_le {α : Type} [PartialOrder α] [Finite α] (x : α) :
    ∃ a : α, (∀ y, y ≤ a → y = a) ∧ a ≤ x := by
  have := Fintype.ofFinite α
  have hne : ({y : α | y ≤ x}).Nonempty := ⟨x, le_rfl⟩
  obtain ⟨a, hax, hmin⟩ := (Set.toFinite {y : α | y ≤ x}).exists_minimalFor id _ hne
  refine ⟨a, ?_, hax⟩
  intro y hy
  exact le_antisymm hy (hmin (le_trans hy hax) hy)

lemma exists_maximal_ge {α : Type} [PartialOrder α] [Finite α] (x : α) :
    ∃ c : α, (∀ y, c ≤ y → y = c) ∧ x ≤ c := by
  have := Fintype.ofFinite α
  have hne : ({y : α | x ≤ y}).Nonempty := ⟨x, le_rfl⟩
  obtain ⟨c, hxc, hmax⟩ := (Set.toFinite {y : α | x ≤ y}).exists_maximalFor id _ hne
  refine ⟨c, ?_, hxc⟩
  intro y hy
  exact le_antisymm (hmax (le_trans hxc hy) hy) hy

def BipartiteReach {α : Type} [PartialOrder α] : ℕ → α → α → Prop
  | 0, a, c => a ≤ c
  | k + 1, a, c =>
      ∃ c' a' : α, (∀ y, c' ≤ y → y = c') ∧ (∀ y, y ≤ a' → y = a') ∧
        a ≤ c' ∧ a' ≤ c' ∧ BipartiteReach k a' c

lemma bipartiteReach_snoc {α : Type} [PartialOrder α] {k : ℕ} {a₀ c₁ a' c₂ : α}
    (hr : BipartiteReach k a₀ c₁)
    (hc₁ : ∀ y, c₁ ≤ y → y = c₁) (ha' : ∀ y, y ≤ a' → y = a')
    (ha'c₁ : a' ≤ c₁) (ha'c₂ : a' ≤ c₂) :
    BipartiteReach (k + 1) a₀ c₂ := by
  induction k generalizing a₀ with
  | zero =>
    exact ⟨c₁, a', hc₁, ha', hr, ha'c₁, ha'c₂⟩
  | succ k ih =>
    rcases hr with ⟨c', a'', hc', ha'', ha₀c', ha''c', hr'⟩
    exact ⟨c', a'', hc', ha'', ha₀c', ha''c', ih hr'⟩

lemma connected_has_top_or_bot_of_free {α : Type} [PartialOrder α] [Finite α] [Nonempty α]
    (hconn : ∀ p : α → Prop, (∃ x, p x) → (∃ x, ¬ p x) → ¬ ∀ x y, x ≤ y → (p x ↔ p y))
    (hbow : ¬ HasInducedBowtie α) (hN : ¬ HasInducedN α) :
    (∃ t : α, ∀ x, x ≤ t) ∨ (∃ b : α, ∀ x, b ≤ x) := by
  classical
  by_contra hneither
  push Not at hneither
  rcases hneither with ⟨hnotop, hnobot⟩
  obtain ⟨x₀⟩ := ‹Nonempty α›
  obtain ⟨a₁, ha₁_min, _⟩ := exists_minimal_le x₀
  obtain ⟨y₁, hy₁⟩ := hnobot a₁
  obtain ⟨a₂, ha₂_min, ha₂y₁⟩ := exists_minimal_le y₁
  have ha12 : a₁ ≠ a₂ := fun heq => hy₁ (heq ▸ ha₂y₁)
  obtain ⟨c₁, hc₁_max, _⟩ := exists_maximal_ge x₀
  obtain ⟨z₁, hz₁⟩ := hnotop c₁
  obtain ⟨c₂, hc₂_max, hz₁c₂⟩ := exists_maximal_ge z₁
  have hc12 : c₁ ≠ c₂ := fun heq => hz₁ (heq ▸ hz₁c₂)
  by_cases hall : ∀ a c : α, (∀ y, y ≤ a → y = a) → (∀ y, c ≤ y → y = c) → a ≤ c
  · have hle11 : a₁ ≤ c₁ := hall a₁ c₁ ha₁_min hc₁_max
    have hle12 : a₁ ≤ c₂ := hall a₁ c₂ ha₁_min hc₂_max
    have hle21 : a₂ ≤ c₁ := hall a₂ c₁ ha₂_min hc₁_max
    have hle22 : a₂ ≤ c₂ := hall a₂ c₂ ha₂_min hc₂_max
    have hna12 : ¬ a₁ ≤ a₂ := fun h => ha12 (ha₂_min a₁ h)
    have hna21 : ¬ a₂ ≤ a₁ := fun h => ha12 (ha₁_min a₂ h).symm
    have hnc12 : ¬ c₁ ≤ c₂ := fun h => hc12 (hc₁_max c₂ h).symm
    have hnc21 : ¬ c₂ ≤ c₁ := fun h => hc12 (hc₂_max c₁ h)
    have hlt11 : a₁ < c₁ := lt_of_le_of_ne hle11 (fun h => hna21 (h ▸ hle21))
    have hlt12 : a₁ < c₂ := lt_of_le_of_ne hle12 (fun h => hna21 (h ▸ hle22))
    have hlt21 : a₂ < c₁ := lt_of_le_of_ne hle21 (fun h => hna12 (h ▸ hle11))
    have hlt22 : a₂ < c₂ := lt_of_le_of_ne hle22 (fun h => hna12 (h ▸ hle12))
    exact hbow ⟨a₁, a₂, c₁, c₂, hlt11, hlt12, hlt21, hlt22, hna12, hna21, hnc12, hnc21⟩
  · push Not at hall
    rcases hall with ⟨a₀, c₀, ha₀_min, hc₀_max, hna₀c₀⟩
    have hreach_all : ∀ c : α, (∀ y, c ≤ y → y = c) → ∃ k, BipartiteReach k a₀ c := by
      let p : α → Prop := fun x =>
        ∃ c : α, (∀ y, c ≤ y → y = c) ∧ x ≤ c ∧ ∃ k, BipartiteReach k a₀ c
      have hpa₀ : p a₀ := by
        obtain ⟨c, hc_max, ha₀c⟩ := exists_maximal_ge a₀
        exact ⟨c, hc_max, ha₀c, 0, ha₀c⟩
      have hpclopen : ∀ x y, x ≤ y → (p x ↔ p y) := by
        intro x y hxy
        constructor
        · rintro ⟨c', hc'_max, hxc', k, hr⟩
          obtain ⟨a', ha'_min, ha'x⟩ := exists_minimal_le x
          obtain ⟨c'', hc''_max, hyc''⟩ := exists_maximal_ge y
          exact ⟨c'', hc''_max, hyc'', k + 1,
            bipartiteReach_snoc hr hc'_max ha'_min (le_trans ha'x hxc')
              (le_trans ha'x (le_trans hxy hyc''))⟩
        · rintro ⟨c', hc'_max, hyc', k, hr⟩
          exact ⟨c', hc'_max, le_trans hxy hyc', k, hr⟩
      have hallp : ∀ x, p x := by
        intro x
        by_contra hnx
        exact hconn p ⟨a₀, hpa₀⟩ ⟨x, hnx⟩ hpclopen
      intro c hc_max
      rcases hallp c with ⟨c', _, hcc', k, hr⟩
      have heq : c' = c := hc_max c' hcc'
      exact ⟨k, heq ▸ hr⟩
    have hex : ∃ k : ℕ, ∃ a c : α,
        (∀ y, y ≤ a → y = a) ∧ (∀ y, c ≤ y → y = c) ∧ ¬ a ≤ c ∧ BipartiteReach k a c := by
      obtain ⟨k, hk⟩ := hreach_all c₀ hc₀_max
      exact ⟨k, a₀, c₀, ha₀_min, hc₀_max, hna₀c₀, hk⟩
    have hspec := Nat.find_spec hex
    set k₀ := Nat.find hex with hk₀_def
    rcases hspec with ⟨a, c, ha_min, hc_max, hnac, hreach⟩
    cases hk₀ : k₀ with
    | zero =>
      rw [hk₀] at hreach
      exact hnac hreach
    | succ k =>
      rw [hk₀] at hreach
      rcases hreach with ⟨c', a', hc'_max, ha'_min, hac', ha'c', hreach'⟩
      have ha'c : a' ≤ c := by
        by_contra hna'c
        have hklt : k < Nat.find hex := by
          rw [← hk₀_def, hk₀]
          exact Nat.lt_succ_self k
        exact Nat.find_min hex hklt ⟨a', c, ha'_min, hc_max, hna'c, hreach'⟩
      have hnaa' : ¬ a ≤ a' := fun h => hnac (le_trans h ha'c)
      have hna'a : ¬ a' ≤ a := fun h => hnac (ha_min a' h ▸ ha'c)
      have hncc' : ¬ c ≤ c' := fun h => hnac (hc_max c' h ▸ hac')
      have hnc'c : ¬ c' ≤ c := fun h => hnac (le_trans hac' h)
      have hnca : ¬ c ≤ a := fun h => hnac (ha_min c h ▸ le_rfl)
      have hlt_ac' : a < c' := lt_of_le_of_ne hac' (fun h => hna'a (h ▸ ha'c'))
      have hlt_a'c' : a' < c' := lt_of_le_of_ne ha'c' (fun h => hnaa' (h ▸ hac'))
      have hlt_a'c : a' < c := lt_of_le_of_ne ha'c (fun h => hncc' (h ▸ ha'c'))
      exact hN ⟨a, c', a', c, hlt_ac', hlt_a'c', hlt_a'c, hnaa', hna'a, hnac, hnca, hnc'c, hncc'⟩

lemma isVPoset_backward_aux : ∀ n : ℕ, ∀ (α : Type) [PartialOrder α] [Fintype α],
    Fintype.card α = n → ¬ HasInducedBowtie α → ¬ HasInducedN α → IsVPoset α := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro α _ _ hcard hbow hN
    classical
    rcases isEmpty_or_nonempty α with hempty | hne
    · exact IsVPoset.of_isEmpty α hempty
    · by_cases hdisc : ∃ p : α → Prop, (∃ x, p x) ∧ (∃ x, ¬ p x) ∧ ∀ x y, x ≤ y → (p x ↔ p y)
      · rcases hdisc with ⟨p, ⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩, hp⟩
        have hlt1 : Fintype.card {x : α // p x} < n := by
          rw [← hcard]
          exact Fintype.card_subtype_lt hx₂
        have hlt2 : Fintype.card {x : α // ¬ p x} < n := by
          rw [← hcard]
          exact Fintype.card_subtype_lt (not_not.mpr hx₁)
        have hV1 : IsVPoset {x : α // p x} :=
          ih _ hlt1 _ rfl (not_hasInducedBowtie_of_sub p hbow) (not_hasInducedN_of_sub p hN)
        have hV2 : IsVPoset {x : α // ¬ p x} :=
          ih _ hlt2 _ rfl (not_hasInducedBowtie_of_sub (fun x => ¬ p x) hbow)
            (not_hasInducedN_of_sub (fun x => ¬ p x) hN)
        exact IsVPoset.of_iso _ _ (orderIsoSumClopen p hp) (IsVPoset.of_sum _ _ hV1 hV2)
      · have hconn : ∀ p : α → Prop, (∃ x, p x) → (∃ x, ¬ p x) →
            ¬ ∀ x y, x ≤ y → (p x ↔ p y) := fun p h1 h2 hp => hdisc ⟨p, h1, h2, hp⟩
        rcases connected_has_top_or_bot_of_free hconn hbow hN with ⟨t, ht⟩ | ⟨b, hb⟩
        · have hlt : Fintype.card {x : α // x ≠ t} < n := by
            rw [← hcard]
            exact Fintype.card_subtype_lt (by simp : ¬ (t ≠ t))
          have hVsub : IsVPoset {x : α // x ≠ t} :=
            ih _ hlt _ rfl (not_hasInducedBowtie_of_sub (fun x => x ≠ t) hbow)
              (not_hasInducedN_of_sub (fun x => x ≠ t) hN)
          exact IsVPoset.of_iso _ _ (orderIsoWithTop t ht) (IsVPoset.of_withTop _ hVsub)
        · have hlt : Fintype.card {x : α // x ≠ b} < n := by
            rw [← hcard]
            exact Fintype.card_subtype_lt (by simp : ¬ (b ≠ b))
          have hVsub : IsVPoset {x : α // x ≠ b} :=
            ih _ hlt _ rfl (not_hasInducedBowtie_of_sub (fun x => x ≠ b) hbow)
              (not_hasInducedN_of_sub (fun x => x ≠ b) hN)
          exact IsVPoset.of_iso _ _ (orderIsoWithBot b hb) (IsVPoset.of_withBot _ hVsub)

lemma isVPoset_iff (α : Type) [PartialOrder α] [Finite α] :
    IsVPoset α ↔ ¬ HasInducedBowtie α ∧ ¬ HasInducedN α := by
  constructor
  · exact isVPoset_forward
  · rintro ⟨hbow, hN⟩
    have := Fintype.ofFinite α
    exact isVPoset_backward_aux (Fintype.card α) α rfl hbow hN

lemma isUpperForest_forward {α : Type} [PartialOrder α] (h : IsUpperForest α) :
    ∀ a b c : α, a ≤ b → a ≤ c → b ≤ c ∨ c ≤ b := by
  induction h with
  | of_isEmpty α hempty => intro a; exact (hempty.false a).elim
  | of_iso α β e _ ih =>
    intro a b c hab hac
    rcases ih (e.symm a) (e.symm b) (e.symm c)
      (e.symm.le_iff_le.mpr hab) (e.symm.le_iff_le.mpr hac) with hbc | hcb
    · exact Or.inl (e.symm.le_iff_le.mp hbc)
    · exact Or.inr (e.symm.le_iff_le.mp hcb)
  | of_sum α β _ _ ihα ihβ =>
    rintro (a | a) (b | b) (c | c) hab hac
    · rcases ihα a b c (Sum.inl_le_inl_iff.mp hab) (Sum.inl_le_inl_iff.mp hac) with h | h
      · exact Or.inl (Sum.inl_le_inl_iff.mpr h)
      · exact Or.inr (Sum.inl_le_inl_iff.mpr h)
    · exact absurd hac (by simp)
    · exact absurd hab (by simp)
    · exact absurd hab (by simp)
    · exact absurd hab (by simp)
    · exact absurd hab (by simp)
    · exact absurd hac (by simp)
    · rcases ihβ a b c (Sum.inr_le_inr_iff.mp hab) (Sum.inr_le_inr_iff.mp hac) with h | h
      · exact Or.inl (Sum.inr_le_inr_iff.mpr h)
      · exact Or.inr (Sum.inr_le_inr_iff.mpr h)
  | of_withTop α _ ih =>
    intro a b c hab hac
    cases b with
    | top => exact Or.inr le_top
    | coe b =>
      cases c with
      | top => exact Or.inl le_top
      | coe c =>
        cases a with
        | top => exact absurd hab (by simp)
        | coe a =>
          rcases ih a b c (WithTop.coe_le_coe.mp hab) (WithTop.coe_le_coe.mp hac) with h | h
          · exact Or.inl (WithTop.coe_le_coe.mpr h)
          · exact Or.inr (WithTop.coe_le_coe.mpr h)

lemma isUpperForest_backward_aux : ∀ n : ℕ, ∀ (α : Type) [PartialOrder α] [Fintype α],
    Fintype.card α = n →
    (∀ a b c : α, a ≤ b → a ≤ c → b ≤ c ∨ c ≤ b) →
    IsUpperForest α := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro α _ _ hcard htree
    classical
    rcases isEmpty_or_nonempty α with hempty | hne
    · exact IsUpperForest.of_isEmpty α hempty
    · by_cases hdisc : ∃ p : α → Prop, (∃ x, p x) ∧ (∃ x, ¬ p x) ∧ ∀ x y, x ≤ y → (p x ↔ p y)
      · rcases hdisc with ⟨p, ⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩, hp⟩
        have hlt1 : Fintype.card {x : α // p x} < n := by
          rw [← hcard]; exact Fintype.card_subtype_lt hx₂
        have hlt2 : Fintype.card {x : α // ¬ p x} < n := by
          rw [← hcard]; exact Fintype.card_subtype_lt (not_not.mpr hx₁)
        have h1 : IsUpperForest {x : α // p x} :=
          ih _ hlt1 _ rfl (fun a b c hab hac => htree a.1 b.1 c.1 hab hac)
        have h2 : IsUpperForest {x : α // ¬ p x} :=
          ih _ hlt2 _ rfl (fun a b c hab hac => htree a.1 b.1 c.1 hab hac)
        exact IsUpperForest.of_iso _ _ (orderIsoSumClopen p hp) (IsUpperForest.of_sum _ _ h1 h2)
      · obtain ⟨x₀⟩ := hne
        obtain ⟨t, ht_max, _⟩ := exists_maximal_ge x₀
        have ht : ∀ x : α, x ≤ t := by
          intro x
          by_contra hnx
          apply hdisc
          refine ⟨fun y => y ≤ t, ⟨t, le_rfl⟩, ⟨x, hnx⟩, ?_⟩
          intro u v huv
          constructor
          · intro hut
            rcases htree u v t huv hut with hvt | htv
            · exact hvt
            · rw [ht_max v htv]
          · intro hvt
            exact le_trans huv hvt
        have hlt : Fintype.card {x : α // x ≠ t} < n := by
          rw [← hcard]; exact Fintype.card_subtype_lt (by simp : ¬ (t ≠ t))
        have hsub : IsUpperForest {x : α // x ≠ t} :=
          ih _ hlt _ rfl (fun a b c hab hac => htree a.1 b.1 c.1 hab hac)
        exact IsUpperForest.of_iso _ _ (orderIsoWithTop t ht) (IsUpperForest.of_withTop _ hsub)

lemma isUpperForest_iff (α : Type) [PartialOrder α] [Finite α] :
    IsUpperForest α ↔ ∀ a b c : α, a ≤ b → a ≤ c → b ≤ c ∨ c ≤ b := by
  constructor
  · exact isUpperForest_forward
  · intro htree
    have := Fintype.ofFinite α
    exact isUpperForest_backward_aux (Fintype.card α) α rfl htree

lemma isLowerForest_forward {α : Type} [PartialOrder α] (h : IsLowerForest α) :
    ∀ a b c : α, b ≤ a → c ≤ a → b ≤ c ∨ c ≤ b := by
  induction h with
  | of_isEmpty α hempty => intro a; exact (hempty.false a).elim
  | of_iso α β e _ ih =>
    intro a b c hba hca
    rcases ih (e.symm a) (e.symm b) (e.symm c)
      (e.symm.le_iff_le.mpr hba) (e.symm.le_iff_le.mpr hca) with hbc | hcb
    · exact Or.inl (e.symm.le_iff_le.mp hbc)
    · exact Or.inr (e.symm.le_iff_le.mp hcb)
  | of_sum α β _ _ ihα ihβ =>
    rintro (a | a) (b | b) (c | c) hba hca
    · rcases ihα a b c (Sum.inl_le_inl_iff.mp hba) (Sum.inl_le_inl_iff.mp hca) with h | h
      · exact Or.inl (Sum.inl_le_inl_iff.mpr h)
      · exact Or.inr (Sum.inl_le_inl_iff.mpr h)
    · exact absurd hca (by simp)
    · exact absurd hba (by simp)
    · exact absurd hba (by simp)
    · exact absurd hba (by simp)
    · exact absurd hba (by simp)
    · exact absurd hca (by simp)
    · rcases ihβ a b c (Sum.inr_le_inr_iff.mp hba) (Sum.inr_le_inr_iff.mp hca) with h | h
      · exact Or.inl (Sum.inr_le_inr_iff.mpr h)
      · exact Or.inr (Sum.inr_le_inr_iff.mpr h)
  | of_withBot α _ ih =>
    intro a b c hba hca
    cases b with
    | bot => exact Or.inl bot_le
    | coe b =>
      cases c with
      | bot => exact Or.inr bot_le
      | coe c =>
        cases a with
        | bot => exact absurd hba (by simp)
        | coe a =>
          rcases ih a b c (WithBot.coe_le_coe.mp hba) (WithBot.coe_le_coe.mp hca) with h | h
          · exact Or.inl (WithBot.coe_le_coe.mpr h)
          · exact Or.inr (WithBot.coe_le_coe.mpr h)

lemma isLowerForest_backward_aux : ∀ n : ℕ, ∀ (α : Type) [PartialOrder α] [Fintype α],
    Fintype.card α = n →
    (∀ a b c : α, b ≤ a → c ≤ a → b ≤ c ∨ c ≤ b) →
    IsLowerForest α := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro α _ _ hcard htree
    classical
    rcases isEmpty_or_nonempty α with hempty | hne
    · exact IsLowerForest.of_isEmpty α hempty
    · by_cases hdisc : ∃ p : α → Prop, (∃ x, p x) ∧ (∃ x, ¬ p x) ∧ ∀ x y, x ≤ y → (p x ↔ p y)
      · rcases hdisc with ⟨p, ⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩, hp⟩
        have hlt1 : Fintype.card {x : α // p x} < n := by
          rw [← hcard]; exact Fintype.card_subtype_lt hx₂
        have hlt2 : Fintype.card {x : α // ¬ p x} < n := by
          rw [← hcard]; exact Fintype.card_subtype_lt (not_not.mpr hx₁)
        have h1 : IsLowerForest {x : α // p x} :=
          ih _ hlt1 _ rfl (fun a b c hba hca => htree a.1 b.1 c.1 hba hca)
        have h2 : IsLowerForest {x : α // ¬ p x} :=
          ih _ hlt2 _ rfl (fun a b c hba hca => htree a.1 b.1 c.1 hba hca)
        exact IsLowerForest.of_iso _ _ (orderIsoSumClopen p hp) (IsLowerForest.of_sum _ _ h1 h2)
      · obtain ⟨x₀⟩ := hne
        obtain ⟨b, hb_min, _⟩ := exists_minimal_le x₀
        have hb : ∀ x : α, b ≤ x := by
          intro x
          by_contra hnx
          apply hdisc
          refine ⟨fun y => b ≤ y, ⟨b, le_rfl⟩, ⟨x, hnx⟩, ?_⟩
          intro u v huv
          constructor
          · intro hbu
            exact le_trans hbu huv
          · intro hbv
            rcases htree v u b huv hbv with hub | hbu
            · rw [hb_min u hub]
            · exact hbu
        have hlt : Fintype.card {x : α // x ≠ b} < n := by
          rw [← hcard]; exact Fintype.card_subtype_lt (by simp : ¬ (b ≠ b))
        have hsub : IsLowerForest {x : α // x ≠ b} :=
          ih _ hlt _ rfl (fun a b c hba hca => htree a.1 b.1 c.1 hba hca)
        exact IsLowerForest.of_iso _ _ (orderIsoWithBot b hb) (IsLowerForest.of_withBot _ hsub)

lemma isLowerForest_iff (α : Type) [PartialOrder α] [Finite α] :
    IsLowerForest α ↔ ∀ a b c : α, b ≤ a → c ≤ a → b ≤ c ∨ c ≤ b := by
  constructor
  · exact isLowerForest_forward
  · intro htree
    have := Fintype.ofFinite α
    exact isLowerForest_backward_aux (Fintype.card α) α rfl htree

lemma parent_statement :
    ∃ C : (α : Type) → PartialOrder α → Prop,
      (∀ (α : Type) [PartialOrder α], IsEmpty α → C α inferInstance) ∧
      (∀ (α β : Type) [PartialOrder α] [PartialOrder β], (α ≃o β) →
        C α inferInstance → C β inferInstance) ∧
      (∀ (α β : Type) [PartialOrder α] [PartialOrder β],
        C α inferInstance → C β inferInstance → C (α ⊕ β) inferInstance) ∧
      (∀ (α : Type) [PartialOrder α], C α inferInstance → C (WithTop α) inferInstance) ∧
      (∀ (α : Type) [PartialOrder α], C α inferInstance → C (WithBot α) inferInstance) ∧
      (∀ (α : Type) [PartialOrder α] (a b c d : α),
        a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        (∀ x, x = a ∨ x = b ∨ x = c ∨ x = d) →
        (∀ x y, x ≤ y ↔ x = y ∨ ((x = a ∨ x = b) ∧ (y = c ∨ y = d))) →
        ¬ C α inferInstance) ∧
      (∀ (α : Type) [PartialOrder α] (a b c d : α),
        a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        (∀ x, x = a ∨ x = b ∨ x = c ∨ x = d) →
        (∀ x y, x ≤ y ↔ x = y ∨ (x = a ∧ y = b) ∨ (x = c ∧ y = b) ∨ (x = c ∧ y = d)) →
        ¬ C α inferInstance) := by
  refine ⟨fun α h => @IsVPoset α h,
    fun α _ h => IsVPoset.of_isEmpty α h,
    fun α β _ _ e h => IsVPoset.of_iso α β e h,
    fun α β _ _ hα hβ => IsVPoset.of_sum α β hα hβ,
    fun α _ h => IsVPoset.of_withTop α h,
    fun α _ h => IsVPoset.of_withBot α h, ?_, ?_⟩
  · intro α _ a b c d hab hac had hbc hbd hcd _ hle hV
    apply (isVPoset_forward hV).1
    refine ⟨a, b, c, d,
      lt_of_le_of_ne ((hle a c).mpr (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩)) hac,
      lt_of_le_of_ne ((hle a d).mpr (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩)) had,
      lt_of_le_of_ne ((hle b c).mpr (Or.inr ⟨Or.inr rfl, Or.inl rfl⟩)) hbc,
      lt_of_le_of_ne ((hle b d).mpr (Or.inr ⟨Or.inr rfl, Or.inr rfl⟩)) hbd, ?_, ?_, ?_, ?_⟩
    · intro h; rcases (hle a b).mp h with rfl | ⟨_, rfl | rfl⟩
      · exact hab rfl
      · exact hbc rfl
      · exact hbd rfl
    · intro h; rcases (hle b a).mp h with rfl | ⟨_, rfl | rfl⟩
      · exact hab rfl
      · exact hac rfl
      · exact had rfl
    · intro h; rcases (hle c d).mp h with rfl | ⟨rfl | rfl, _⟩
      · exact hcd rfl
      · exact hac rfl
      · exact hbc rfl
    · intro h; rcases (hle d c).mp h with rfl | ⟨rfl | rfl, _⟩
      · exact hcd rfl
      · exact had rfl
      · exact hbd rfl
  · intro α _ a b c d hab hac had hbc hbd hcd _ hle hV
    apply (isVPoset_forward hV).2
    refine ⟨a, b, c, d,
      lt_of_le_of_ne ((hle a b).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))) hab,
      lt_of_le_of_ne ((hle c b).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) hbc.symm,
      lt_of_le_of_ne ((hle c d).mpr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))) hcd,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; rcases (hle a c).mp h with rfl | ⟨_, h1⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hac rfl
      · exact hbc h1.symm
      · exact hac h1
      · exact hac h1
    · intro h; rcases (hle c a).mp h with rfl | ⟨h1, _⟩ | ⟨_, h1⟩ | ⟨_, h1⟩
      · exact hac rfl
      · exact hac h1.symm
      · exact hab h1
      · exact had h1
    · intro h; rcases (hle a d).mp h with rfl | ⟨_, h1⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact had rfl
      · exact hbd h1.symm
      · exact hac h1
      · exact hac h1
    · intro h; rcases (hle d a).mp h with rfl | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact had rfl
      · exact had h1.symm
      · exact hcd h1.symm
      · exact hcd h1.symm
    · intro h; rcases (hle b d).mp h with rfl | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hbd rfl
      · exact hab h1.symm
      · exact hbc h1
      · exact hbc h1
    · intro h; rcases (hle d b).mp h with rfl | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hbd rfl
      · exact had h1.symm
      · exact hcd h1.symm
      · exact hcd h1.symm

end MO207749Proof

theorem OMA.solution : type_of% @OMA.S_mo_207749_c2.main :=
  ⟨MO207749Proof.parent_statement,
   MO207749Proof.isVPoset_iff,
   MO207749Proof.isUpperForest_iff,
   MO207749Proof.isLowerForest_iff⟩
