import OMAStatements.S_mo_304470_c2
import Mathlib

open OMA.S_mo_304470_c2 Set TopologicalSpace

/-!
# Proof of MathOverflow 304470 (complete edition)

Credit: @pankajarm; question asked on MathOverflow by Thomas (comment by Tri); parent statement
statements/mo-304470.lean by @zarnab222-dev (pull request 123278); parent proof
proofs/mo-304470.lean by @faddat (pull request 176085).

We prove all five conjuncts of `OMA.S_mo_304470_c2.main`:
1. Parent background proposition: an infinite antichain is not Hausdorff under `orderTop`
   (adapting proofs/mo-304470.lean).
2. Negative answer to Questions 1 and 3: the Dedekind-MacNeille completion of the countably
   infinite antichain on `ℕ` is the bounded complete lattice `MInf = {⊥, ⊤} ∪ {atom n | n : ℕ}`,
   in which every `orderTop`-open set containing an atom misses only finitely many atoms; hence
   `orderTop MInf` is not Hausdorff and `≤` is not closed in `MInf × MInf`.
3. Question 2, direction `(2) ⇒ (1)`: if every incomparable pair `x ≰ y` is separated by disjoint
   open up-set `U ∋ x` and open down-set `V ∋ y`, then `≤` is closed in `X × X`.
4. Question 2, `(1) ⇒ T2Space`: if `≤` is closed in `X × X`, then `diagonal = (≤) ∩ (≥)` is closed,
   hence `X` is Hausdorff.
5. Question 2, refutation of `(1) ⇒ (2)`: on `Option ℝ` with the `K`-topology on `some`
   (`K = {1 / (n + 1) | n : ℕ}` closed) and isolated `none`, ordered by
   `a ≤ b ↔ a = b ∨ (a ∈ some '' K ∧ b = none)`, the order `≤` is closed in `X × X` while
   `some 0 ≰ none` cannot be separated by a disjoint open up-set and open down-set.
-/

namespace OMA.P304470_c2

theorem part1 :
    ∀ (X : Type) [PartialOrder X], Infinite X → (∀ x y : X, x ≠ y → ¬ x ≤ y) →
      ¬ @T2Space X (orderTop X) := by
  intro X _ hInf hincomp hT
  let _ : Infinite X := hInf
  let _ : TopologicalSpace X := orderTop X
  let _ : T2Space X := hT
  have hle (x y : X) : x ≤ y ↔ x = y := by
    constructor
    · intro h
      by_contra hne
      exact hincomp x y hne h
    · rintro rfl
      exact le_rfl
  have hc : (TopologicalSpace.cofinite : TopologicalSpace X) ≤ orderTop X := by
    apply le_generateFrom
    rintro s (⟨x, rfl⟩ | ⟨x, rfl⟩) _
    · simpa only [hle, compl_ofPred, not_not, ofPred_eq_eq_singleton'] using finite_singleton x
    · simpa only [hle, compl_ofPred, not_not, ofPred_eq_eq_singleton] using finite_singleton x
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := t2_separation hxy
  have hu' : uᶜ.Finite := hc u hu ⟨x, hxu⟩
  have hv' : vᶜ.Finite := hc v hv ⟨y, hyv⟩
  have hall : uᶜ ∪ vᶜ = (univ : Set X) := by
    rw [← compl_inter, disjoint_iff_inter_eq_empty.mp huv, compl_empty]
  exact infinite_univ (hall ▸ hu'.union hv')

theorem part3 :
    ∀ (X : Type) [PartialOrder X] (τ : TopologicalSpace X),
      (∀ x y : X, ¬ x ≤ y →
        ∃ U V : Set X, @IsOpen X τ U ∧ @IsOpen X τ V ∧
          Disjoint U V ∧ x ∈ U ∧ y ∈ V ∧ IsUpperSet U ∧ IsLowerSet V) →
      @IsClosed (X × X) (@instTopologicalSpaceProd X X τ τ) {p : X × X | p.1 ≤ p.2} := by
  intro X _ τ hsep
  let _ : TopologicalSpace X := τ
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  rintro ⟨x, y⟩ hxy
  have hnot : ¬ x ≤ y := hxy
  obtain ⟨U, V, hUo, hVo, hdisj, hxU, hyV, hUup, _⟩ := hsep x y hnot
  refine ⟨U ×ˢ V, ?_, hUo.prod hVo, ⟨hxU, hyV⟩⟩
  rintro ⟨u, v⟩ ⟨huU, hvV⟩ huv
  have hvU : v ∈ U := hUup huv huU
  exact Set.disjoint_left.mp hdisj hvU hvV

theorem part4 :
    ∀ (X : Type) [PartialOrder X] (τ : TopologicalSpace X),
      @IsClosed (X × X) (@instTopologicalSpaceProd X X τ τ) {p : X × X | p.1 ≤ p.2} →
      @T2Space X τ := by
  intro X _ τ hcl
  let _ : TopologicalSpace X := τ
  rw [t2_iff_isClosed_diagonal]
  have hge : IsClosed {p : X × X | p.2 ≤ p.1} := hcl.preimage continuous_swap
  have hdiag : Set.diagonal X = {p : X × X | p.1 ≤ p.2} ∩ {p : X × X | p.2 ≤ p.1} := by
    ext ⟨x, y⟩
    simp only [Set.mem_diagonal_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h => h ▸ ⟨le_rfl, le_rfl⟩, fun ⟨h1, h2⟩ => le_antisymm h1 h2⟩
  rw [hdiag]
  exact hcl.inter hge

section DMCompletion

private abbrev discreteNatOrder : PartialOrder ℕ where
  le a b := a = b
  lt _ _ := False
  le_refl _ := rfl
  le_trans _ _ _ h1 h2 := h1.trans h2
  le_antisymm _ _ h _ := h
  lt_iff_le_not_ge _ _ := by simp [eq_comm]

private inductive MInf : Type
  | bot : MInf
  | atom : ℕ → MInf
  | top : MInf

private def mLe : MInf → MInf → Prop
  | MInf.bot, _ => True
  | _, MInf.top => True
  | MInf.atom m, MInf.atom n => m = n
  | MInf.atom _, MInf.bot => False
  | MInf.top, MInf.bot => False
  | MInf.top, MInf.atom _ => False

private abbrev mPartialOrder : PartialOrder MInf where
  le := mLe
  le_refl x := by cases x <;> trivial
  le_trans x y z h1 h2 := by
    cases x <;> cases y <;> cases z <;> simp_all [mLe]
  le_antisymm x y h1 h2 := by
    cases x <;> cases y <;> simp_all [mLe]

private noncomputable def mSup (S : Set MInf) : MInf :=
  open Classical in
  if ∀ x ∈ S, x = MInf.bot then MInf.bot
  else if h : ∃ n : ℕ, ∀ x ∈ S, x = MInf.bot ∨ x = MInf.atom n then
    MInf.atom (Classical.choose h)
  else MInf.top

private lemma isLUB_mSup (S : Set MInf) : @IsLUB MInf mPartialOrder.toLE S (mSup S) := by
  classical
  let _ : PartialOrder MInf := mPartialOrder
  unfold mSup
  split_ifs with hbot hatom
  · refine ⟨fun x hx => ?_, fun b _ => by cases b <;> trivial⟩
    rw [hbot x hx]
  · set n := Classical.choose hatom
    have hn : ∀ x ∈ S, x = MInf.bot ∨ x = MInf.atom n := Classical.choose_spec hatom
    have hex : MInf.atom n ∈ S := by
      push Not at hbot
      obtain ⟨x, hxS, hxne⟩ := hbot
      rcases hn x hxS with rfl | rfl
      · exact absurd rfl hxne
      · exact hxS
    refine ⟨fun x hx => ?_, fun b hb => ?_⟩
    · rcases hn x hx with rfl | rfl
      · trivial
      · exact le_rfl
    · exact hb hex
  · refine ⟨fun x _ => by cases x <;> trivial, fun b hb => ?_⟩
    cases b with
    | top => trivial
    | bot =>
      exfalso
      apply hbot
      intro x hx
      have hxle : mLe x MInf.bot := hb hx
      cases x <;> simp_all [mLe]
    | atom n =>
      exfalso
      apply hatom
      refine ⟨n, fun x hx => ?_⟩
      have hxle : mLe x (MInf.atom n) := hb hx
      cases x <;> simp_all [mLe]

private noncomputable instance instCompleteLatticeMInf : CompleteLattice MInf :=
  @completeLatticeOfSup MInf mPartialOrder ⟨mSup⟩ isLUB_mSup

private lemma mInf_le_iff (x y : MInf) : x ≤ y ↔ mLe x y := Iff.rfl

private lemma isDMCompletion_mInf :
    @IsDMCompletion ℕ MInf discreteNatOrder instCompleteLatticeMInf MInf.atom := by
  constructor
  · intro m n
    rfl
  · intro a
    constructor
    · symm
      apply IsLUB.sSup_eq
      cases a with
      | bot =>
        have hempty : {d : MInf | ∃ x : ℕ, d = MInf.atom x ∧ MInf.atom x ≤ MInf.bot} = ∅ := by
          ext d
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
          intro x _ h
          exact h
        rw [hempty]
        exact ⟨fun _ h => h.elim, fun b _ => by cases b <;> trivial⟩
      | atom n =>
        have hsing : {d : MInf | ∃ x : ℕ, d = MInf.atom x ∧ MInf.atom x ≤ MInf.atom n} =
            {MInf.atom n} := by
          ext d
          simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
          constructor
          · rintro ⟨x, rfl, h⟩
            have hxn : x = n := h
            rw [hxn]
          · rintro rfl
            exact ⟨n, rfl, rfl⟩
        rw [hsing]
        exact isLUB_singleton
      | top =>
        refine ⟨fun d _ => by cases d <;> trivial, fun b hb => ?_⟩
        have h0 : MInf.atom 0 ≤ b := hb ⟨0, rfl, trivial⟩
        have h1 : MInf.atom 1 ≤ b := hb ⟨1, rfl, trivial⟩
        cases b with
        | top => trivial
        | bot => exact h0
        | atom k =>
          have hk0 : 0 = k := h0
          have hk1 : 1 = k := h1
          omega
    · symm
      apply IsGLB.sInf_eq
      cases a with
      | top =>
        have hempty : {d : MInf | ∃ x : ℕ, d = MInf.atom x ∧ MInf.top ≤ MInf.atom x} = ∅ := by
          ext d
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
          intro x _ h
          exact h
        rw [hempty]
        exact ⟨fun _ h => h.elim, fun b _ => by cases b <;> trivial⟩
      | atom n =>
        have hsing : {d : MInf | ∃ x : ℕ, d = MInf.atom x ∧ MInf.atom n ≤ MInf.atom x} =
            {MInf.atom n} := by
          ext d
          simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
          constructor
          · rintro ⟨x, rfl, h⟩
            have hnx : n = x := h
            rw [hnx]
          · rintro rfl
            exact ⟨n, rfl, rfl⟩
        rw [hsing]
        exact isGLB_singleton
      | bot =>
        refine ⟨fun d _ => by cases d <;> trivial, fun b hb => ?_⟩
        have h0 : b ≤ MInf.atom 0 := hb ⟨0, rfl, trivial⟩
        have h1 : b ≤ MInf.atom 1 := hb ⟨1, rfl, trivial⟩
        cases b with
        | bot => trivial
        | top => exact h0
        | atom k =>
          have hk0 : k = 0 := h0
          have hk1 : k = 1 := h1
          omega

private abbrev mCofTop : TopologicalSpace MInf where
  IsOpen S := (∃ n : ℕ, MInf.atom n ∈ S) → ({n : ℕ | MInf.atom n ∉ S}).Finite
  isOpen_univ := fun _ => by simp
  isOpen_inter s t hs ht := fun ⟨n, hns, hnt⟩ => by
    have hsub : {k : ℕ | MInf.atom k ∉ s ∩ t} ⊆
        {k : ℕ | MInf.atom k ∉ s} ∪ {k : ℕ | MInf.atom k ∉ t} := by
      intro k hk
      by_cases hks : MInf.atom k ∈ s
      · right; exact fun hkt => hk ⟨hks, hkt⟩
      · left; exact hks
    exact ((hs ⟨n, hns⟩).union (ht ⟨n, hnt⟩)).subset hsub
  isOpen_sUnion F hF := fun ⟨n, hn⟩ => by
    obtain ⟨S, hSF, hnS⟩ := Set.mem_sUnion.mp hn
    have hsub : {k : ℕ | MInf.atom k ∉ ⋃₀ F} ⊆ {k : ℕ | MInf.atom k ∉ S} := by
      intro k hk hks
      exact hk (Set.mem_sUnion.mpr ⟨S, hSF, hks⟩)
    exact (hF S hSF ⟨n, hnS⟩).subset hsub

private lemma mCofTop_le_orderTop : mCofTop ≤ orderTop MInf := by
  apply le_generateFrom
  rintro S (⟨x, rfl⟩ | ⟨x, rfl⟩) ⟨n, hn⟩
  · cases x with
    | bot =>
      exfalso
      exact hn ((mInf_le_iff _ _).mpr trivial)
    | top =>
      have hempty : {k : ℕ | MInf.atom k ∉ {y : MInf | ¬ MInf.top ≤ y}} = ∅ := by
        ext k
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not, mInf_le_iff]
        exact id
      rw [hempty]
      exact Set.finite_empty
    | atom m =>
      have hsing : {k : ℕ | MInf.atom k ∉ {y : MInf | ¬ MInf.atom m ≤ y}} = {m} := by
        ext k
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, not_not, mInf_le_iff, mLe]
        exact eq_comm
      rw [hsing]
      exact Set.finite_singleton m
  · cases x with
    | top =>
      exfalso
      exact hn ((mInf_le_iff _ _).mpr trivial)
    | bot =>
      have hempty : {k : ℕ | MInf.atom k ∉ {y : MInf | ¬ y ≤ MInf.bot}} = ∅ := by
        ext k
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not, mInf_le_iff]
        exact id
      rw [hempty]
      exact Set.finite_empty
    | atom m =>
      have hsing : {k : ℕ | MInf.atom k ∉ {y : MInf | ¬ y ≤ MInf.atom m}} = {m} := by
        ext k
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, not_not, mInf_le_iff, mLe]
      rw [hsing]
      exact Set.finite_singleton m

private lemma not_t2_orderTop_mInf : ¬ @T2Space MInf (orderTop MInf) := by
  intro hT
  let _ : TopologicalSpace MInf := orderTop MInf
  let _ : T2Space MInf := hT
  have hne : MInf.atom 0 ≠ MInf.atom 1 := by intro h; cases h
  obtain ⟨U, V, hUo, hVo, h0U, h1V, hdisj⟩ := t2_separation hne
  have hUf : ({k : ℕ | MInf.atom k ∉ U}).Finite := mCofTop_le_orderTop U hUo ⟨0, h0U⟩
  have hVf : ({k : ℕ | MInf.atom k ∉ V}).Finite := mCofTop_le_orderTop V hVo ⟨1, h1V⟩
  have hall : {k : ℕ | MInf.atom k ∉ U} ∪ {k : ℕ | MInf.atom k ∉ V} = (univ : Set ℕ) := by
    ext k
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    by_cases hkU : MInf.atom k ∈ U
    · right
      exact fun hkV => Set.disjoint_left.mp hdisj hkU hkV
    · left
      exact hkU
  exact Set.infinite_univ (hall ▸ hUf.union hVf)

theorem part2 :
    ∃ (P D : Type) (_ : PartialOrder P) (_ : CompleteLattice D) (φ : P → D),
      IsDMCompletion φ ∧
      ¬ @T2Space D (orderTop D) ∧
      ¬ @IsClosed (D × D) (@instTopologicalSpaceProd D D (orderTop D) (orderTop D))
          {p : D × D | p.1 ≤ p.2} := by
  refine ⟨ℕ, MInf, discreteNatOrder, instCompleteLatticeMInf, MInf.atom,
    isDMCompletion_mInf, not_t2_orderTop_mInf, ?_⟩
  intro hcl
  exact not_t2_orderTop_mInf (part4 MInf (orderTop MInf) hcl)

end DMCompletion

section CounterexampleQ2

private def KSet : Set ℝ :=
  Set.range (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1))

private abbrev KTop : TopologicalSpace ℝ where
  IsOpen U := ∃ V W : Set ℝ, IsOpen V ∧ IsOpen W ∧ U = V ∪ (W \ KSet)
  isOpen_univ := ⟨univ, ∅, isOpen_univ, isOpen_empty, by simp⟩
  isOpen_inter U₁ U₂ h₁ h₂ := by
    obtain ⟨V₁, W₁, hV₁, hW₁, rfl⟩ := h₁
    obtain ⟨V₂, W₂, hV₂, hW₂, rfl⟩ := h₂
    refine ⟨V₁ ∩ V₂, (V₁ ∩ W₂) ∪ (W₁ ∩ V₂) ∪ (W₁ ∩ W₂), hV₁.inter hV₂,
      ((hV₁.inter hW₂).union (hW₁.inter hV₂)).union (hW₁.inter hW₂), ?_⟩
    ext x
    by_cases hx : x ∈ KSet
    · simp [hx]
    · simp [hx]; tauto
  isOpen_sUnion F hF := by
    choose V W hV hW hEq using fun s (hs : s ∈ F) => hF s hs
    refine ⟨⋃ s, ⋃ hs : s ∈ F, V s hs, ⋃ s, ⋃ hs : s ∈ F, W s hs,
      isOpen_iUnion fun s => isOpen_iUnion fun hs => hV s hs,
      isOpen_iUnion fun s => isOpen_iUnion fun hs => hW s hs, ?_⟩
    ext x
    constructor
    · rintro ⟨s, hsF, hxs⟩
      rw [hEq s hsF] at hxs
      rcases hxs with hxV | ⟨hxW, hxK⟩
      · left; exact Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨hsF, hxV⟩⟩
      · right; exact ⟨Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨hsF, hxW⟩⟩, hxK⟩
    · rintro (hxV | ⟨hxW, hxK⟩)
      · obtain ⟨s, hs⟩ := Set.mem_iUnion.mp hxV
        obtain ⟨hsF, hxs⟩ := Set.mem_iUnion.mp hs
        refine ⟨s, hsF, ?_⟩
        rw [hEq s hsF]
        exact Or.inl hxs
      · obtain ⟨s, hs⟩ := Set.mem_iUnion.mp hxW
        obtain ⟨hsF, hxs⟩ := Set.mem_iUnion.mp hs
        refine ⟨s, hsF, ?_⟩
        rw [hEq s hsF]
        exact Or.inr ⟨hxs, hxK⟩

private lemma isOpen_KTop_of_isOpen {U : Set ℝ} (hU : IsOpen U) : @IsOpen ℝ KTop U :=
  ⟨U, ∅, hU, isOpen_empty, by simp⟩

private lemma isOpen_KSet_compl_KTop : @IsOpen ℝ KTop KSetᶜ :=
  ⟨∅, univ, isOpen_empty, isOpen_univ, by rw [empty_union, Set.compl_eq_univ_sdiff]⟩

private inductive OptR : Type
  | pt : ℝ → OptR
  | topPt : OptR

private lemma optR_pt_injective : Function.Injective OptR.pt := fun _ _ h => OptR.pt.inj h

private abbrev OptKTop : TopologicalSpace OptR where
  IsOpen U := @IsOpen ℝ KTop (OptR.pt ⁻¹' U)
  isOpen_univ := KTop.isOpen_univ
  isOpen_inter U₁ U₂ h₁ h₂ := KTop.isOpen_inter _ _ h₁ h₂
  isOpen_sUnion F hF := by
    have heq : OptR.pt ⁻¹' (⋃₀ F) = ⋃₀ ((fun S : Set OptR => OptR.pt ⁻¹' S) '' F) := by
      ext r
      simp
    rw [heq]
    refine KTop.isOpen_sUnion _ ?_
    rintro _ ⟨S, hSF, rfl⟩
    exact hF S hSF

private lemma t2_OptKTop : @T2Space OptR OptKTop := by
  let _ : TopologicalSpace OptR := OptKTop
  refine ⟨fun a b hne => ?_⟩
  cases a with
  | topPt =>
    cases b with
    | topPt => exact absurd rfl hne
    | pt r₂ =>
      refine ⟨{OptR.topPt}, {OptR.topPt}ᶜ, ?_, ?_, rfl, by simp, disjoint_compl_right⟩
      · change @IsOpen ℝ KTop (OptR.pt ⁻¹' {OptR.topPt})
        have : (OptR.pt ⁻¹' ({OptR.topPt} : Set OptR)) = ∅ := by ext x; simp
        rw [this]
        exact isOpen_KTop_of_isOpen isOpen_empty
      · change @IsOpen ℝ KTop (OptR.pt ⁻¹' {OptR.topPt}ᶜ)
        have : (OptR.pt ⁻¹' ({OptR.topPt}ᶜ : Set OptR)) = univ := by ext x; simp
        rw [this]
        exact isOpen_KTop_of_isOpen isOpen_univ
  | pt r₁ =>
    cases b with
    | topPt =>
      refine ⟨{OptR.topPt}ᶜ, {OptR.topPt}, ?_, ?_, by simp, rfl, disjoint_compl_left⟩
      · change @IsOpen ℝ KTop (OptR.pt ⁻¹' {OptR.topPt}ᶜ)
        have : (OptR.pt ⁻¹' ({OptR.topPt}ᶜ : Set OptR)) = univ := by ext x; simp
        rw [this]
        exact isOpen_KTop_of_isOpen isOpen_univ
      · change @IsOpen ℝ KTop (OptR.pt ⁻¹' {OptR.topPt})
        have : (OptR.pt ⁻¹' ({OptR.topPt} : Set OptR)) = ∅ := by ext x; simp
        rw [this]
        exact isOpen_KTop_of_isOpen isOpen_empty
    | pt r₂ =>
      have hrne : r₁ ≠ r₂ := fun h => hne (congrArg OptR.pt h)
      obtain ⟨U, V, hUo, hVo, h1U, h2V, hdisj⟩ := t2_separation hrne
      refine ⟨OptR.pt '' U, OptR.pt '' V, ?_, ?_, ⟨r₁, h1U, rfl⟩, ⟨r₂, h2V, rfl⟩, ?_⟩
      · change @IsOpen ℝ KTop (OptR.pt ⁻¹' (OptR.pt '' U))
        rw [Set.preimage_image_eq U optR_pt_injective]
        exact isOpen_KTop_of_isOpen hUo
      · change @IsOpen ℝ KTop (OptR.pt ⁻¹' (OptR.pt '' V))
        rw [Set.preimage_image_eq V optR_pt_injective]
        exact isOpen_KTop_of_isOpen hVo
      · rw [Set.disjoint_left]
        rintro _ ⟨x, hxU, rfl⟩ ⟨y, hyV, hyx⟩
        have hxy : y = x := OptR.pt.inj hyx
        exact Set.disjoint_left.mp hdisj hxU (hxy ▸ hyV)

private abbrev optOrder : PartialOrder OptR where
  le a b := a = b ∨ ∃ r ∈ KSet, a = OptR.pt r ∧ b = OptR.topPt
  lt a b := ∃ r ∈ KSet, a = OptR.pt r ∧ b = OptR.topPt
  le_refl _ := Or.inl rfl
  le_trans a b c h1 h2 := by
    rcases h1 with rfl | ⟨r, hr, rfl, rfl⟩
    · exact h2
    · rcases h2 with rfl | ⟨_, _, hcon, _⟩
      · exact Or.inr ⟨r, hr, rfl, rfl⟩
      · cases hcon
  le_antisymm a b h1 h2 := by
    rcases h1 with rfl | ⟨_, _, rfl, rfl⟩
    · rfl
    · rcases h2 with hcon | ⟨_, _, hcon, _⟩ <;> cases hcon
  lt_iff_le_not_ge a b := by
    constructor
    · rintro ⟨r, hr, rfl, rfl⟩
      refine ⟨Or.inr ⟨r, hr, rfl, rfl⟩, ?_⟩
      rintro (h | ⟨_, _, h, _⟩) <;> cases h
    · rintro ⟨rfl | ⟨r, hr, rfl, rfl⟩, hnot⟩
      · exact absurd (Or.inl rfl) hnot
      · exact ⟨r, hr, rfl, rfl⟩

private lemma not_sep_zero_KSet {U V : Set ℝ}
    (hU : @IsOpen ℝ KTop U) (hV : @IsOpen ℝ KTop V)
    (h0U : (0 : ℝ) ∈ U) (hKV : KSet ⊆ V) :
    ¬ Disjoint U V := by
  intro hdisj
  obtain ⟨V₁, W₁, hV₁, hW₁, rfl⟩ := hU
  obtain ⟨V₂, W₂, hV₂, hW₂, rfl⟩ := hV
  have h0VW : (0 : ℝ) ∈ V₁ ∪ W₁ := by
    rcases h0U with h | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr h
  obtain ⟨ε, hε, hball0⟩ := Metric.isOpen_iff.mp (hV₁.union hW₁) 0 h0VW
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
  let a : ℝ := (1 : ℝ) / ((n : ℝ) + 1)
  have haK : a ∈ KSet := ⟨n, rfl⟩
  have haV₂ : a ∈ V₂ := by
    rcases hKV haK with h | ⟨_, hnot⟩
    · exact h
    · exact absurd haK hnot
  have ha_ball0 : a ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_lt_iff₀ hn1]
    have h1 : 1 < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hn
    nlinarith
  obtain ⟨δ, hδ, hballa⟩ := Metric.isOpen_iff.mp (hV₂.inter Metric.isOpen_ball) a ⟨haV₂, ha_ball0⟩
  let r : ℝ := min δ (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)))
  have hr : 0 < r := lt_min hδ (by positivity)
  let z : ℝ := a + r / 2
  have hz_balla : z ∈ Metric.ball a δ := by
    rw [Metric.mem_ball, Real.dist_eq]
    have hsub : z - a = r / 2 := by dsimp only [z]; ring
    rw [hsub, abs_of_pos (half_pos hr)]
    have hrδ : r ≤ δ := min_le_left _ _
    linarith
  have hzV₂ : z ∈ V₂ := (hballa hz_balla).1
  have hz_ball0 : z ∈ Metric.ball (0 : ℝ) ε := (hballa hz_balla).2
  have hz_notK : z ∉ KSet := by
    rintro ⟨m, hm⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have ha_lt_z : a < z := by dsimp only [z]; linarith [half_pos hr]
    have hm_lt_n : m < n := by
      have hlt : (1 : ℝ) / ((n : ℝ) + 1) < (1 : ℝ) / ((m : ℝ) + 1) := by
        simpa [a, hm] using ha_lt_z
      rw [div_lt_div_iff₀ hn1 hm_pos] at hlt
      have hlt' : (m : ℝ) < (n : ℝ) := by linarith
      exact_mod_cast hlt'
    have hm_le : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hm_lt_n
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hdiff_ge : (1 : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) ≤
        (1 : ℝ) / ((m : ℝ) + 1) - (1 : ℝ) / ((n : ℝ) + 1) := by
      have h1 : (1 : ℝ) / (n : ℝ) ≤ (1 : ℝ) / ((m : ℝ) + 1) := by
        rw [div_le_div_iff₀ hn_pos hm_pos]
        linarith
      have h2 : (1 : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) ≤
          (1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n : ℝ) + 1) := by
        have hsub : (1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n : ℝ) + 1) =
            1 / ((n : ℝ) * ((n : ℝ) + 1)) := by
          field_simp
          ring
        rw [hsub, div_le_div_iff₀ (mul_pos hn1 hn2) (mul_pos hn_pos hn1)]
        nlinarith
      linarith
    have hdiff_lt : (1 : ℝ) / ((m : ℝ) + 1) - (1 : ℝ) / ((n : ℝ) + 1) <
        (1 : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
      have hm' : (1 : ℝ) / ((m : ℝ) + 1) = z := hm
      have heq : (1 : ℝ) / ((m : ℝ) + 1) - (1 : ℝ) / ((n : ℝ) + 1) = r / 2 := by
        rw [hm']; dsimp only [z, a]; ring
      have hrle : r ≤ (1 : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := min_le_right _ _
      linarith
    linarith
  have hzU : z ∈ V₁ ∪ (W₁ \ KSet) := by
    rcases hball0 hz_ball0 with hz1 | hz2
    · exact Or.inl hz1
    · exact Or.inr ⟨hz2, hz_notK⟩
  exact Set.disjoint_left.mp hdisj hzU (Or.inl hzV₂)

theorem part5 :
    ∃ (X : Type) (_ : PartialOrder X) (τ : TopologicalSpace X),
      @IsClosed (X × X) (@instTopologicalSpaceProd X X τ τ) {p : X × X | p.1 ≤ p.2} ∧
      ∃ x y : X, ¬ x ≤ y ∧
        ¬ ∃ U V : Set X, @IsOpen X τ U ∧ @IsOpen X τ V ∧
          Disjoint U V ∧ x ∈ U ∧ y ∈ V ∧ IsUpperSet U ∧ IsLowerSet V := by
  refine ⟨OptR, optOrder, OptKTop, ?_, OptR.pt 0, OptR.topPt, ?_, ?_⟩
  · let _ : TopologicalSpace OptR := OptKTop
    let _ : PartialOrder OptR := optOrder
    have _ : T2Space OptR := t2_OptKTop
    have hset : {p : OptR × OptR | p.1 ≤ p.2} =
        Set.diagonal OptR ∪ ((OptR.pt '' KSet) ×ˢ {OptR.topPt}) := by
      ext ⟨a, b⟩
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_diagonal_iff, Set.mem_prod,
        Set.mem_image, Set.mem_singleton_iff]
      constructor
      · rintro (h | ⟨r, hr, rfl, rfl⟩)
        · exact Or.inl h
        · exact Or.inr ⟨⟨r, hr, rfl⟩, rfl⟩
      · rintro (h | ⟨⟨r, hr, rfl⟩, rfl⟩)
        · exact Or.inl h
        · exact Or.inr ⟨r, hr, rfl, rfl⟩
    rw [hset]
    have hcl_diag : IsClosed (Set.diagonal OptR) := t2_iff_isClosed_diagonal.mp inferInstance
    have hcl_K : IsClosed (OptR.pt '' KSet) := by
      rw [← isOpen_compl_iff]
      change @IsOpen ℝ KTop (OptR.pt ⁻¹' (OptR.pt '' KSet)ᶜ)
      rw [Set.preimage_compl, Set.preimage_image_eq KSet optR_pt_injective]
      exact isOpen_KSet_compl_KTop
    have hcl_none : IsClosed ({OptR.topPt} : Set OptR) := by
      rw [← isOpen_compl_iff]
      change @IsOpen ℝ KTop (OptR.pt ⁻¹' ({OptR.topPt} : Set OptR)ᶜ)
      have : (OptR.pt ⁻¹' ({OptR.topPt} : Set OptR)ᶜ) = univ := by ext r; simp
      rw [this]
      exact isOpen_KTop_of_isOpen isOpen_univ
    exact hcl_diag.union (hcl_K.prod hcl_none)
  · rintro (h | ⟨r, ⟨n, hn⟩, h0, _⟩)
    · cases h
    · have hr0 : r = 0 := OptR.pt.inj h0.symm
      have hpos : (0 : ℝ) < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
      linarith
  · rintro ⟨U, V, hUo, hVo, hdisj, h0U, hnoneV, _, hVlow⟩
    let _ : PartialOrder OptR := optOrder
    have hKsub : KSet ⊆ OptR.pt ⁻¹' V := by
      intro r hr
      have hle : OptR.pt r ≤ OptR.topPt := Or.inr ⟨r, hr, rfl, rfl⟩
      exact hVlow hle hnoneV
    have hdisj' : Disjoint (OptR.pt ⁻¹' U) (OptR.pt ⁻¹' V) :=
      hdisj.preimage OptR.pt
    exact not_sep_zero_KSet hUo hVo h0U hKsub hdisj'

end CounterexampleQ2

end OMA.P304470_c2

theorem OMA.solution : type_of% @OMA.S_mo_304470_c2.main :=
  ⟨OMA.P304470_c2.part1, OMA.P304470_c2.part2, OMA.P304470_c2.part3,
    OMA.P304470_c2.part4, OMA.P304470_c2.part5⟩
