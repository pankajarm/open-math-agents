import OMAStatements.S_mo_345233
import Mathlib.Topology.Separation.Basic
import Mathlib.Tactic

namespace OMA.S_mo_345233

open unitInterval

/-! ### Section 1: T2 and Compactness for quotients collapsing 1 or 2 closed subsets -/

/-- Collapsing a closed subset `S` of a compact Hausdorff space `A` yields a `T2Space`. -/
private lemma t2Space_collapse_one {A : Type} [TopologicalSpace A] [CompactSpace A] [T2Space A]
    (s : Setoid A) (S : Set A) (hS : IsClosed S)
    (hr : ∀ a b : A, s.r a b ↔ a = b ∨ (a ∈ S ∧ b ∈ S)) :
    T2Space (Quotient s) := by
  classical
  constructor
  intro q₁ q₂ hne
  rcases Quotient.exists_rep q₁ with ⟨a₁, rfl⟩
  rcases Quotient.exists_rep q₂ with ⟨a₂, rfl⟩
  have hnotr : ¬ s.r a₁ a₂ := fun h => hne (Quotient.sound h)
  rw [hr] at hnotr
  -- Two closed sets: F₁ = if a₁ ∈ S then S else {a₁}, F₂ = if a₂ ∈ S then S else {a₂}
  let F₁ : Set A := if a₁ ∈ S then S else {a₁}
  let F₂ : Set A := if a₂ ∈ S then S else {a₂}
  have hF₁ : IsClosed F₁ := by dsimp [F₁]; split_ifs <;> [exact hS; exact isClosed_singleton]
  have hF₂ : IsClosed F₂ := by dsimp [F₂]; split_ifs <;> [exact hS; exact isClosed_singleton]
  have hdisj : Disjoint F₁ F₂ := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    dsimp [F₁, F₂] at hx1 hx2
    split_ifs at hx1 hx2 with h1 h2 h3
    · exact hnotr (Or.inr ⟨h1, h2⟩)
    · rw [Set.mem_singleton_iff] at hx2; subst hx2; exact hnotr (Or.inr ⟨h1, hx1⟩)
    · rw [Set.mem_singleton_iff] at hx1; subst hx1; exact hnotr (Or.inr ⟨hx2, h3⟩)
    · rw [Set.mem_singleton_iff] at hx1 hx2; subst hx1; exact hnotr (Or.inl hx2)
  -- Separate F₁ and F₂ by disjoint open sets, then ensure each is saturated!
  -- If a₁ ∉ S and a₂ ∉ S, separate {a₁} from S ∪ {a₂} and {a₂} from S ∪ {a₁} (or separate F₁ ∪ ...).
  -- Actually: if a₁ ∉ S, replace U₁ by U₁ \ S (still open since S is closed, still contains a₁, and saturated!).
  -- If a₁ ∈ S, then F₁ = S ⊆ U₁, so U₁ is ALREADY saturated!
  rcases normal_separation hF₁ hF₂ hdisj with ⟨V₁, V₂, hV₁, hV₂, hsub1, hsub2, hVdisj⟩
  let W₁ : Set A := if a₁ ∈ S then V₁ else V₁ \ S
  let W₂ : Set A := if a₂ ∈ S then V₂ else V₂ \ S
  have hW₁_open : IsOpen W₁ := by dsimp [W₁]; split_ifs <;> [exact hV₁; exact hV₁.sdiff hS]
  have hW₂_open : IsOpen W₂ := by dsimp [W₂]; split_ifs <;> [exact hV₂; exact hV₂.sdiff hS]
  have hW₁_sat : ∀ x y, s.r x y → (x ∈ W₁ ↔ y ∈ W₁) := by
    intro x y hxy
    rw [hr] at hxy
    rcases hxy with rfl | ⟨hxS, hyS⟩
    · rfl
    · dsimp [W₁]; split_ifs with h1
      · have hS1 : S ⊆ V₁ := by simpa [F₁, h1] using hsub1
        exact ⟨fun _ => hS1 hyS, fun _ => hS1 hxS⟩
      · exact ⟨fun h => absurd hxS h.2, fun h => absurd hyS h.2⟩
  have hW₂_sat : ∀ x y, s.r x y → (x ∈ W₂ ↔ y ∈ W₂) := by
    intro x y hxy
    rw [hr] at hxy
    rcases hxy with rfl | ⟨hxS, hyS⟩
    · rfl
    · dsimp [W₂]; split_ifs with h2
      · have hS2 : S ⊆ V₂ := by simpa [F₂, h2] using hsub2
        exact ⟨fun _ => hS2 hyS, fun _ => hS2 hxS⟩
      · exact ⟨fun h => absurd hxS h.2, fun h => absurd hyS h.2⟩
  let U₁ : Set (Quotient s) := { q | ∀ x, Quotient.mk s x = q → x ∈ W₁ }
  let U₂ : Set (Quotient s) := { q | ∀ x, Quotient.mk s x = q → x ∈ W₂ }
  have hpre1 : Quotient.mk s ⁻¹' U₁ = W₁ := by
    ext x; constructor
    · intro h; exact h x rfl
    · intro hx y hy; exact (hW₁_sat x y (Quotient.exact hy.symm)).mp hx
  have hpre2 : Quotient.mk s ⁻¹' U₂ = W₂ := by
    ext x; constructor
    · intro h; exact h x rfl
    · intro hx y hy; exact (hW₂_sat x y (Quotient.exact hy.symm)).mp hx
  refine ⟨U₁, U₂, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isOpen_coinduced]; change IsOpen (Quotient.mk s ⁻¹' U₁); rw [hpre1]; exact hW₁_open
  · rw [isOpen_coinduced]; change IsOpen (Quotient.mk s ⁻¹' U₂); rw [hpre2]; exact hW₂_open
  · intro x hx
    have h1 : a₁ ∈ W₁ := by
      dsimp [W₁]; split_ifs with ha1
      · exact hsub1 (by simp [F₁, ha1])
      · exact ⟨hsub1 (by simp [F₁, ha1]), ha1⟩
    exact (hW₁_sat a₁ x (Quotient.exact hx.symm)).mp h1
  · intro x hx
    have h2 : a₂ ∈ W₂ := by
      dsimp [W₂]; split_ifs with ha2
      · exact hsub2 (by simp [F₂, ha2])
      · exact ⟨hsub2 (by simp [F₂, ha2]), ha2⟩
    exact (hW₂_sat a₂ x (Quotient.exact hx.symm)).mp h2
  · rw [Set.disjoint_left]
    intro q hq1 hq2
    rcases Quotient.exists_rep q with ⟨x, rfl⟩
    have hx1 : x ∈ W₁ := hq1 x rfl
    have hx2 : x ∈ W₂ := hq2 x rfl
    have hV1 : x ∈ V₁ := by dsimp [W₁] at hx1; split_ifs at hx1 <;> [exact hx1; exact hx1.1]
    have hV2 : x ∈ V₂ := by dsimp [W₂] at hx2; split_ifs at hx2 <;> [exact hx2; exact hx2.1]
    exact Set.disjoint_left.mp hVdisj hV1 hV2

/-- Collapsing two disjoint closed subsets `S₀, S₁` of a compact Hausdorff space `A` yields a `T2Space`. -/
private lemma t2Space_collapse_two {A : Type} [TopologicalSpace A] [CompactSpace A] [T2Space A]
    (s : Setoid A) (S₀ S₁ : Set A) (hS₀ : IsClosed S₀) (hS₁ : IsClosed S₁) (hSdisj : Disjoint S₀ S₁)
    (hr : ∀ a b : A, s.r a b ↔ a = b ∨ (a ∈ S₀ ∧ b ∈ S₀) ∨ (a ∈ S₁ ∧ b ∈ S₁)) :
    T2Space (Quotient s) := by
  classical
  constructor
  intro q₁ q₂ hne
  rcases Quotient.exists_rep q₁ with ⟨a₁, rfl⟩
  rcases Quotient.exists_rep q₂ with ⟨a₂, rfl⟩
  have hnotr : ¬ s.r a₁ a₂ := fun h => hne (Quotient.sound h)
  rw [hr] at hnotr
  let F₁ : Set A := if a₁ ∈ S₀ then S₀ else if a₁ ∈ S₁ then S₁ else {a₁}
  let F₂ : Set A := if a₂ ∈ S₀ then S₀ else if a₂ ∈ S₁ then S₁ else {a₂}
  have hF₁ : IsClosed F₁ := by dsimp [F₁]; split_ifs <;> first | exact hS₀ | exact hS₁ | exact isClosed_singleton
  have hF₂ : IsClosed F₂ := by dsimp [F₂]; split_ifs <;> first | exact hS₀ | exact hS₁ | exact isClosed_singleton
  have hdisj : Disjoint F₁ F₂ := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    dsimp [F₁, F₂] at hx1 hx2
    split_ifs at hx1 hx2
    all_goals
      try (rw [Set.mem_singleton_iff] at hx1; subst hx1)
      try (rw [Set.mem_singleton_iff] at hx2; subst hx2)
      first
      | exact hnotr (Or.inl rfl)
      | exact hnotr (Or.inr (Or.inl ⟨‹_›, ‹_›⟩))
      | exact hnotr (Or.inr (Or.inr ⟨‹_›, ‹_›⟩))
      | exact Set.disjoint_left.mp hSdisj ‹_› ‹_›
  rcases normal_separation hF₁ hF₂ hdisj with ⟨V₁, V₂, hV₁, hV₂, hsub1, hsub2, hVdisj⟩
  let W₁ : Set A := if a₁ ∈ S₀ then V₁ \ S₁ else if a₁ ∈ S₁ then V₁ \ S₀ else (V₁ \ S₀) \ S₁
  let W₂ : Set A := if a₂ ∈ S₀ then V₂ \ S₁ else if a₂ ∈ S₁ then V₂ \ S₀ else (V₂ \ S₀) \ S₁
  have hW₁_open : IsOpen W₁ := by
    dsimp [W₁]; split_ifs
    · exact hV₁.sdiff hS₁
    · exact hV₁.sdiff hS₀
    · exact (hV₁.sdiff hS₀).sdiff hS₁
  have hW₂_open : IsOpen W₂ := by
    dsimp [W₂]; split_ifs
    · exact hV₂.sdiff hS₁
    · exact hV₂.sdiff hS₀
    · exact (hV₂.sdiff hS₀).sdiff hS₁
  have hW_sat : ∀ (a : A) (V : Set A) (hsub : (if a ∈ S₀ then S₀ else if a ∈ S₁ then S₁ else {a}) ⊆ V),
      let W := if a ∈ S₀ then V \ S₁ else if a ∈ S₁ then V \ S₀ else (V \ S₀) \ S₁
      ∀ x y, s.r x y → (x ∈ W ↔ y ∈ W) := by
    intro a V hsub W x y hxy
    rw [hr] at hxy
    rcases hxy with rfl | ⟨hx0, hy0⟩ | ⟨hx1, hy1⟩
    · rfl
    · dsimp [W]; split_ifs with ha0 ha1
      · have hS0 : S₀ ⊆ V := by simpa [ha0] using hsub
        exact ⟨fun _ => ⟨hS0 hy0, Set.disjoint_left.mp hSdisj hy0⟩,
               fun _ => ⟨hS0 hx0, Set.disjoint_left.mp hSdisj hx0⟩⟩
      · exact ⟨fun h => absurd hx0 h.2, fun h => absurd hy0 h.2⟩
      · exact ⟨fun h => absurd hx0 h.1.2, fun h => absurd hy0 h.1.2⟩
    · dsimp [W]; split_ifs with ha0 ha1
      · exact ⟨fun h => absurd hx1 h.2, fun h => absurd hy1 h.2⟩
      · have hS1 : S₁ ⊆ V := by simpa [ha0, ha1] using hsub
        exact ⟨fun _ => ⟨hS1 hy1, Set.disjoint_right.mp hSdisj hy1⟩,
               fun _ => ⟨hS1 hx1, Set.disjoint_right.mp hSdisj hx1⟩⟩
      · exact ⟨fun h => absurd hx1 h.2, fun h => absurd hy1 h.2⟩
  have hW₁_sat := hW_sat a₁ V₁ hsub1
  have hW₂_sat := hW_sat a₂ V₂ hsub2
  let U₁ : Set (Quotient s) := { q | ∀ x, Quotient.mk s x = q → x ∈ W₁ }
  let U₂ : Set (Quotient s) := { q | ∀ x, Quotient.mk s x = q → x ∈ W₂ }
  have hpre1 : Quotient.mk s ⁻¹' U₁ = W₁ := by
    ext x; constructor
    · intro h; exact h x rfl
    · intro hx y hy; exact (hW₁_sat x y (Quotient.exact hy.symm)).mp hx
  have hpre2 : Quotient.mk s ⁻¹' U₂ = W₂ := by
    ext x; constructor
    · intro h; exact h x rfl
    · intro hx y hy; exact (hW₂_sat x y (Quotient.exact hy.symm)).mp hx
  refine ⟨U₁, U₂, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isOpen_coinduced]; change IsOpen (Quotient.mk s ⁻¹' U₁); rw [hpre1]; exact hW₁_open
  · rw [isOpen_coinduced]; change IsOpen (Quotient.mk s ⁻¹' U₂); rw [hpre2]; exact hW₂_open
  · intro x hx
    have h1 : a₁ ∈ W₁ := by
      dsimp [W₁]; split_ifs with ha0 ha1
      · exact ⟨hsub1 (by simp [F₁, ha0]), Set.disjoint_left.mp hSdisj ha0⟩
      · exact ⟨hsub1 (by simp [F₁, ha0, ha1]), Set.disjoint_right.mp hSdisj ha1⟩
      · exact ⟨⟨hsub1 (by simp [F₁, ha0, ha1]), ha0⟩, ha1⟩
    exact (hW₁_sat a₁ x (Quotient.exact hx.symm)).mp h1
  · intro x hx
    have h2 : a₂ ∈ W₂ := by
      dsimp [W₂]; split_ifs with ha0 ha1
      · exact ⟨hsub2 (by simp [F₂, ha0]), Set.disjoint_left.mp hSdisj ha0⟩
      · exact ⟨hsub2 (by simp [F₂, ha0, ha1]), Set.disjoint_right.mp hSdisj ha1⟩
      · exact ⟨⟨hsub2 (by simp [F₂, ha0, ha1]), ha0⟩, ha1⟩
    exact (hW₂_sat a₂ x (Quotient.exact hx.symm)).mp h2
  · rw [Set.disjoint_left]
    intro q hq1 hq2
    rcases Quotient.exists_rep q with ⟨x, rfl⟩
    have hx1 : x ∈ W₁ := hq1 x rfl
    have hx2 : x ∈ W₂ := hq2 x rfl
    have hV1 : x ∈ V₁ := by dsimp [W₁] at hx1; split_ifs at hx1 <;> [exact hx1.1; exact hx1.1; exact hx1.1.1]
    have hV2 : x ∈ V₂ := by dsimp [W₂] at hx2; split_ifs at hx2 <;> [exact hx2.1; exact hx2.1; exact hx2.1.1]
    exact Set.disjoint_left.mp hVdisj hV1 hV2

/-! ### Section 2: Compactness and Hausdorffness of `Cone`, `Susp`, `JoinSpace`, `FatWedge`, `SmashProd`, `MappingCone` -/

private lemma compact_cone (Y : Type) [TopologicalSpace Y] [CompactSpace Y] : CompactSpace (Cone Y) :=
  Quotient.compactSpace

private lemma t2_cone (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] : T2Space (Cone Y) :=
  t2Space_collapse_one (coneSetoid Y) { p : Y × I | p.2 = 0 }
    (isClosed_eq continuous_snd continuous_const) (fun _ _ => Iff.rfl)

private lemma compact_susp (Y : Type) [TopologicalSpace Y] [CompactSpace Y] : CompactSpace (Susp Y) :=
  Quotient.compactSpace

private lemma t2_susp (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] : T2Space (Susp Y) :=
  t2Space_collapse_two (suspSetoid Y) { p : Y × I | p.2 = 0 } { p : Y × I | p.2 = 1 }
    (isClosed_eq continuous_snd continuous_const)
    (isClosed_eq continuous_snd continuous_const)
    (Set.disjoint_left.mpr fun _ h0 h1 => zero_ne_one (h0.symm.trans h1))
    (fun _ _ => Iff.rfl)

/-- Canonical quotient map `Cone Y → Susp Y`. -/
private def qCS (Y : Type) : Cone Y → Susp Y :=
  Quotient.lift (fun p => Quotient.mk (suspSetoid Y) p)
    (fun _ _ h => Quotient.sound (h.elim Or.inl (fun h0 => Or.inr (Or.inl h0))))

private lemma continuous_qCS (Y : Type) [TopologicalSpace Y] : Continuous (qCS Y) :=
  continuous_quot_lift _ continuous_quotient_mk'

private lemma qCS_eq_base_iff (Y : Type) [TopologicalSpace Y] (y₀ : Y) (z : Cone Y) :
    qCS Y z = (pointedSusp Y y₀).base ↔ ∃ y : Y, z = Quotient.mk (coneSetoid Y) (y, 1) := by
  rcases Quotient.exists_rep z with ⟨⟨y, t⟩, rfl⟩
  constructor
  · intro h
    have hrel := Quotient.exact h
    rcases hrel with heq | ⟨h0, h1⟩ | ⟨ht1, _⟩
    · injection heq with _ ht1; exact ⟨y, by rw [ht1]⟩
    · exact absurd h1 one_ne_zero
    · dsimp only at ht1; subst ht1; exact ⟨y, rfl⟩
  · rintro ⟨y', hy'⟩
    have hrel := Quotient.exact hy'
    rcases hrel with heq | ⟨h0, h1⟩
    · injection heq with _ ht1
      exact Quotient.sound (s := suspSetoid Y) (Or.inr (Or.inr ⟨ht1, rfl⟩))
    · exact absurd h1 one_ne_zero

private lemma compact_joinSpace (n : ℕ) (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] :
    CompactSpace (JoinSpace n Y) := by
  have : CompactSpace (Cone Y) := compact_cone Y
  have : T2Space (Susp Y) := t2_susp Y
  -- JoinSpace n Y is the closed set `⋃ i, { z | qCS Y (z i) = base }` (when Y is nonempty; if Y is empty, JoinSpace is empty)
  by_cases hY : Nonempty Y
  · rcases hY with ⟨y₀⟩
    have hcl : IsClosed { z : Fin n → Cone Y | ∃ i : Fin n, ∃ y : Y, z i = Quotient.mk (coneSetoid Y) (y, 1) } := by
      have heq : { z : Fin n → Cone Y | ∃ i : Fin n, ∃ y : Y, z i = Quotient.mk (coneSetoid Y) (y, 1) } =
          ⋃ i : Fin n, { z : Fin n → Cone Y | qCS Y (z i) = (pointedSusp Y y₀).base } := by
        ext z; simp only [Set.mem_setOf_eq, Set.mem_iUnion, ← qCS_eq_base_iff Y y₀]
      rw [heq]
      refine isClosed_iUnion_of_finite fun i => ?_
      exact isClosed_eq ((continuous_qCS Y).comp (continuous_apply i)) continuous_const
    exact isCompact_iff_compactSpace.mp hcl.isCompact
  · have : IsEmpty (JoinSpace n Y) := ⟨fun z => by rcases z.2 with ⟨_, y, _⟩; exact hY ⟨y⟩⟩
    infer_instance

private lemma compact_fatWedge (n : ℕ) (X : PointedSpace) [CompactSpace X.carrier] [T2Space X.carrier] :
    CompactSpace (FatWedge n X) := by
  have hcl : IsClosed { f : Fin n → X.carrier | ∃ i : Fin n, f i = X.base } := by
    have heq : { f : Fin n → X.carrier | ∃ i : Fin n, f i = X.base } =
        ⋃ i : Fin n, { f : Fin n → X.carrier | f i = X.base } := by
      ext f; simp
    rw [heq]
    exact isClosed_iUnion_of_finite fun i => isClosed_eq (continuous_apply i) continuous_const
  exact isCompact_iff_compactSpace.mp hcl.isCompact

private lemma t2_smashProd (n : ℕ) (X : PointedSpace) [CompactSpace X.carrier] [T2Space X.carrier] :
    T2Space (SmashProd n X) := by
  have hcl : IsClosed { f : Fin n → X.carrier | ∃ i : Fin n, f i = X.base } := by
    have heq : { f : Fin n → X.carrier | ∃ i : Fin n, f i = X.base } =
        ⋃ i : Fin n, { f : Fin n → X.carrier | f i = X.base } := by
      ext f; simp
    rw [heq]
    exact isClosed_iUnion_of_finite fun i => isClosed_eq (continuous_apply i) continuous_const
  exact t2Space_collapse_one (smashSetoid n X) { f : Fin n → X.carrier | ∃ i : Fin n, f i = X.base }
    hcl (fun _ _ => Iff.rfl)

/-! ### Section 3: Part 1 — Porter-Ganea-Whitehead suspension theorem -/

/-- Radial scaling `[(y, s)]_cone ↦ [(y, t * s)]_cone` on `Cone Y`. -/
private def scaleCone (Y : Type) (t : I) : Cone Y → Cone Y :=
  Quotient.lift (fun p : Y × I => Quotient.mk (coneSetoid Y) (p.1, t * p.2))
    (fun _ _ h => Quotient.sound (h.elim (fun heq => by rw [heq])
      (fun ⟨h0, h1⟩ => Or.inr ⟨by simp [h0], by simp [h1]⟩)))

/-- For any setoid `s` on `A` and locally compact space `K`, `Prod.map (Quotient.mk s) id`
    is a quotient map. -/
private lemma isQuotientMap_mk_prod_id {A K : Type} [TopologicalSpace A] [TopologicalSpace K]
    [LocallyCompactSpace K] (s : Setoid A) :
    Topology.IsQuotientMap (Prod.map (Quotient.mk s) (id : K → K)) := by
  refine ⟨⟨TopologicalSpace.ext_iff.mpr fun U => ?_⟩,
    fun ⟨q, k⟩ => by rcases Quotient.exists_rep q with ⟨a, rfl⟩; exact ⟨(a, k), rfl⟩⟩
  constructor
  · intro hU
    exact hU.preimage (continuous_quotient_mk'.prodMap continuous_id)
  · intro hpre
    rw [isOpen_iff_mem_nhds]
    rintro ⟨q, k⟩ hqk
    rcases Quotient.exists_rep q with ⟨a, rfl⟩
    have hak : (a, k) ∈ Prod.map (Quotient.mk s) id ⁻¹' U := hqk
    rcases isOpen_prod_iff.mp hpre a k hak with ⟨V, W, hV, hW, haV, hkW, hVW⟩
    rcases exists_compact_mem_nhds k with ⟨K', hK'_comp, hK'_nhds⟩
    -- Shrink K' inside W using `LocallyCompactSpace.local_compact_nhds`
    rcases local_compact_nhds (hW.mem_nhds hkW) with ⟨L, hL_nhds, hL_sub, hL_comp⟩
    let S : Set (Quotient s) := { q' | ∀ y ∈ L, (q', y) ∈ U }
    have hS_open : IsOpen S := by
      rw [isOpen_coinduced, isOpen_iff_mem_nhds]
      intro x hx
      have hsub : ({x} : Set A) ×ˢ L ⊆ Prod.map (Quotient.mk s) id ⁻¹' U := by
        rintro ⟨x', y⟩ ⟨hx', hy⟩
        rw [Set.mem_singleton_iff] at hx'; subst hx'
        exact hx y hy
      rcases generalized_tube_lemma isCompact_singleton hL_comp hpre hsub with
        ⟨O₁, O₂, hO₁, _, hxO₁, hLO₂, hOsub⟩
      refine Filter.mem_of_superset (hO₁.mem_nhds (hxO₁ rfl)) fun x' hx' y hy => ?_
      exact hOsub (show (x', y) ∈ O₁ ×ˢ O₂ from ⟨hx', hLO₂ hy⟩)
    have hqS : Quotient.mk s a ∈ S := fun y hy => hVW (show (a, y) ∈ V ×ˢ W from ⟨haV, hL_sub hy⟩)
    refine Filter.mem_of_superset (prod_mem_nhds (hS_open.mem_nhds hqS) hL_nhds) ?_
    rintro ⟨q', y⟩ ⟨hq', hy⟩
    exact hq' y hy

private lemma continuous_scaleCone (Y : Type) [TopologicalSpace Y] :
    Continuous (fun p : Cone Y × I => scaleCone Y p.2 p.1) := by
  have hq := isQuotientMap_mk_prod_id (K := I) (coneSetoid Y)
  exact hq.continuous_iff.mpr (continuous_quotient_mk'.comp
    ((continuous_fst.comp continuous_fst).prodMk (continuous_snd.mul (continuous_snd.comp continuous_fst))))

/-- Coordinate extraction `I`-component on `Cone Y` and `Susp Y`. -/
private def coneCoord (Y : Type) : Cone Y → I :=
  Quotient.lift (fun p : Y × I => p.2)
    (fun _ _ h => h.elim (fun heq => congrArg Prod.snd heq) (fun ⟨h0, h1⟩ => h0.trans h1.symm))

private def suspCoord (Y : Type) : Susp Y → I :=
  Quotient.lift (fun p : Y × I => p.2)
    (fun _ _ h => h.elim (fun heq => congrArg Prod.snd heq)
      (fun h' => h'.elim (fun ⟨h0, h1⟩ => h0.trans h1.symm) (fun ⟨h0, h1⟩ => h0.trans h1.symm)))

private lemma suspCoord_qCS (Y : Type) (z : Cone Y) : suspCoord Y (qCS Y z) = coneCoord Y z := by
  rcases Quotient.exists_rep z with ⟨⟨y, t⟩, rfl⟩; rfl

private lemma coneCoord_scaleCone (Y : Type) (t : I) (z : Cone Y) :
    coneCoord Y (scaleCone Y t z) = t * coneCoord Y z := by
  rcases Quotient.exists_rep z with ⟨⟨y, s⟩, rfl⟩; rfl

private lemma part1 (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (y₀ : Y) (n : ℕ) (hn : 1 ≤ n) :
    ∃ (μ : JoinSpace n Y → FatWedge n (pointedSusp Y y₀)) (c₀ : JoinSpace n Y)
      (Φ : MappingCone μ ≃ₜ (Fin n → (pointedSusp Y y₀).carrier))
      (Ψ : Susp (JoinSpace n Y) ≃ₜ SmashProd n (pointedSusp Y y₀)),
      Continuous μ ∧
      (∀ w : FatWedge n (pointedSusp Y y₀),
        Φ (mappingConeIncl μ w) = fatWedgeIncl n (pointedSusp Y y₀) w) ∧
      (∀ z : MappingCone μ,
        Ψ (mappingConeCollapse μ c₀ z) = smashQuot n (pointedSusp Y y₀) (Φ z)) := by
  have : CompactSpace (Cone Y) := compact_cone Y
  have : T2Space (Cone Y) := t2_cone Y
  have : CompactSpace (Susp Y) := compact_susp Y
  have : T2Space (Susp Y) := t2_susp Y
  have : CompactSpace (pointedSusp Y y₀).carrier := compact_susp Y
  have : T2Space (pointedSusp Y y₀).carrier := t2_susp Y
  have : CompactSpace (JoinSpace n Y) := compact_joinSpace n Y
  have : CompactSpace (FatWedge n (pointedSusp Y y₀)) := compact_fatWedge n (pointedSusp Y y₀)
  let X := pointedSusp Y y₀
  let μ : JoinSpace n Y → FatWedge n X := fun z =>
    ⟨fun i => qCS Y (z.val i), by
      rcases z.2 with ⟨i, y, hi⟩
      exact ⟨i, (qCS_eq_base_iff Y y₀ (z.val i)).mpr ⟨y, hi⟩⟩⟩
  have : CompactSpace (MappingCone μ) := Quotient.compactSpace
  have hμ_cont : Continuous μ :=
    Continuous.subtype_mk (continuous_pi fun i => (continuous_qCS Y).comp ((continuous_apply i).comp continuous_subtype_val)) _
  let c₀ : JoinSpace n Y := ⟨fun _ => Quotient.mk (coneSetoid Y) (y₀, 1), ⟨⟨0, by omega⟩, y₀, rfl⟩⟩
  -- Define Φ_fun : MappingCone μ → (Fin n → Susp Y)
  let Φ_raw : (JoinSpace n Y × I) ⊕ FatWedge n X → (Fin n → Susp Y)
    | Sum.inl (z, t) => fun i => qCS Y (scaleCone Y t (z.val i))
    | Sum.inr w => w.val
  have hΦ_wd : ∀ a b, (mappingConeSetoid μ).r a b → Φ_raw a = Φ_raw b := by
    intro a b h
    rcases h with rfl | ⟨c₁, c₂, rfl, rfl⟩ | ⟨c₁, c₂, rfl, rfl, hμeq⟩ | ⟨c, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
    · rfl
    · funext i
      rcases Quotient.exists_rep (c₁.val i) with ⟨⟨y₁, s₁⟩, h₁⟩
      rcases Quotient.exists_rep (c₂.val i) with ⟨⟨y₂, s₂⟩, h₂⟩
      simp only [Φ_raw, ← h₁, ← h₂, scaleCone, qCS, zero_mul]
      exact Quotient.sound (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · funext i
      have h1 : ∀ z : JoinSpace n Y, qCS Y (scaleCone Y 1 (z.val i)) = (μ z).val i := by
        intro z
        rcases Quotient.exists_rep (z.val i) with ⟨⟨y, s⟩, hz⟩
        simp only [← hz, scaleCone, qCS, μ, one_mul]; rfl
      simp only [Φ_raw, h1, hμeq]; rfl
    · funext i
      rcases Quotient.exists_rep (c.val i) with ⟨⟨y, s⟩, hc⟩
      simp only [Φ_raw, ← hc, scaleCone, qCS, μ, one_mul]; rfl
    · funext i
      rcases Quotient.exists_rep (c.val i) with ⟨⟨y, s⟩, hc⟩
      simp only [Φ_raw, ← hc, scaleCone, qCS, μ, one_mul]; rfl
  let Φ_fun : MappingCone μ → (Fin n → Susp Y) := Quotient.lift Φ_raw hΦ_wd
  have hΦ_cont : Continuous Φ_fun := by
    apply continuous_quot_lift
    refine continuous_sum_dom.mpr ⟨?_, ?_⟩
    · refine continuous_pi fun i => (continuous_qCS Y).comp ?_
      exact (continuous_scaleCone Y).comp (f := fun p : JoinSpace n Y × I => (p.1.val i, p.2))
        (((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)
    · exact continuous_subtype_val
  -- Helper: max coordinate of `x : Fin n → Susp Y`
  have hΦ_bij : Function.Bijective Φ_fun := by
    constructor
    · -- Injectivity of Φ_fun
      intro q₁ q₂ hq
      rcases Quotient.exists_rep q₁ with ⟨a₁, rfl⟩
      rcases Quotient.exists_rep q₂ with ⟨a₂, rfl⟩
      have hraw : Φ_raw a₁ = Φ_raw a₂ := hq
      cases a₁ with
      | inr w₁ =>
        cases a₂ with
        | inr w₂ =>
          have : w₁ = w₂ := Subtype.ext hraw
          rw [this]
        | inl p₂ =>
          rcases p₂ with ⟨z₂, t₂⟩
          have ht₂ : t₂ = 1 := by
            rcases w₁.2 with ⟨i, hi⟩
            have hci := congrArg (suspCoord Y) (congrFun hraw i)
            simp only [Φ_raw, hi, suspCoord_qCS, coneCoord_scaleCone] at hci
            have hbase : suspCoord Y X.base = 1 := rfl
            rw [hbase] at hci
            have hle1 : (t₂ : ℝ) ≤ 1 := t₂.2.2
            have hle2 : (coneCoord Y (z₂.val i) : ℝ) ≤ 1 := (coneCoord Y (z₂.val i)).2.2
            have hge0 : (0 : ℝ) ≤ (t₂ : ℝ) := t₂.2.1
            have hge0' : (0 : ℝ) ≤ (coneCoord Y (z₂.val i) : ℝ) := (coneCoord Y (z₂.val i)).2.1
            have hmul : (t₂ : ℝ) * (coneCoord Y (z₂.val i) : ℝ) = 1 := congrArg Subtype.val hci.symm
            exact Subtype.ext (show (t₂ : ℝ) = 1 by nlinarith)
          subst ht₂
          have hw : w₁ = μ z₂ := by
            apply Subtype.ext; funext i
            have := congrFun hraw i
            rcases Quotient.exists_rep (z₂.val i) with ⟨⟨y, s⟩, hz⟩
            simp only [Φ_raw, ← hz, scaleCone, qCS, μ, Quotient.lift_mk, one_mul] at this ⊢
            exact this
          subst hw
          exact Quotient.sound (Or.inr (Or.inr (Or.inr (Or.inr ⟨z₂, rfl, rfl⟩))))
      | inl p₁ =>
        rcases p₁ with ⟨z₁, t₁⟩
        cases a₂ with
        | inr w₂ =>
          have ht₁ : t₁ = 1 := by
            rcases w₂.2 with ⟨i, hi⟩
            have hci := congrArg (suspCoord Y) (congrFun hraw i)
            simp only [Φ_raw, hi, suspCoord_qCS, coneCoord_scaleCone] at hci
            have hbase : suspCoord Y X.base = 1 := rfl
            rw [hbase] at hci
            have hle1 : (t₁ : ℝ) ≤ 1 := t₁.2.2
            have hle2 : (coneCoord Y (z₁.val i) : ℝ) ≤ 1 := (coneCoord Y (z₁.val i)).2.2
            have hge0 : (0 : ℝ) ≤ (t₁ : ℝ) := t₁.2.1
            have hge0' : (0 : ℝ) ≤ (coneCoord Y (z₁.val i) : ℝ) := (coneCoord Y (z₁.val i)).2.1
            have hmul : (t₁ : ℝ) * (coneCoord Y (z₁.val i) : ℝ) = 1 := congrArg Subtype.val hci
            exact Subtype.ext (show (t₁ : ℝ) = 1 by nlinarith)
          subst ht₁
          have hw : w₂ = μ z₁ := by
            apply Subtype.ext; funext i
            have := congrFun hraw i
            rcases Quotient.exists_rep (z₁.val i) with ⟨⟨y, s⟩, hz⟩
            simp only [Φ_raw, ← hz, scaleCone, qCS, μ, Quotient.lift_mk, one_mul] at this ⊢
            exact this.symm
          subst hw
          exact Quotient.sound (Or.inr (Or.inr (Or.inr (Or.inl ⟨z₁, rfl, rfl⟩))))
        | inl p₂ =>
          rcases p₂ with ⟨z₂, t₂⟩
          -- First show t₁ = t₂ (because both equal max_i suspCoord (Φ_raw ... i))
          have ht_eq : t₁ = t₂ := by
            rcases z₁.2 with ⟨i₁, y₁, hi₁⟩
            rcases z₂.2 with ⟨i₂, y₂, hi₂⟩
            have h1 := congrArg (suspCoord Y) (congrFun hraw i₁)
            have h2 := congrArg (suspCoord Y) (congrFun hraw i₂)
            simp only [Φ_raw, suspCoord_qCS, coneCoord_scaleCone] at h1 h2
            rw [hi₁] at h1; rw [hi₂] at h2
            have hc1 : coneCoord Y (Quotient.mk (coneSetoid Y) (y₁, 1)) = 1 := rfl
            have hc2 : coneCoord Y (Quotient.mk (coneSetoid Y) (y₂, 1)) = 1 := rfl
            rw [hc1, mul_one] at h1
            rw [hc2, mul_one] at h2
            have hle1 : (t₁ : ℝ) ≤ (t₂ : ℝ) := by
              have hle : (coneCoord Y (z₂.val i₁) : ℝ) ≤ 1 := (coneCoord Y (z₂.val i₁)).2.2
              have hge : (0 : ℝ) ≤ (t₂ : ℝ) := t₂.2.1
              have heq1 : (t₁ : ℝ) = (t₂ : ℝ) * (coneCoord Y (z₂.val i₁) : ℝ) := congrArg Subtype.val h1
              nlinarith
            have hle2 : (t₂ : ℝ) ≤ (t₁ : ℝ) := by
              have hle : (coneCoord Y (z₁.val i₂) : ℝ) ≤ 1 := (coneCoord Y (z₁.val i₂)).2.2
              have hge : (0 : ℝ) ≤ (t₁ : ℝ) := t₁.2.1
              have heq2 : (t₁ : ℝ) * (coneCoord Y (z₁.val i₂) : ℝ) = (t₂ : ℝ) := congrArg Subtype.val h2
              nlinarith
            exact Subtype.ext (le_antisymm hle1 hle2)
          subst ht_eq
          by_cases ht0 : t₁ = 0
          · subst ht0
            exact Quotient.sound (Or.inr (Or.inl ⟨z₁, z₂, rfl, rfl⟩))
          · by_cases ht1 : t₁ = 1
            · subst ht1
              have hμeq : μ z₁ = μ z₂ := by
                apply Subtype.ext; funext i
                have := congrFun hraw i
                rcases Quotient.exists_rep (z₁.val i) with ⟨⟨y₁, s₁⟩, hz₁⟩
                rcases Quotient.exists_rep (z₂.val i) with ⟨⟨y₂, s₂⟩, hz₂⟩
                simp only [Φ_raw, ← hz₁, ← hz₂, scaleCone, qCS, μ, Quotient.lift_mk, one_mul] at this ⊢
                exact this
              exact Quotient.sound (Or.inr (Or.inr (Or.inl ⟨z₁, z₂, rfl, rfl, hμeq⟩)))
            · -- 0 < t₁ < 1: z₁ = z₂!
              have ht_pos : (0 : ℝ) < (t₁ : ℝ) := lt_of_le_of_ne t₁.2.1 (fun h => ht0 (Subtype.ext h.symm))
              have ht_lt1 : (t₁ : ℝ) < 1 := lt_of_le_of_ne t₁.2.2 (fun h => ht1 (Subtype.ext h))
              have hz_eq : z₁ = z₂ := by
                apply Subtype.ext; funext i
                have hi := congrFun hraw i
                simp only [Φ_raw] at hi
                rcases Quotient.exists_rep (z₁.val i) with ⟨⟨y₁, s₁⟩, hz₁⟩
                rcases Quotient.exists_rep (z₂.val i) with ⟨⟨y₂, s₂⟩, hz₂⟩
                rw [← hz₁, ← hz₂] at hi ⊢
                simp only [scaleCone, qCS] at hi
                have hrel := Quotient.exact hi
                rcases hrel with heq | ⟨h0₁, h0₂⟩ | ⟨h1₁, _⟩
                · injection heq with hy hs
                  dsimp only at hy hs
                  have hs' : (t₁ : ℝ) * (s₁ : ℝ) = (t₁ : ℝ) * (s₂ : ℝ) := congrArg Subtype.val hs
                  have hs_eq : s₁ = s₂ := Subtype.ext (mul_left_cancel₀ (ne_of_gt ht_pos) hs')
                  subst hy; subst hs_eq; rfl
                · have hs1 : (s₁ : ℝ) = 0 := (mul_eq_zero.mp (congrArg Subtype.val h0₁)).resolve_left (ne_of_gt ht_pos)
                  have hs2 : (s₂ : ℝ) = 0 := (mul_eq_zero.mp (congrArg Subtype.val h0₂)).resolve_left (ne_of_gt ht_pos)
                  exact Quotient.sound (Or.inr ⟨Subtype.ext hs1, Subtype.ext hs2⟩)
                · have hmul : (t₁ : ℝ) * (s₁ : ℝ) = 1 := congrArg Subtype.val h1₁
                  have hle : (s₁ : ℝ) ≤ 1 := s₁.2.2
                  nlinarith
              rw [hz_eq]
    · -- Surjectivity of Φ_fun
      intro x
      by_cases hfw : ∃ i : Fin n, x i = X.base
      · exact ⟨Quotient.mk _ (Sum.inr ⟨x, hfw⟩), rfl⟩
      · -- No coordinate is base, so all `suspCoord (x i) < 1`
        have hlt1 : ∀ i : Fin n, (suspCoord Y (x i) : ℝ) < 1 := by
          intro i
          refine lt_of_le_of_ne (suspCoord Y (x i)).2.2 fun heq => hfw ⟨i, ?_⟩
          rcases Quotient.exists_rep (x i) with ⟨⟨y, s⟩, hx⟩
          rw [← hx] at heq ⊢
          exact Quotient.sound (Or.inr (Or.inr ⟨Subtype.ext heq, rfl⟩))
        -- Take t = max_i suspCoord Y (x i)
        have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        rcases Finset.exists_max_image Finset.univ (fun i : Fin n => (suspCoord Y (x i) : ℝ)) hne with ⟨i₀, _, hi₀⟩
        let t : I := suspCoord Y (x i₀)
        by_cases ht0 : (t : ℝ) = 0
        · refine ⟨Quotient.mk _ (Sum.inl (c₀, 0)), ?_⟩
          funext i
          have hsi0 : (suspCoord Y (x i) : ℝ) = 0 :=
            le_antisymm (le_trans (hi₀ i (Finset.mem_univ i)) (le_of_eq ht0)) (suspCoord Y (x i)).2.1
          rcases Quotient.exists_rep (x i) with ⟨⟨y, s⟩, hx⟩
          rw [← hx] at hsi0 ⊢
          simp only [Φ_fun, Quotient.lift_mk, Φ_raw, c₀, scaleCone, qCS, zero_mul]
          exact Quotient.sound (Or.inr (Or.inl ⟨by simp, Subtype.ext hsi0⟩))
        · have ht_pos : (0 : ℝ) < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
          -- For each i, choose rep (y_i, s_i) of x i, and define z i = [(y_i, s_i / t)]_cone
          have hrep : ∀ i : Fin n, ∃ p : Y × I, Quotient.mk (suspSetoid Y) p = x i :=
            fun i => Quotient.exists_rep (x i)
          choose p hp using hrep
          have hdiv_mem : ∀ i : Fin n, ((p i).2 : ℝ) / (t : ℝ) ∈ I := by
            intro i
            have hle : ((p i).2 : ℝ) ≤ (t : ℝ) := by
              have hsc : suspCoord Y (x i) = (p i).2 := by rw [← hp i]; rfl
              rw [← hsc]; exact hi₀ i (Finset.mem_univ i)
            exact ⟨div_nonneg (p i).2.2.1 (le_of_lt ht_pos), (div_le_one ht_pos).mpr hle⟩
          let z : JoinSpace n Y :=
            ⟨fun i => Quotient.mk (coneSetoid Y) ((p i).1, ⟨((p i).2 : ℝ) / (t : ℝ), hdiv_mem i⟩),
             ⟨i₀, (p i₀).1, by
               dsimp only; congr 1; congr 1; apply Subtype.ext
               have hsc : suspCoord Y (x i₀) = (p i₀).2 := by rw [← hp i₀]; rfl
               change ((p i₀).2 : ℝ) / (t : ℝ) = 1
               rw [← hsc]; exact div_self (ne_of_gt ht_pos)⟩⟩
          refine ⟨Quotient.mk _ (Sum.inl (z, t)), ?_⟩
          funext i
          rw [← hp i]
          change Quotient.mk (suspSetoid Y) ((p i).1, t * ⟨((p i).2 : ℝ) / (t : ℝ), hdiv_mem i⟩) =
            Quotient.mk (suspSetoid Y) (p i)
          congr 1
          refine Prod.ext rfl (Subtype.ext ?_)
          change (t : ℝ) * (((p i).2 : ℝ) / (t : ℝ)) = ((p i).2 : ℝ)
          exact mul_div_cancel₀ _ (ne_of_gt ht_pos)
  -- Φ is a homeomorphism (compact → T2)!
  have : T2Space X.carrier := t2_susp Y
  have : CompactSpace X.carrier := compact_susp Y
  let Φ : MappingCone μ ≃ₜ (Fin n → X.carrier) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective (Φ_fun : MappingCone μ → (Fin n → X.carrier)) hΦ_bij) hΦ_cont
  -- Now construct Ψ : Susp (JoinSpace n Y) ≃ₜ SmashProd n X
  have : CompactSpace (Susp (JoinSpace n Y)) := compact_susp (JoinSpace n Y)
  have : T2Space (SmashProd n X) := t2_smashProd n X
  let Ψ_raw : JoinSpace n Y × I → SmashProd n X := fun p =>
    smashQuot n X (Φ (Quotient.mk (mappingConeSetoid μ) (Sum.inl p)))
  have hΨ_wd : ∀ p₁ p₂, (suspSetoid (JoinSpace n Y)).r p₁ p₂ → Ψ_raw p₁ = Ψ_raw p₂ := by
    intro p₁ p₂ h
    rcases h with rfl | ⟨h0₁, h0₂⟩ | ⟨h1₁, h1₂⟩
    · rfl
    · rcases p₁ with ⟨z₁, t₁⟩; rcases p₂ with ⟨z₂, t₂⟩
      dsimp at h0₁ h0₂; subst h0₁; subst h0₂
      simp only [Ψ_raw]
      congr 1; congr 1
      exact Quotient.sound (Or.inr (Or.inl ⟨z₁, z₂, rfl, rfl⟩))
    · rcases p₁ with ⟨z₁, t₁⟩; rcases p₂ with ⟨z₂, t₂⟩
      dsimp at h1₁ h1₂; subst h1₁; subst h1₂
      simp only [Ψ_raw, smashQuot]
      have hfw : ∀ z : JoinSpace n Y, ∃ i, Φ (Quotient.mk (mappingConeSetoid μ) (Sum.inl (z, 1))) i = X.base := by
        intro z
        have heq : Quotient.mk (mappingConeSetoid μ) (Sum.inl (z, 1)) = mappingConeIncl μ (μ z) :=
          Quotient.sound (Or.inr (Or.inr (Or.inr (Or.inl ⟨z, rfl, rfl⟩))))
        rw [heq]
        exact (μ z).2
      exact Quotient.sound (Or.inr ⟨hfw z₁, hfw z₂⟩)
  let Ψ_fun : Susp (JoinSpace n Y) → SmashProd n X := Quotient.lift Ψ_raw hΨ_wd
  have hΨ_cont : Continuous Ψ_fun :=
    continuous_quot_lift _
      (continuous_quotient_mk'.comp (Φ.continuous.comp (continuous_quotient_mk'.comp continuous_inl)))
  have hΨ_comm : ∀ z : MappingCone μ, Ψ_fun (mappingConeCollapse μ c₀ z) = smashQuot n X (Φ z) := by
    intro z
    rcases Quotient.exists_rep z with ⟨s, rfl⟩
    cases s with
    | inl p => rfl
    | inr w =>
      change smashQuot n X (Φ (Quotient.mk (mappingConeSetoid μ) (Sum.inl (c₀, 1)))) =
        smashQuot n X (Φ (mappingConeIncl μ w))
      have heq : Quotient.mk (mappingConeSetoid μ) (Sum.inl (c₀, 1)) = mappingConeIncl μ (μ c₀) :=
        Quotient.sound (Or.inr (Or.inr (Or.inr (Or.inl ⟨c₀, rfl, rfl⟩))))
      rw [heq]
      exact Quotient.sound (Or.inr ⟨(μ c₀).2, w.2⟩)
  have hΨ_bij : Function.Bijective Ψ_fun := by
    constructor
    · intro q₁ q₂ hq
      rcases Quotient.exists_rep q₁ with ⟨⟨z₁, t₁⟩, rfl⟩
      rcases Quotient.exists_rep q₂ with ⟨⟨z₂, t₂⟩, rfl⟩
      have hrel := Quotient.exact hq
      rcases hrel with heq | ⟨hfw₁, hfw₂⟩
      · have hmc := Φ.injective heq
        have hrel' := Quotient.exact hmc
        rcases hrel' with h' | ⟨_, _, h1, h2⟩ | ⟨_, _, h1, h2, _⟩ | ⟨_, _, h2⟩ | ⟨_, h1, _⟩
        · injection h' with hp; rw [hp]
        · injection h1 with h1'; injection h2 with h2'
          exact Quotient.sound (Or.inr (Or.inl ⟨congrArg Prod.snd h1', congrArg Prod.snd h2'⟩))
        · injection h1 with h1'; injection h2 with h2'
          exact Quotient.sound (Or.inr (Or.inr ⟨congrArg Prod.snd h1', congrArg Prod.snd h2'⟩))
        · cases h2
        · cases h1
      · -- Both images lie in FatWedge n X, so both t₁ = 1 and t₂ = 1!
        have ht_eq1 : ∀ (z : JoinSpace n Y) (t : I),
            (∃ i, Φ (Quotient.mk (mappingConeSetoid μ) (Sum.inl (z, t))) i = X.base) → t = 1 := by
          intro z t ⟨i, hi⟩
          have hci := congrArg (suspCoord Y) hi
          change suspCoord Y (qCS Y (scaleCone Y t (z.val i))) = suspCoord Y X.base at hci
          rw [suspCoord_qCS, coneCoord_scaleCone] at hci
          have hmul : (t : ℝ) * (coneCoord Y (z.val i) : ℝ) = 1 := congrArg Subtype.val hci
          have h1 := t.2.2; have h2 := (coneCoord Y (z.val i)).2.2
          have h3 := t.2.1; have h4 := (coneCoord Y (z.val i)).2.1
          exact Subtype.ext (show (t : ℝ) = 1 by nlinarith)
        exact Quotient.sound (Or.inr (Or.inr ⟨ht_eq1 z₁ t₁ hfw₁, ht_eq1 z₂ t₂ hfw₂⟩))
    · intro q
      rcases Quotient.exists_rep q with ⟨x, rfl⟩
      exact ⟨mappingConeCollapse μ c₀ (Φ.symm x), by rw [hΨ_comm, Φ.apply_symm_apply]; rfl⟩
  let Ψ : Susp (JoinSpace n Y) ≃ₜ SmashProd n X :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Ψ_fun hΨ_bij) hΨ_cont
  exact ⟨μ, c₀, Φ, Ψ, hμ_cont, fun _ => rfl, hΨ_comm⟩

/-! ### Section 4: Part 2 — Lusternik-Schnirelmann category ≤ 1 for `Susp C` -/

private lemma part2 (C : Type) [TopologicalSpace C] (hC : Nonempty C) :
    HasLSCatLeOne (Susp C) := by
  rcases hC with ⟨c₀⟩
  let U₀ : Set (Susp C) := { z | (suspCoord C z : ℝ) < 3 / 4 }
  let U₁ : Set (Susp C) := { z | (1 / 4 : ℝ) < (suspCoord C z : ℝ) }
  have hcoord_cont : Continuous (suspCoord C) :=
    continuous_quot_lift _ continuous_snd
  have hU₀ : IsOpen U₀ := isOpen_lt (continuous_subtype_val.comp hcoord_cont) continuous_const
  have hU₁ : IsOpen U₁ := isOpen_lt continuous_const (continuous_subtype_val.comp hcoord_cont)
  have hcov : ∀ z : Susp C, z ∈ U₀ ∨ z ∈ U₁ := by
    intro z; dsimp [U₀, U₁]; by_cases h : (suspCoord C z : ℝ) < 3 / 4 <;> [exact Or.inl h; exact Or.inr (by linarith)]
  -- Define global homotopies on `Susp C × I` using clamped piecewise-linear maps φ₀, φ₁ on `I × I`
  let φ₀ (t s : I) : I :=
    ⟨min 1 ((1 - (s : ℝ)) * (t : ℝ) + (s : ℝ) * (4 * max 0 ((t : ℝ) - 3 / 4))),
      ⟨le_min (by norm_num) (add_nonneg (mul_nonneg (sub_nonneg.mpr s.2.2) t.2.1)
        (mul_nonneg s.2.1 (mul_nonneg (by norm_num) (le_max_left _ _)))), min_le_left _ _⟩⟩
  let φ₁ (t s : I) : I :=
    ⟨max 0 ((1 - (s : ℝ)) * (t : ℝ) + (s : ℝ) * (1 - 4 * max 0 (1 / 4 - (t : ℝ)))),
      ⟨le_max_left _ _, max_le (by norm_num) (by
        have ht1 := t.2.2; have hs0 := s.2.1; have hs1 := s.2.2
        have hmax : (0 : ℝ) ≤ max 0 (1 / 4 - (t : ℝ)) := le_max_left _ _
        nlinarith)⟩⟩
  have hφ₀_cont : Continuous (fun p : I × I => φ₀ p.1 p.2) := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_const.min
      (((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
          (continuous_subtype_val.comp continuous_fst)).add
        ((continuous_subtype_val.comp continuous_snd).mul
          (continuous_const.mul (continuous_const.max
            ((continuous_subtype_val.comp continuous_fst).sub continuous_const)))))
  have hφ₁_cont : Continuous (fun p : I × I => φ₁ p.1 p.2) := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_const.max
      (((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
          (continuous_subtype_val.comp continuous_fst)).add
        ((continuous_subtype_val.comp continuous_snd).mul
          (continuous_const.sub (continuous_const.mul (continuous_const.max
            (continuous_const.sub (continuous_subtype_val.comp continuous_fst)))))))
  have hφ₀_0 : ∀ s : I, φ₀ 0 s = 0 := fun s => Subtype.ext (by
    dsimp [φ₀]; rw [max_eq_left (by norm_num : (0 : ℝ) - 3 / 4 ≤ 0)]; simp)
  have hφ₀_1 : ∀ s : I, φ₀ 1 s = 1 := fun s => Subtype.ext (by
    dsimp [φ₀]; rw [max_eq_right (by norm_num : (0 : ℝ) ≤ 1 - 3 / 4)]
    have : (1 - (s : ℝ)) * 1 + (s : ℝ) * (4 * (1 - 3 / 4)) = 1 := by ring
    rw [this, min_self])
  have hφ₁_0 : ∀ s : I, φ₁ 0 s = 0 := fun s => Subtype.ext (by
    dsimp [φ₁]; rw [max_eq_right (by norm_num : (0 : ℝ) ≤ 1 / 4 - 0)]
    have : (1 - (s : ℝ)) * 0 + (s : ℝ) * (1 - 4 * (1 / 4 - 0)) = 0 := by ring
    rw [this, max_self])
  have hφ₁_1 : ∀ s : I, φ₁ 1 s = 1 := fun s => Subtype.ext (by
    dsimp [φ₁]; rw [max_eq_left (by norm_num : (1 / 4 : ℝ) - 1 ≤ 0)]
    have : (1 - (s : ℝ)) * 1 + (s : ℝ) * (1 - 4 * 0) = 1 := by ring
    rw [this, max_eq_right (by norm_num)])
  let G₀ (p : Susp C × I) : Susp C :=
    Quotient.lift (fun q : C × I => Quotient.mk (suspSetoid C) (q.1, φ₀ q.2 p.2))
      (fun q₁ q₂ h => Quotient.sound (by
        rcases h with rfl | ⟨h0₁, h0₂⟩ | ⟨h1₁, h1₂⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨by rw [h0₁, hφ₀_0], by rw [h0₂, hφ₀_0]⟩)
        · exact Or.inr (Or.inr ⟨by rw [h1₁, hφ₀_1], by rw [h1₂, hφ₀_1]⟩))) p.1
  let G₁ (p : Susp C × I) : Susp C :=
    Quotient.lift (fun q : C × I => Quotient.mk (suspSetoid C) (q.1, φ₁ q.2 p.2))
      (fun q₁ q₂ h => Quotient.sound (by
        rcases h with rfl | ⟨h0₁, h0₂⟩ | ⟨h1₁, h1₂⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨by rw [h0₁, hφ₁_0], by rw [h0₂, hφ₁_0]⟩)
        · exact Or.inr (Or.inr ⟨by rw [h1₁, hφ₁_1], by rw [h1₂, hφ₁_1]⟩))) p.1
  have hq := isQuotientMap_mk_prod_id (K := I) (suspSetoid C)
  have hG₀_cont : Continuous G₀ :=
    hq.continuous_iff.mpr (continuous_quotient_mk'.comp
      ((continuous_fst.comp continuous_fst).prodMk
        (hφ₀_cont.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))
  have hG₁_cont : Continuous G₁ :=
    hq.continuous_iff.mpr (continuous_quotient_mk'.comp
      ((continuous_fst.comp continuous_fst).prodMk
        (hφ₁_cont.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))
  refine ⟨U₀, U₁, hU₀, hU₁, hcov, ?_, ?_⟩
  · refine ⟨Quotient.mk (suspSetoid C) (c₀, 0), fun p => G₀ (p.1.val, p.2),
      hG₀_cont.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd), ?_, ?_⟩
    · intro u
      rcases Quotient.exists_rep u.val with ⟨⟨c, t⟩, hu⟩
      dsimp only
      rw [← hu]
      change Quotient.mk (suspSetoid C) (c, φ₀ t 0) = Quotient.mk (suspSetoid C) (c, t)
      congr 1; congr 1; apply Subtype.ext
      dsimp [φ₀]; simp [t.2.2]
    · intro u
      have hu_lt : (suspCoord C u.val : ℝ) < 3 / 4 := u.2
      rcases Quotient.exists_rep u.val with ⟨⟨c, t⟩, hu⟩
      dsimp only
      rw [← hu] at hu_lt ⊢
      change (t : ℝ) < 3 / 4 at hu_lt
      change Quotient.mk (suspSetoid C) (c, φ₀ t 1) = Quotient.mk (suspSetoid C) (c₀, 0)
      exact Quotient.sound (Or.inr (Or.inl ⟨Subtype.ext (by
        dsimp [φ₀]; rw [max_eq_left (by linarith : (t : ℝ) - 3 / 4 ≤ 0)]; simp), rfl⟩))
  · refine ⟨Quotient.mk (suspSetoid C) (c₀, 1), fun p => G₁ (p.1.val, p.2),
      hG₁_cont.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd), ?_, ?_⟩
    · intro u
      rcases Quotient.exists_rep u.val with ⟨⟨c, t⟩, hu⟩
      dsimp only
      rw [← hu]
      change Quotient.mk (suspSetoid C) (c, φ₁ t 0) = Quotient.mk (suspSetoid C) (c, t)
      congr 1; congr 1; apply Subtype.ext
      dsimp [φ₁]; simp [t.2.1]
    · intro u
      have hu_gt : (1 / 4 : ℝ) < (suspCoord C u.val : ℝ) := u.2
      rcases Quotient.exists_rep u.val with ⟨⟨c, t⟩, hu⟩
      dsimp only
      rw [← hu] at hu_gt ⊢
      change (1 / 4 : ℝ) < (t : ℝ) at hu_gt
      change Quotient.mk (suspSetoid C) (c, φ₁ t 1) = Quotient.mk (suspSetoid C) (c₀, 1)
      exact Quotient.sound (Or.inr (Or.inr ⟨Subtype.ext (by
        dsimp [φ₁]; rw [max_eq_left (by linarith : (1 / 4 : ℝ) - (t : ℝ) ≤ 0)]; simp), rfl⟩))

/-! ### Section 5: Part 3 — Cohomological cup-product obstruction (`ℂP^2`) -/

private lemma part3 (n : ℕ) (_hn : 1 ≤ n) :
    (∀ f g h : (Fin n → Fin 2) → ℤ,
      cp2SmashCup (cp2SmashCup f g) h = cp2SmashCup f (cp2SmashCup g h)) ∧
    (∀ f g : (Fin n → Fin 2) → ℤ, cp2SmashCup f g = cp2SmashCup g f) ∧
    (∃ u : (Fin n → Fin 2) → ℤ, cp2SmashCup u u ≠ 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro f g h
    funext k
    simp only [cp2SmashCup]
    split_ifs <;> ring
  · intro f g
    funext k
    simp only [cp2SmashCup, mul_comm]
  · refine ⟨fun _ => 1, fun h => ?_⟩
    have h1 := congrFun h (fun _ => 1)
    simp [cp2SmashCup] at h1

/-! ### Section 6: Part 4 — Non-degenerate concrete instantiation (`Y = Bool`) -/

private lemma part4 (n : ℕ) (_hn : 1 ≤ n) :
    ∃ x : Fin n → (pointedSusp Bool false).carrier,
      ¬ (∃ i : Fin n, x i = (pointedSusp Bool false).base) := by
  let half : I := ⟨1 / 2, by norm_num, by norm_num⟩
  refine ⟨fun _ => Quotient.mk (suspSetoid Bool) (false, half), ?_⟩
  rintro ⟨i, hi⟩
  have hrel := Quotient.exact hi
  rcases hrel with heq | ⟨h0, _⟩ | ⟨h1, _⟩
  · injection heq with _ hhalf
    have : (1 / 2 : ℝ) = 1 := congrArg Subtype.val hhalf
    norm_num at this
  · have : (1 / 2 : ℝ) = 0 := congrArg Subtype.val h0
    norm_num at this
  · have : (1 / 2 : ℝ) = 1 := congrArg Subtype.val h1
    norm_num at this

end OMA.S_mo_345233

theorem OMA.solution : type_of% @OMA.S_mo_345233.main :=
  ⟨OMA.S_mo_345233.part1,
   OMA.S_mo_345233.part2,
   OMA.S_mo_345233.part3,
   OMA.S_mo_345233.part4⟩
