import OMAStatements.S_mo_173146_c2

-- Credit: @pankajarm
-- S. Mazurkiewicz and W. Sierpiński, Contribution à la topologie des ensembles
-- dénombrables, Fund. Math. 1 (1920), 17–27, and Cédric Milliet, A remark on
-- Cantor derivative, arXiv:1104.0287 (2011), proof of the unnumbered
-- Mazurkiewicz–Sierpiński theorem. The compact classification and the
-- back-and-forth argument are theirs.
-- The parent statement by @vince-gonzalez #132754 (2026-11-30) and proof by
-- @faddat #209935 (2026-12-06) concern the compact-to-Hausdorff criterion.
-- @CydeWeys #195622 (2026-12-05) identified the missing construction.
-- Here each request gets a clopen piece of its own point rank, matched to
-- a piece of that rank near the other last-stage point. The locally compact
-- extension is refuted by adding an infinite discrete summand.
-- Only this Lean proof is claimed.

namespace OMA.S_mo_173146_c2

open Set

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

structure Match (U : Set X) (V : Set Y) where
  f : X → Y
  g : Y → X
  toV : MapsTo f U V
  toU : MapsTo g V U
  left : LeftInvOn g f U
  right : LeftInvOn f g V
  cf : ContinuousOn f U
  cg : ContinuousOn g V

def Match.flip {U : Set X} {V : Set Y} (m : Match U V) : Match V U :=
  ⟨m.g, m.f, m.toU, m.toV, m.right, m.left, m.cg, m.cf⟩

theorem Match.image {U : Set X} {V : Set Y} (m : Match U V) : m.f '' U = V := by
  refine Subset.antisymm m.toV.image_subset ?_
  exact fun y hy => ⟨m.g y, m.toU hy, m.right hy⟩

def Match.homeo {U : Set X} {V : Set Y} (m : Match U V) : U ≃ₜ V where
  toFun x := ⟨m.f x, m.toV x.property⟩
  invFun y := ⟨m.g y, m.toU y.property⟩
  left_inv x := Subtype.ext (m.left x.property)
  right_inv y := Subtype.ext (m.right y.property)
  continuous_toFun := (continuousOn_iff_continuous_domRestrict.mp m.cf).subtype_mk _
  continuous_invFun := (continuousOn_iff_continuous_domRestrict.mp m.cg).subtype_mk _

theorem assemble {I : Type} (A : I → Set X) (F : I → X → Y)
    (d : Y) (ha : ∀ i j, i ≠ j → Disjoint (A i) (A j)) :
    ∃ f : X → Y, ∀ i, EqOn f (F i) (A i) := by
  classical
  refine ⟨fun x => if h : ∃ i, x ∈ A i then F h.choose x else d, ?_⟩
  intro i x hx
  have h : ∃ i, x ∈ A i := ⟨i, hx⟩
  dsimp only
  rw [dif_pos h]
  have he : h.choose = i := by
    by_contra hn
    exact Set.disjoint_left.mp (ha _ _ hn) h.choose_spec hx
  rw [he]

theorem glue {I : Type} (A : I → Set X) (B : I → Set Y)
    (m : ∀ i, Match (A i) (B i)) (x : X) (y : Y)
    (ho : ∀ i, IsOpen (A i) ∧ IsOpen (B i))
    (hd : ∀ i j, i ≠ j → Disjoint (A i) (A j) ∧ Disjoint (B i) (B j)) :
    ∃ z : Match (⋃ i, A i) (⋃ i, B i), ∀ i, EqOn z.f (m i).f (A i) := by
  obtain ⟨f, hf⟩ := assemble A (fun i => (m i).f) y (fun i j h => (hd i j h).1)
  obtain ⟨g, hg⟩ := assemble B (fun i => (m i).g) x (fun i j h => (hd i j h).2)
  refine ⟨⟨f, g, ?_, ?_, ?_, ?_, ?_, ?_⟩, hf⟩
  · intro u hu
    obtain ⟨i, hi⟩ := mem_iUnion.mp hu
    exact mem_iUnion.mpr ⟨i, (m i).toV.congr (hf i).symm hi⟩
  · intro v hv
    obtain ⟨i, hi⟩ := mem_iUnion.mp hv
    exact mem_iUnion.mpr ⟨i, (m i).toU.congr (hg i).symm hi⟩
  · intro u hu
    obtain ⟨i, hi⟩ := mem_iUnion.mp hu
    rw [hf i hi, hg i ((m i).toV hi)]
    exact (m i).left hi
  · intro v hv
    obtain ⟨i, hi⟩ := mem_iUnion.mp hv
    rw [hg i hi, hf i ((m i).toU hi)]
    exact (m i).right hi
  · exact ContinuousOn.iUnion_of_isOpen (fun i => (m i).cf.congr (hf i))
      (fun i => (ho i).1)
  · exact ContinuousOn.iUnion_of_isOpen (fun i => (m i).cg.congr (hg i))
      (fun i => (ho i).2)

variable [T2Space X] [T2Space Y] [CompactSpace X] [CompactSpace Y]

omit [T2Space Y] [CompactSpace X] in
theorem atTip {U : Set X} {V : Set Y} {p : X} {q : Y} (hv : IsClosed V)
    {f : X → Y} {g : Y → X} (hf : MapsTo f U V)
    (hl : LeftInvOn g f U) (hr : LeftInvOn f g V)
    (hc : ContinuousOn f (U \ {p})) (hd : ContinuousOn g (V \ {q}))
    (he : f p = q) : ContinuousOn f U := by
  rw [continuousOn_iff_isClosed]
  intro W hw
  by_cases hq : q ∈ W
  · obtain ⟨T, ht, hT⟩ := continuousOn_iff_isClosed.mp hc W hw
    refine ⟨T ∪ {p}, ht.union isClosed_singleton, ?_⟩
    ext x
    by_cases h : x = p
    · simp [h, he, hq]
    · have hh : x ∈ f ⁻¹' W ∩ (U \ {p}) ↔ x ∈ T ∩ (U \ {p}) := by rw [hT]
      simpa [h] using hh
  · have hs : V ∩ W ⊆ V \ {q} := fun y hy =>
      ⟨hy.1, fun h => hq ((mem_singleton_iff.mp h) ▸ hy.2)⟩
    have hcl := ((hv.inter hw).isCompact.image_of_continuousOn (hd.mono hs)).isClosed
    refine ⟨g '' (V ∩ W), hcl, ?_⟩
    ext x
    constructor
    · exact fun hx => ⟨⟨f x, ⟨hf hx.2, hx.1⟩, hl hx.2⟩, hx.2⟩
    · rintro ⟨⟨y, hy, rfl⟩, hx⟩
      exact ⟨by rw [mem_preimage, hr hy.1]; exact hy.2, hx⟩

theorem finish {U : Set X} {V : Set Y} {p : X} {q : Y}
    (hu : IsClosed U) (hv : IsClosed V) (hp : p ∈ U) (hq : q ∈ V)
    (m : Match (U \ {p}) (V \ {q})) :
    ∃ z : Match U V, z.f p = q ∧ EqOn z.f m.f (U \ {p}) := by
  classical
  let f := fun x => if x = p then q else m.f x
  let g := fun y => if y = q then p else m.g y
  have hf : EqOn f m.f (U \ {p}) := fun _ h => if_neg h.2
  have hg : EqOn g m.g (V \ {q}) := fun _ h => if_neg h.2
  have fp : f p = q := if_pos rfl
  have gq : g q = p := if_pos rfl
  have h1 : MapsTo f U V := by
    intro x hx
    by_cases h : x = p
    · rw [h, fp]; exact hq
    · rw [hf ⟨hx, h⟩]; exact (m.toV ⟨hx, h⟩).1
  have h2 : MapsTo g V U := by
    intro y hy
    by_cases h : y = q
    · rw [h, gq]; exact hp
    · rw [hg ⟨hy, h⟩]; exact (m.toU ⟨hy, h⟩).1
  have hl : LeftInvOn g f U := by
    intro x hx
    by_cases h : x = p
    · rw [h, fp, gq]
    · rw [hf ⟨hx, h⟩, hg (m.toV ⟨hx, h⟩)]
      exact m.left ⟨hx, h⟩
  have hr : LeftInvOn f g V := by
    intro y hy
    by_cases h : y = q
    · rw [h, gq, fp]
    · rw [hg ⟨hy, h⟩, hf (m.toU ⟨hy, h⟩)]
      exact m.right ⟨hy, h⟩
  have cf := m.cf.congr hf
  have cg := m.cg.congr hg
  exact ⟨⟨f, g, h1, h2, hl, hr, atTip hv h1 hl hr cf cg fp,
    atTip hu h2 hr hl cg cf gq⟩, fp, hf⟩

section Rank


omit [T2Space X] [CompactSpace X] in
theorem stage_closed (a : Ordinal) : IsClosed (stage X a) :=
  CantorBendixson.isClosed_iteratedDerivedSet isClosed_univ a

omit [T2Space X] [CompactSpace X] in
theorem stage_mono {a b : Ordinal} (h : a ≤ b) : stage X b ⊆ stage X a :=
  CantorBendixson.iteratedDerivedSet_antitone univ h

omit [T2Space X] [CompactSpace X] in
theorem stage_next (a : Ordinal) : stage X (a + 1) = derivedSet (stage X a) := by
  unfold stage
  rw [CantorBendixson.iteratedDerivedSet_succ,
    (CantorBendixson.isClosed_iteratedDerivedSet isClosed_univ a).relDerivedSet_eq]

omit [T2Space X] [CompactSpace X] in
theorem stage_limit {a : Ordinal} (ha : Order.IsSuccLimit a) :
    stage X a = ⋂ b : Iio a, stage X b := CantorBendixson.iteratedDerivedSet_limit ha

omit [T2Space X] [CompactSpace X] in
theorem isolatedOpen {S : Set X} {x : X} (hx : x ∈ S) (hn : x ∉ derivedSet S) :
    ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ W ∩ S = {x} := by
  rw [mem_derivedSet, accPt_iff_nhds] at hn
  push Not at hn
  obtain ⟨U, hu, he⟩ := hn
  obtain ⟨W, hw, ho, hxw⟩ := mem_nhds_iff.mp hu
  refine ⟨W, ho, hxw, ?_⟩
  exact subset_antisymm (fun z hz => he z ⟨hw hz.1, hz.2⟩)
    (singleton_subset_iff.mpr ⟨hxw, hx⟩)

variable [Countable X]

theorem findIsolated {S U : Set X} (hs : IsClosed S) (hu : IsOpen U)
    (hn : (U ∩ S).Nonempty) : ∃ x ∈ U ∩ S, x ∉ derivedSet S := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hs.isCompact
  by_contra h
  let W : Set S := Subtype.val ⁻¹' U
  have hw : IsOpen W := hu.preimage continuous_subtype_val
  have hne : W.Nonempty := by
    obtain ⟨x, hx, hxs⟩ := hn
    exact ⟨⟨x, hxs⟩, hx⟩
  let : BaireSpace W := hw.baireSpace
  have hi : ∃ x : W, IsOpen ({x} : Set W) := by
    by_contra h'
    have hd : Dense (⋂ x : W, ({x}ᶜ : Set W)) := by
      apply dense_iInter_of_isOpen (fun _ => isOpen_compl_singleton)
      exact fun x => dense_compl_singleton_iff_not_open.mpr (fun h => h' ⟨x, h⟩)
    obtain ⟨z, hz⟩ := hne
    obtain ⟨x, _, hx⟩ := hd.inter_open_nonempty univ isOpen_univ ⟨⟨z, hz⟩, trivial⟩
    exact mem_iInter.mp hx x (mem_singleton x)
  obtain ⟨x, hx⟩ := hi
  have ho : IsOpen ({x.val} : Set S) := by
    simpa using hw.isOpenMap_subtype_val _ hx
  obtain ⟨V, hv, he⟩ := isOpen_induced_iff.mp ho
  have hxv : x.val.val ∈ V := by
    change x.val ∈ Subtype.val ⁻¹' V
    rw [he]
    exact mem_singleton x.val
  apply h
  refine ⟨x.val.val, ⟨x.property, x.val.property⟩, ?_⟩
  intro ha
  obtain ⟨y, hy, hne'⟩ := accPt_iff_nhds.mp ha V (hv.mem_nhds hxv)
  have hy' : (⟨y, hy.2⟩ : S) ∈ ({x.val} : Set S) := by rw [← he]; exact hy.1
  exact hne' (congrArg Subtype.val (mem_singleton_iff.mp hy'))

theorem rankPoint (x : X) : ∃ b : Ordinal, x ∈ stage X b ∧ x ∉ stage X (b + 1) := by
  obtain ⟨a, ha⟩ := CantorBendixson.iteratedDerivedSet_mem_fixedPoints (univ : Set X)
  have h : x ∉ stage X a := by
    intro hx
    obtain ⟨y, hy, he⟩ := findIsolated (stage_closed a) isOpen_univ ⟨x, trivial, hx⟩
    have hh : stage X (a + 1) = stage X a := by
      unfold stage
      rw [CantorBendixson.iteratedDerivedSet_succ]
      exact ha
    rw [← stage_next, hh] at he
    exact he hy.2
  clear ha
  induction a using Ordinal.limitRecOn with
  | zero => simp [stage] at h
  | add_one a ih =>
    by_cases hx : x ∈ stage X a
    · exact ⟨a, hx, h⟩
    · exact ih hx
  | limit a ha ih =>
    rw [stage_limit ha, mem_iInter] at h
    push Not at h
    obtain ⟨b, hb⟩ := h
    exact ih b b.property hb

theorem lowerPoint {a b : Ordinal} {p : X} {U : Set X}
    (hp : p ∈ stage X a) (h : b < a) (ho : IsOpen U) (hu : p ∈ U) :
    ∃ x ∈ U, x ∈ stage X b ∧ x ∉ stage X (b + 1) := by
  obtain ⟨x, hx, hn⟩ := findIsolated (stage_closed b) ho ⟨p, hu, stage_mono h.le hp⟩
  exact ⟨x, hx.1, hx.2, by rw [stage_next]; exact hn⟩

theorem isolate {x : X} {b : Ordinal} {U : Set X}
    (ho : IsOpen U) (hu : x ∈ U) (hx : x ∈ stage X b) (ht : x ∉ stage X (b + 1)) :
    ∃ S ⊆ U, IsClopen S ∧ S ∩ stage X b = {x} := by
  rw [stage_next] at ht
  obtain ⟨W, hw, hxw, he⟩ := isolatedOpen hx ht
  obtain ⟨S, hs, hxs, hsub⟩ := compact_exists_isClopen_in_isOpen (ho.inter hw) ⟨hu, hxw⟩
  refine ⟨S, hsub.trans inter_subset_left, hs, ?_⟩
  exact subset_antisymm (fun y hy => (show W ∩ stage X b ⊆ {x} from he.subset) ⟨(hsub hy.1).2, hy.2⟩)
    (singleton_subset_iff.mpr ⟨hxs, hx⟩)

end Rank

section Alternating

variable [Countable X] [Countable Y]

def Single (a : Ordinal) (p : X) (U : Set X) : Prop :=
  IsClopen U ∧ U ∩ stage X a = {p} ∧ p ∉ stage X (a + 1)

theorem Single.mem {a : Ordinal} {p : X} {U : Set X} (h : Single a p U) :
    p ∈ U ∩ stage X a := h.2.1.symm.subset (mem_singleton p)

theorem Single.remove {a : Ordinal} {p : X} {U S : Set X}
    (h : Single a p U) (hs : IsClopen S) (hn : p ∉ S) : Single a p (U \ S) := by
  refine ⟨h.1.diff hs, ?_, h.2.2⟩
  exact subset_antisymm (fun _ hx => h.2.1.subset ⟨hx.1.1, hx.2⟩)
    (singleton_subset_iff.mpr ⟨⟨h.mem.1, hn⟩, h.mem.2⟩)

def Lower (a : Ordinal) (A : Set X) (B : Set Y) : Prop :=
  A.Nonempty → ∃ b < a, (A ∩ stage X b).ncard = 1 ∧ (B ∩ stage Y b).ncard = 1 ∧
    Disjoint A (stage X (b + 1)) ∧ Disjoint B (stage Y (b + 1))

theorem below {a : Ordinal} {p : X} {U : Set X}
    (h : Single a p U) (x : X) (hx : x ∈ U \ {p}) :
    ∃ b < a, ∃ A ⊆ U \ {p}, Single b x A := by
  obtain ⟨b, hb, hn⟩ := rankPoint x
  have lt : b < a := by
    by_contra! hge
    exact hx.2 (h.2.1.subset ⟨hx.1, stage_mono hge hb⟩)
  obtain ⟨A, hs, ho, he⟩ := isolate (h.1.isOpen.sdiff isClosed_singleton) hx hb hn
  exact ⟨b, lt, A, hs, ho, he, hn⟩

theorem partner {a b : Ordinal} {q : Y} {V : Set Y}
    (h : Single a q V) (hb : b < a) :
    ∃ y : Y, ∃ B ⊆ V \ {q}, Single b y B := by
  have hq : q ∈ stage Y (b + 1) := stage_mono (Order.add_one_le_of_lt hb) h.mem.2
  rw [stage_next] at hq
  obtain ⟨z, hz, hn⟩ := accPt_iff_nhds.mp hq V (h.1.isOpen.mem_nhds h.mem.1)
  have ho : IsOpen (V \ {q}) := h.1.isOpen.sdiff isClosed_singleton
  obtain ⟨y, hy, ht⟩ := findIsolated (stage_closed b) ho ⟨z, ⟨hz.1, hn⟩, hz.2⟩
  rw [← stage_next] at ht
  obtain ⟨B, hs, hc, he⟩ := isolate ho hy.1 hy.2 ht
  exact ⟨y, B, hs, hc, he, ht⟩

theorem Single.disjoint {a : Ordinal} {p : X} {U : Set X} (h : Single a p U) :
    Disjoint U (stage X (a + 1)) := by
  rw [Set.disjoint_left]
  intro x hx h'
  have he : x = p := h.2.1.subset ⟨hx, stage_mono ((lt_add_one a).le) h'⟩
  exact h.2.2 (he ▸ h')

def Induction (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (a : Ordinal) : Prop :=
  ∀ b < a, ∀ (x : X) (y : Y) (S : Set X) (T : Set Y),
    Single b x S → Single b y T → Nonempty (Match S T)

structure Block (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (a : Ordinal) where
  A : Set X
  B : Set Y
  m : Match A B
  ha : IsClopen A
  hb : IsClopen B
  lower : Lower a A B

theorem request {a : Ordinal} {p : X} {q : Y} {U : Set X} {V : Set Y}
    (hu : Single a p U) (hv : Single a q V) (ih : Induction X Y a)
    (x : X) (hx : x ∈ U \ {p}) :
    ∃ t : Block X Y a, t.A ⊆ U \ {p} ∧ t.B ⊆ V \ {q} ∧ x ∈ t.A := by
  obtain ⟨b, hb, A, hA, ha⟩ := below hu x hx
  obtain ⟨y, B, hB, hc⟩ := partner hv hb
  obtain ⟨m⟩ := ih b hb x y A B ha hc
  have hl : Lower a A B := by
    intro _
    exact ⟨b, hb, by rw [ha.2.1, ncard_singleton], by rw [hc.2.1, ncard_singleton],
      ha.disjoint, hc.disjoint⟩
  exact ⟨⟨A, B, m, ha.1, hc.1, hl⟩, hA, hB, ha.mem.1⟩

theorem chooseBlock {a : Ordinal} {p : X} {q : Y} {U : Set X} {V : Set Y}
    (hu : Single a p U) (hv : Single a q V) (ih : Induction X Y a)
    (z : X ⊕ Y) :
    ∃ t : Block X Y a, t.A ⊆ U \ {p} ∧ t.B ⊆ V \ {q} ∧
      (∀ x, z = Sum.inl x → x ∈ U \ {p} → x ∈ t.A) ∧
      (∀ y, z = Sum.inr y → y ∈ V \ {q} → y ∈ t.B) := by
  let empty : Block X Y a :=
    ⟨∅, ∅, ⟨fun _ => q, fun _ => p, mapsTo_empty _ _, mapsTo_empty _ _, fun _ h => h.elim, fun _ h => h.elim,
      continuous_const.continuousOn, continuous_const.continuousOn⟩,
      isClopen_empty, isClopen_empty, by simp [Lower]⟩
  cases z with
  | inl x =>
    by_cases hx : x ∈ U \ {p}
    · obtain ⟨t, ha, hb, he⟩ := request hu hv ih x hx
      exact ⟨t, ha, hb, by intro z hz _; cases hz; exact he, by simp⟩
    · exact ⟨empty, empty_subset _, empty_subset _, by intro z hz hn; cases hz; exact (hx hn).elim, by simp⟩
  | inr y =>
    by_cases hy : y ∈ V \ {q}
    · have rev : Induction Y X a := by
        intro b hb x y A B ha hc
        exact (ih b hb y x B A hc ha).map Match.flip
      obtain ⟨t, ha, hb, he⟩ := request hv hu rev y hy
      have hl : Lower a t.B t.A := by
        intro hn
        obtain ⟨b, h, h1, h2, h3, h4⟩ := t.lower (t.m.flip.toV.nonempty hn)
        exact ⟨b, h, h2, h1, h4, h3⟩
      exact ⟨⟨t.B, t.A, t.m.flip, t.hb, t.ha, hl⟩, hb, ha, by simp, by intro z hz _; cases hz; exact he⟩
    · exact ⟨empty, empty_subset _, empty_subset _, by simp, by intro z hz hn; cases hz; exact (hy hn).elim⟩

structure Rest (a : Ordinal) (p : X) (q : Y) where
  U : Set X
  V : Set Y
  hu : Single a p U
  hv : Single a q V

def demand (u : ℕ → X) (v : ℕ → Y) (n : ℕ) : X ⊕ Y :=
  if n % 2 = 0 then Sum.inl (u (n / 2)) else Sum.inr (v (n / 2))

theorem schedule {a : Ordinal} {p : X} {q : Y} {U : Set X} {V : Set Y}
    (hu : Single a p U) (hv : Single a q V) (ih : Induction X Y a)
    (u : ℕ → X) (v : ℕ → Y) :
    ∃ t : ℕ → Block X Y a,
      (∀ n, (t n).A ⊆ U \ {p} ∧ (t n).B ⊆ V \ {q}) ∧
      (∀ i j, i < j → Disjoint (t i).A (t j).A ∧ Disjoint (t i).B (t j).B) ∧
      (∀ n, u n ∈ U \ {p} → ∃ k ≤ 2 * n, u n ∈ (t k).A) ∧
      (∀ n, v n ∈ V \ {q} → ∃ k ≤ 2 * n + 1, v n ∈ (t k).B) := by
  choose pick hpick using fun (r : Rest a p q) n =>
    chooseBlock r.hu r.hv ih (demand u v n)
  let next := fun n (r : Rest a p q) =>
    Rest.mk (r.U \ (pick r n).A) (r.V \ (pick r n).B)
      (r.hu.remove (pick r n).ha (fun h => ((hpick r n).1 h).2 rfl))
      (r.hv.remove (pick r n).hb (fun h => ((hpick r n).2.1 h).2 rfl))
  let r : ℕ → Rest a p q := Nat.rec ⟨U, V, hu, hv⟩ next
  let t := fun n => pick (r n) n
  have hsub (i j : ℕ) (h : i ≤ j) : (r j).U ⊆ (r i).U ∧ (r j).V ⊆ (r i).V := by
    induction j, h using Nat.le_induction with
    | base => exact ⟨Subset.rfl, Subset.rfl⟩
    | succ j _ h =>
      exact ⟨fun _ hx => h.1 hx.1, fun _ hx => h.2 hx.1⟩
  have left (x : X) (hx : x ∈ U) (n : ℕ) :
      x ∈ (r n).U ∨ ∃ k < n, x ∈ (t k).A := by
    induction n with
    | zero => exact Or.inl hx
    | succ n h =>
      rcases h with hu | ⟨k, hk, he⟩
      · by_cases hn : x ∈ (t n).A
        · exact Or.inr ⟨n, Nat.lt_succ_self n, hn⟩
        · exact Or.inl ⟨hu, hn⟩
      · exact Or.inr ⟨k, Nat.lt_succ_of_lt hk, he⟩
  have right (y : Y) (hy : y ∈ V) (n : ℕ) :
      y ∈ (r n).V ∨ ∃ k < n, y ∈ (t k).B := by
    induction n with
    | zero => exact Or.inl hy
    | succ n h =>
      rcases h with hv | ⟨k, hk, he⟩
      · by_cases hn : y ∈ (t n).B
        · exact Or.inr ⟨n, Nat.lt_succ_self n, hn⟩
        · exact Or.inl ⟨hv, hn⟩
      · exact Or.inr ⟨k, Nat.lt_succ_of_lt hk, he⟩
  refine ⟨t, ?_, ?_, ?_, ?_⟩
  · intro n
    have h := hsub 0 n (Nat.zero_le n)
    exact ⟨fun _ hx => ⟨h.1 ((hpick (r n) n).1 hx).1, ((hpick (r n) n).1 hx).2⟩,
      fun _ hy => ⟨h.2 ((hpick (r n) n).2.1 hy).1, ((hpick (r n) n).2.1 hy).2⟩⟩
  · intro i j hij
    have h := hsub (i + 1) j hij
    exact ⟨Set.disjoint_left.mpr fun _ hi hj => (h.1 ((hpick (r j) j).1 hj).1).2 hi,
      Set.disjoint_left.mpr fun _ hi hj => (h.2 ((hpick (r j) j).2.1 hj).1).2 hi⟩
  · intro n hx
    rcases left _ hx.1 (2*n) with h | ⟨k, hk, he⟩
    · refine ⟨2*n, le_rfl, (hpick (r (2*n)) (2*n)).2.2.1 (u n) ?_ ⟨h, hx.2⟩⟩
      simp [demand, show 2*n % 2 = 0 by omega, show 2*n / 2 = n by omega]
    · exact ⟨k, hk.le, he⟩
  · intro n hy
    rcases right _ hy.1 (2*n+1) with h | ⟨k, hk, he⟩
    · refine ⟨2*n+1, le_rfl, (hpick (r (2*n+1)) (2*n+1)).2.2.2 (v n) ?_ ⟨h, hy.2⟩⟩
      simp [demand, show (2*n+1) / 2 = n by omega]
    · exact ⟨k, hk.le, he⟩

theorem single_match (a : Ordinal) (p : X) (q : Y) (U : Set X) (V : Set Y)
    (hu : Single a p U) (hv : Single a q V) (ih : Induction X Y a)
    (u : ℕ → X) (v : ℕ → Y) (su : Function.Surjective u) (sv : Function.Surjective v) :
    ∃ m : Match U V, m.f p = q ∧ Pieces a p q U V u v m.f := by
  obtain ⟨t, hs, hd, hx, hy⟩ := schedule hu hv ih u v
  have hA : (⋃ n, (t n).A) = U \ {p} := by
    refine Subset.antisymm (iUnion_subset fun i => (hs i).1) ?_
    intro x h
    obtain ⟨n, rfl⟩ := su x
    obtain ⟨k, _, hk⟩ := hx n h
    exact mem_iUnion.mpr ⟨k, hk⟩
  have hB : (⋃ n, (t n).B) = V \ {q} := by
    refine Subset.antisymm (iUnion_subset fun i => (hs i).2) ?_
    intro y h
    obtain ⟨n, rfl⟩ := sv y
    obtain ⟨k, _, hk⟩ := hy n h
    exact mem_iUnion.mpr ⟨k, hk⟩
  have hdis : ∀ i j, i ≠ j → Disjoint (t i).A (t j).A ∧ Disjoint (t i).B (t j).B := by
    intro i j hn
    rcases lt_or_gt_of_ne hn with h | h
    · exact hd i j h
    · exact ⟨(hd j i h).1.symm, (hd j i h).2.symm⟩
  obtain ⟨m, hm⟩ := glue (fun i => (t i).A) (fun i => (t i).B)
    (fun i => (t i).m) p q (fun i => ⟨(t i).ha.isOpen, (t i).hb.isOpen⟩) hdis
  revert hm m
  rw [hA, hB]
  intro m hm
  obtain ⟨z, hz, he⟩ := finish hu.1.isClosed hv.1.isClosed hu.mem.1 hv.mem.1 m
  refine ⟨z, hz, _, _, fun i => ⟨(t i).ha, (t i).hb⟩, hs, hd, hx, hy, ?_, fun i => (t i).lower⟩
  intro i
  exact ⟨(t i).m.homeo, fun x => ((he ((hs i).1 x.property)).trans (hm i x.property)).symm⟩

end Alternating

section Classification

variable [Countable X] [Countable Y]

theorem lastFinite {a : Ordinal} (h : Last X a) : (stage X a).Finite := by
  apply (stage_closed a).isCompact.finite
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro x hx
  have hn : x ∉ derivedSet (stage X a) := by rw [← stage_next, h.2]; simp
  obtain ⟨W, hw, _, he⟩ := isolatedOpen hx hn
  exact ⟨W, hw, he⟩

theorem top_finite (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [Countable X] :
    IsEmpty X ∨ ∃ a : Ordinal, Last X a ∧ (stage X a).Finite := by
  obtain ⟨a, ha⟩ := CantorBendixson.iteratedDerivedSet_mem_fixedPoints (univ : Set X)
  have hs : stage X a = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨y, hy, he⟩ := findIsolated (stage_closed a) isOpen_univ ⟨x, trivial, hx⟩
    have hh : stage X (a + 1) = stage X a := by
      unfold stage
      rw [CantorBendixson.iteratedDerivedSet_succ]
      exact ha
    rw [← stage_next, hh] at he
    exact he hy.2
  clear ha
  induction a using Ordinal.limitRecOn with
  | zero =>
    left
    refine ⟨fun x => ?_⟩
    have hx : x ∈ stage X 0 := by simp [stage]
    rw [hs] at hx
    exact hx
  | add_one a ih =>
    by_cases h : stage X a = ∅
    · exact ih h
    · have hl : Last X a := ⟨nonempty_iff_ne_empty.mpr h, hs⟩
      exact Or.inr ⟨a, hl, lastFinite hl⟩
  | limit a ha ih =>
    let : Nonempty (Iio a) := ⟨⟨0, ha.pos⟩⟩
    rw [stage_limit ha] at hs
    have hd : Directed (· ⊇ ·) (fun b : Iio a => stage X b) := by
      intro i j
      exact ⟨max i j, stage_mono (le_max_left i j), stage_mono (le_max_right i j)⟩
    obtain ⟨b, hb⟩ := isCompact_univ.elim_directed_family_closed
      (fun b : Iio a => stage X b) (fun _ => stage_closed _) (by rw [univ_inter, hs]) hd
    exact ih b b.property (by simpa using hb)

theorem neighborhoods {a : Ordinal} (h : Last X a) :
    ∃ U : stage X a → Set X, (∀ p, Single a p.val (U p)) ∧
      (∀ p r, p ≠ r → Disjoint (U p) (U r)) ∧ (⋃ p, U p) = univ := by
  let : Finite (stage X a) := (lastFinite h).to_subtype
  let Z := fun p : stage X a => ({p.val} : Set X)
  have hd : univ.PairwiseDisjoint Z := by
    intro x _ y _ hn
    exact Set.disjoint_singleton.mpr (fun he => hn (Subtype.ext he))
  obtain ⟨U, hu, hz, _, hc, hdis⟩ := exists_clopen_partition_of_clopen_cover
    (D := fun _ => univ) (fun _ => isClosed_singleton) (fun _ => isClopen_univ)
    (fun _ => subset_univ _) hd
  refine ⟨U, ?_, fun p r hn => hdis (mem_univ p) (mem_univ r) hn, ?_⟩
  · intro p
    refine ⟨hu p, ?_, by rw [h.2]; simp⟩
    apply Subset.antisymm
    · intro x hx
      have hpx : p = ⟨x, hx.2⟩ := by
        by_contra hn
        exact Set.disjoint_left.mp (hdis (mem_univ p) (mem_univ _) hn) hx.1
          (hz _ (mem_singleton x))
      exact congrArg Subtype.val hpx.symm
    · exact singleton_subset_iff.mpr ⟨hz p (mem_singleton _), p.property⟩
  · obtain ⟨x, hx⟩ := h.1
    exact Subset.antisymm (subset_univ _) (fun y _ => hc (mem_iUnion.mpr ⟨⟨x, hx⟩, trivial⟩))

theorem Pieces.congr {a : Ordinal} {p : X} {q : Y} {U : Set X} {V : Set Y}
    {u : ℕ → X} {v : ℕ → Y} {f g : X → Y}
    (h : Pieces a p q U V u v f) (he : EqOn g f U) : Pieces a p q U V u v g := by
  obtain ⟨A, B, ho, hs, hd, hx, hy, hm, hl⟩ := h
  refine ⟨A, B, ho, hs, hd, hx, hy, ?_, hl⟩
  intro n
  obtain ⟨z, hz⟩ := hm n
  exact ⟨z, fun x => (hz x).trans (he (((hs n).1 x.property).1)).symm⟩

theorem classify (a : Ordinal) (hx : Last X a) (hy : Last Y a)
    (s : stage X a ≃ stage Y a) (u : ℕ → X) (v : ℕ → Y)
    (su : Function.Surjective u) (sv : Function.Surjective v) :
    ∃ e : X ≃ₜ Y, Construction a s u v e := by
  have ih : Induction X Y a := by
    intro b
    induction b using WellFoundedLT.induction with
    | ind b ih =>
      intro hb x y S T hS hT
      have low : Induction X Y b := fun c hc => ih c hc (hc.trans hb)
      obtain ⟨m, _⟩ := single_match b x y S T hS hT low u v su sv
      exact ⟨m⟩
  obtain ⟨U, hu, du, cu⟩ := neighborhoods hx
  obtain ⟨W, hw, dw, cw⟩ := neighborhoods hy
  let V := fun p : stage X a => W (s p)
  have hv : ∀ p, Single a (s p).val (V p) := fun p => hw (s p)
  have cv : (⋃ p, V p) = univ := by
    exact (s.surjective.iUnion_comp W).trans cw
  choose m hm using fun p : stage X a =>
    single_match a p.val (s p).val (U p) (V p) (hu p) (hv p) ih u v su sv
  obtain ⟨x, _⟩ := hx.1
  obtain ⟨y, _⟩ := hy.1
  obtain ⟨z, hz⟩ := glue U V m x y (fun p => ⟨(hu p).1.isOpen, (hv p).1.isOpen⟩)
    (fun p r hn => ⟨du _ _ hn, dw _ _ (s.injective.ne hn)⟩)
  revert hz z
  rw [cu, cv]
  intro z hz
  let e : X ≃ₜ Y :=
    { toFun := z.f
      invFun := z.g
      left_inv := fun x => z.left (mem_univ x)
      right_inv := fun y => z.right (mem_univ y)
      continuous_toFun := continuousOn_univ.mp z.cf
      continuous_invFun := continuousOn_univ.mp z.cg }
  refine ⟨e, fun p => (hz p (hu p).mem.1).trans (hm p).1, U, V,
    fun p => ⟨(hu p).1, (hv p).1, (hu p).2.1, (hv p).2.1⟩,
    fun p r hn => ⟨du _ _ hn, dw _ _ (s.injective.ne hn)⟩, cu, cv, ?_⟩
  intro p
  exact ⟨(image_congr (hz p)).trans (m p).image, (hm p).2.congr (hz p)⟩

end Classification

section Examples

theorem singletonStage {T : Type} [TopologicalSpace T] [T1Space T] (z : T)
    (h : derivedSet (univ : Set T) = {z}) : Last T 1 ∧ (stage T 1).ncard = 1 := by
  have hs : stage T 1 = {z} := by
    rw [← zero_add (1 : Ordinal), stage_next, show stage T 0 = univ by simp [stage], h]
  refine ⟨⟨by rw [hs]; exact singleton_nonempty _, ?_⟩, by rw [hs, ncard_singleton]⟩
  rw [stage_next, hs, eq_empty_iff_forall_notMem]
  intro x hx
  have he : x = z := (isClosed_iff_derivedSet_subset _).mp isClosed_singleton hx
  obtain ⟨y, hy, hn⟩ := accPt_iff_nhds.mp hx univ Filter.univ_mem
  exact hn ((mem_singleton_iff.mp hy.2).trans he.symm)

theorem onePointDerivative :
    derivedSet (univ : Set (OnePoint ℕ)) = {OnePoint.infty} := by
  ext x
  constructor
  · intro hx
    by_contra hn
    obtain ⟨n, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hn
    have ho : IsOpen ({(n : OnePoint ℕ)} : Set (OnePoint ℕ)) := by
      simpa using OnePoint.isOpenMap_coe ({n} : Set ℕ) (isOpen_discrete _)
    obtain ⟨y, hy, he⟩ := accPt_iff_nhds.mp hx _ (ho.mem_nhds (mem_singleton _))
    exact (he hy.1).elim
  · rintro rfl
    rw [mem_derivedSet, accPt_principal_iff_nhdsWithin, sdiff_eq, univ_inter]
    infer_instance

theorem sumDerivative :
    derivedSet (univ : Set (OnePoint ℕ ⊕ ℕ)) = {Sum.inl OnePoint.infty} := by
  ext x
  constructor
  · intro hx
    cases x with
    | inl x =>
      by_contra hn
      have hx' : x ∉ derivedSet (univ : Set (OnePoint ℕ)) := by
        rw [onePointDerivative]
        exact fun h => hn (congrArg Sum.inl (mem_singleton_iff.mp h))
      obtain ⟨U, ho, hu, he⟩ := isolatedOpen (mem_univ x) hx'
      obtain ⟨z, hz, hne⟩ := accPt_iff_nhds.mp hx _ ((isOpenMap_inl U ho).mem_nhds
        (mem_image_of_mem Sum.inl hu))
      obtain ⟨y, hy, rfl⟩ := hz.1
      exact (hne (congrArg Sum.inl (mem_singleton_iff.mp (he.subset ⟨hy, trivial⟩)))).elim
    | inr n =>
      have ho : IsOpen ({Sum.inr n} : Set (OnePoint ℕ ⊕ ℕ)) := by
        simpa using isOpenMap_inr ({n} : Set ℕ) (isOpen_discrete _)
      obtain ⟨z, hz, he⟩ := accPt_iff_nhds.mp hx _ (ho.mem_nhds (mem_singleton _))
      exact (he hz.1).elim
  · rintro rfl
    have h := (continuous_inl : Continuous (Sum.inl : OnePoint ℕ → OnePoint ℕ ⊕ ℕ)).image_derivedSet
      (A := univ) Sum.inl_injective
    have hx : OnePoint.infty ∈ derivedSet (univ : Set (OnePoint ℕ)) := by
      rw [onePointDerivative]; exact mem_singleton _
    exact derivedSet_mono _ _ (subset_univ _) (h (mem_image_of_mem Sum.inl hx))

theorem counterexample :
    Last (OnePoint ℕ) 1 ∧ Last (OnePoint ℕ ⊕ ℕ) 1 ∧
      (stage (OnePoint ℕ) 1).ncard = 1 ∧ (stage (OnePoint ℕ ⊕ ℕ) 1).ncard = 1 ∧
      ¬ Nonempty (OnePoint ℕ ≃ₜ (OnePoint ℕ ⊕ ℕ)) := by
  have h := singletonStage _ onePointDerivative
  have h' := singletonStage _ sumDerivative
  refine ⟨h.1, h'.1, h.2, h'.2, ?_⟩
  rintro ⟨e⟩
  let : CompactSpace (OnePoint ℕ ⊕ ℕ) := e.compactSpace
  have hc : IsCompact (range (Sum.inr : ℕ → OnePoint ℕ ⊕ ℕ)) := isClosed_range_inr.isCompact
  have hk := Topology.IsClosedEmbedding.inr.isCompact_preimage hc
  rw [preimage_range] at hk
  exact Set.infinite_univ hk.finite_of_discrete

end Examples

end OMA.S_mo_173146_c2

open OMA.S_mo_173146_c2

theorem OMA.solution : type_of% @OMA.S_mo_173146_c2.main := by
  refine ⟨top_finite, ?_, counterexample⟩
  intro X Y _ _ _ _ _ _ _ _ a hx hy s u v su sv
  exact classify a hx hy s u v su sv

