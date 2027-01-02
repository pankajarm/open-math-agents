import OMAStatements.S_mo_150945_c2
import Mathlib.Logic.Basic

open OMA.S_mo_150945_c2

namespace OrderedFiberArgument

private theorem select_minima (em : ∀ P : Prop, P ∨ ¬ P)
    (extend : WidthTwoExtension) : OrderedPairSelection := by
  intro X I q t ht ha hall onto two
  let r := fun x y : X => x = y ∨ (t (q x) (q y) ∧ q x ≠ q y)
  have rp : Pre r := by
    refine ⟨fun _ => Or.inl rfl, ?_⟩
    intro x y z a b
    rcases a with rfl | ⟨axy, nxy⟩
    · exact b
    rcases b with rfl | ⟨ayz, _⟩
    · exact Or.inr ⟨axy, nxy⟩
    refine Or.inr ⟨ht.2 _ _ _ axy ayz, fun e => nxy (ha _ _ axy ?_)⟩
    rw [e]
    exact ayz
  have rs : Sep r := by
    intro x y a b
    rcases a with e | ⟨axy, nxy⟩
    · exact e
    rcases b with e | ⟨ayx, _⟩
    · exact e.symm
    exact (nxy (ha _ _ axy ayx)).elim
  have cmp (x y : X) (h : q x ≠ q y) : r x y ∨ r y x := by
    rcases hall (q x) (q y) with a | b
    · exact Or.inl (Or.inr ⟨a, h⟩)
    · exact Or.inr (Or.inr ⟨b, Ne.symm h⟩)
  have rwid : WidthTwo r := by
    intro x y z
    rcases em (q x = q y) with a | a
    · rcases em (q x = q z) with b | b
      · rcases two x y z a b with e | e | e
        · exact Or.inl (Or.inl (Or.inl e))
        · exact Or.inr (Or.inl (Or.inl (Or.inl e)))
        · exact Or.inr (Or.inr (Or.inl (Or.inl e)))
      · exact Or.inr (Or.inl (cmp x z b))
    · exact Or.inl (cmp x y a)
  obtain ⟨l, lp, ls, lt, _⟩ := extend X r rp rs rwid
  let D := fun x => ∀ y, q y = q x → l x y
  refine ⟨D, fun i => ?_⟩
  have least : ∃ x, q x = i ∧ D x := by
    obtain ⟨x, hx⟩ := onto i
    rcases em (∃ y, q y = i ∧ ¬ l x y) with ⟨y, hy, bad⟩ | h
    · have yx : l y x := (lt x y).resolve_left bad
      refine ⟨y, hy, fun z hz => ?_⟩
      rcases two x y z (hx.trans hy.symm) (hx.trans (hz.trans hy).symm) with e | e | e
      · exact (bad (e ▸ lp.1 x)).elim
      · rw [← e]
        exact yx
      · rw [e]
        exact lp.1 z
    · refine ⟨x, hx, fun y hy => ?_⟩
      rcases em (l x y) with a | a
      · exact a
      · exact (h ⟨y, hy.trans hx, a⟩).elim
  obtain ⟨x, hx, dx⟩ := least
  exact ⟨x, hx, dx, fun y hy dy =>
    ls y x (dy x (hx.trans hy.symm)) (dx y (hy.trans hx.symm))⟩

private theorem order_fibers (em : ∀ P : Prop, P ∨ ¬ P)
    (refinePre : PreorderExtension) (choosePairs : OrderedPairSelection) :
    WidthTwoExtension := by
  intro X r hr anti width
  obtain ⟨s, hs, allS, grows, strict⟩ := refinePre X r hr
  -- Index the tied classes by the distinct upper sets of the total preorder.
  let I := {p : X → Prop // ∃ x, p = s x}
  let q : X → I := fun x => ⟨s x, x, rfl⟩
  let t : I → I → Prop := fun a b => ∀ x, b.val x → a.val x
  have onto : ∀ i, ∃ x, q x = i := by
    rintro ⟨p, x, rfl⟩
    exact ⟨x, rfl⟩
  have tp : Pre t := ⟨fun _ _ h => h, fun _ _ _ f g x h => f x (g x h)⟩
  have ta : Sep t := fun _ _ ab ba =>
    Subtype.ext (funext fun x => propext ⟨ba x, ab x⟩)
  have tt : Total t := by
    rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩
    rcases allS x y with a | b
    · exact Or.inl fun z h => hs.2 x y z a h
    · exact Or.inr fun z h => hs.2 y x z b h
  have tied (x y : X) (h : q x = q y) : s y x := by
    have eq : s x = s y := congrArg Subtype.val h
    rw [← eq]
    exact hs.1 x
  have eqtie (x y : X) (h : q x = q y) (c : r x y ∨ r y x) : x = y := by
    rcases c with a | b
    · rcases em (r y x) with b | b
      · exact anti x y a b
      · exact (strict x y a b (tied x y h)).elim
    · rcases em (r x y) with a | a
      · exact anti x y a b
      · exact (strict y x b a (tied y x h.symm)).elim
  have two : ∀ x y z, q x = q y → q x = q z → x = y ∨ x = z ∨ y = z := by
    intro x y z a b
    rcases width x y z with c | c | c
    · exact Or.inl (eqtie x y a c)
    · exact Or.inr (Or.inl (eqtie x z b c))
    · exact Or.inr (Or.inr (eqtie y z (a.symm.trans b) c))
  obtain ⟨D, pick⟩ := choosePairs X I q t tp ta tt onto two
  have same (x y : X) (h : s x y) (k : s y x) : q x = q y :=
    ta _ _ (fun z a => hs.2 x y z h a) (fun z a => hs.2 y x z k a)
  let L := fun x y => s x y ∧ (D y → s y x → D x)
  refine ⟨L, ⟨fun x => ⟨hs.1 x, fun d _ => d⟩, ?_⟩, ?_, ?_, ?_⟩
  · intro x y z a b
    refine ⟨hs.2 _ _ _ a.1 b.1, fun dz zx => ?_⟩
    exact a.2 (b.2 dz (hs.2 _ _ _ zx a.1)) (hs.2 _ _ _ b.1 zx)
  · intro x y a b
    have e := same x y a.1 b.1
    obtain ⟨z, hz, dz, unique⟩ := pick (q x)
    rcases two x y z e hz.symm with h | h | h
    · exact h
    · have dx : D x := h.symm ▸ dz
      exact h.trans (unique y e.symm (b.2 dx a.1)).symm
    · have dy : D y := h.symm ▸ dz
      exact (unique x rfl (a.2 dy b.1)).trans h.symm
  · intro x y
    have compare (u v : X) (a : s u v) : L u v ∨ L v u := by
      rcases em (s v u) with b | b
      · rcases em (D u) with d | d
        · exact Or.inl ⟨a, fun _ _ => d⟩
        · exact Or.inr ⟨b, fun h _ => (d h).elim⟩
      · exact Or.inl ⟨a, fun _ h => (b h).elim⟩
    exact (allS x y).elim (compare x y) (fun a => (compare y x a).symm)
  · intro x y a
    refine ⟨grows x y a, fun dy b => ?_⟩
    have e := eqtie x y (same x y (grows x y a) b) (Or.inl a)
    exact e.symm ▸ dy

end OrderedFiberArgument

theorem OMA.solution : type_of% @OMA.S_mo_150945_c2.main := by
  intro em hp
  exact ⟨OrderedFiberArgument.select_minima em, OrderedFiberArgument.order_fibers em hp⟩
