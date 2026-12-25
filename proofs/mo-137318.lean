import OMAStatements.S_mo_137318
import Mathlib

namespace OMA_H_S

open Cardinal OMA.S_mo_137318

universe u v w t

theorem rec_chain {Q : Type v} [Preorder Q] (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ)
    (hQ : ChainClosedLE Q κ) (q0 : Q) {W : Type u} [LinearOrder W] [WellFoundedLT W]
    (hW : ∀ x : W, #(Set.Iio x) ≤ κ) {D : Type t} [Nonempty D]
    (R : (x : W) → (∀ y, y < x → Q × D) → Q × D → Prop)
    (step : ∀ (x : W) (prev : ∀ y, y < x → Q × D) (b : Q), b ≤ q0 →
      (∀ y h, b ≤ (prev y h).1) → ∃ z : Q × D, z.1 ≤ b ∧ R x prev z) :
    ∃ f : W → Q × D, (∀ x, (f x).1 ≤ q0) ∧ (∀ x y, x ≤ y → (f y).1 ≤ (f x).1) ∧
      ∀ x, R x (fun y _ => f y) (f x) := by
  classical
  have : Nonempty (Q × D) := ⟨(q0, Classical.arbitrary D)⟩
  have wf : WellFounded (fun x y : W => x < y) := wellFounded_lt
  let G : (x : W) → (∀ y, y < x → Q × D) → Q × D → Prop := fun x prev z =>
    z.1 ≤ q0 ∧ (∀ y h, z.1 ≤ (prev y h).1) ∧ R x prev z
  let f : W → Q × D := wf.fix (fun x prev => Classical.epsilon (G x prev))
  have feq : ∀ x, f x = Classical.epsilon (G x (fun y _ => f y)) := fun x => wf.fix_eq _ x
  have good : ∀ x, G x (fun y _ => f y) (f x) := by
    intro x
    induction x using wf.induction with
    | h x ih =>
      rw [feq x]
      apply Classical.epsilon_spec (p := G x (fun y _ => f y))
      let g : Set.Iio x → Q := fun y => (f y.1).1
      have hc : IsChain (· ≤ ·) (insert q0 (Set.range g)) := by
        apply IsChain.insert
        · rintro a ⟨y, rfl⟩ b ⟨z, rfl⟩ _
          rcases lt_trichotomy y.1 z.1 with h | h | h
          · exact Or.inr ((ih z.1 z.2).2.1 y.1 h)
          · left
            show (f y.1).1 ≤ (f z.1).1
            rw [h]
          · exact Or.inl ((ih y.1 y.2).2.1 z.1 h)
        · rintro b ⟨y, rfl⟩ _
          exact Or.inr (ih y.1 y.2).1
      have hs : lift.{u} #(insert q0 (Set.range g) : Set Q) ≤ lift.{v} κ := by
        have h1 : lift.{u} #(Set.range g) ≤ lift.{v} κ :=
          Cardinal.mk_range_le_lift.trans (Cardinal.lift_le.2 (hW x))
        have h2 := Cardinal.lift_le.{u}.2 (Cardinal.mk_insert_le (s := Set.range g) (a := q0))
        rw [Cardinal.lift_add, Cardinal.lift_one] at h2
        have hk : ℵ₀ ≤ lift.{v} κ := Cardinal.aleph0_le_lift.2 hκ
        exact h2.trans (Cardinal.add_le_of_le hk h1 (Cardinal.one_le_aleph0.trans hk))
      obtain ⟨b, hb⟩ := hQ _ hc hs
      have hb0 : b ≤ q0 := hb q0 (Set.mem_insert _ _)
      have hbf : ∀ y, y < x → b ≤ (f y).1 := fun y h =>
        hb _ (Set.mem_insert_of_mem _ ⟨⟨y, h⟩, rfl⟩)
      obtain ⟨z, hz, hR⟩ := step x (fun y _ => f y) b hb0 hbf
      exact ⟨z, hz.trans hb0, fun y h => hz.trans (hbf y h), hR⟩
  refine ⟨f, fun x => (good x).1, fun x y h => ?_, fun x => (good x).2.2⟩
  rcases eq_or_lt_of_le h with e | e
  · rw [e]
  · exact (good y).2.1 x e

theorem mono {I : Type u} {R : Type v} [Preorder R] (τ : I → Ordinal.{w} → R → Prop)
    {r s : R} (h : s ≤ r) {i a} (hf : ForcesVal τ r i a) : ForcesVal τ s i a :=
  fun x hx => hf x (hx.trans h)

theorem one {P : Type u} {Q : Type v} [Preorder P] [Preorder Q] (κ : Cardinal.{u})
    (hκ : ℵ₀ ≤ κ) (hP : AntichainsLE P κ) (hQ : ChainClosedLE Q κ) {I : Type u}
    (τ : I → Ordinal.{w} → P × Q → Prop) (hτ : IsFunctionName τ) (i : I) (q0 : Q) :
    ∃ q ≤ q0, ∃ Y : Set Ordinal.{w}, lift.{u} #Y ≤ lift.{w + 1} κ ∧
      ∀ p : P, ∀ s ≤ (p, q), ∀ a, ForcesVal τ s i a → a ∈ Y := by
  classical
  let W := (Order.succ κ).ord.ToType
  have hW : ∀ x : W, #(Set.Iio x) ≤ κ := fun x =>
    Order.lt_succ_iff.1 (Cardinal.mk_Iio_ord_toType x)
  let C : (x : W) → (∀ y, y < x → Q × Option (P × Ordinal.{w})) → P → Ordinal.{w} → Q → Prop :=
    fun x prev p a q => ForcesVal τ (p, q) i a ∧
      ∀ y h p' a', (prev y h).2 = some (p', a') → Incomp p p'
  obtain ⟨f, f0, fa, fR⟩ := rec_chain κ hκ hQ q0 hW (D := Option (P × Ordinal.{w}))
    (fun x prev z => (∀ p a, z.2 = some (p, a) → C x prev p a z.1) ∧
      (z.2 = none → ¬ ∃ p a q', q' ≤ z.1 ∧ C x prev p a q'))
    (by
      intro x prev b _ _
      by_cases h : ∃ p a q', q' ≤ b ∧ C x prev p a q'
      · obtain ⟨p, a, q', hq, hC⟩ := h
        refine ⟨(q', some (p, a)), hq, ?_, fun h => by simp at h⟩
        intro p1 a1 e
        simp only [Option.some.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact hC
      · exact ⟨(b, none), le_rfl, fun p a e => by simp at e, fun _ => h⟩)
  have stop : ∃ x, (f x).2 = none := by
    by_contra hc
    have hs : ∀ x, ∃ z : P × Ordinal.{w}, (f x).2 = some z := fun x =>
      Option.ne_none_iff_exists'.1 (fun h => hc ⟨x, h⟩)
    choose g hg using hs
    have inc : ∀ x y : W, x < y → Incomp (g y).1 (g x).1 := fun x y h =>
      ((fR y).1 _ _ (hg y)).2 x h _ _ (hg x)
    have inc' : ∀ x y : W, x ≠ y → Incomp (g x).1 (g y).1 := by
      intro x y h
      rcases lt_or_gt_of_ne h with h | h
      · rintro ⟨r, h1, h2⟩
        exact inc x y h ⟨r, h2, h1⟩
      · exact inc y x h
    have inj : Function.Injective (fun x => (g x).1) := by
      intro x y e
      by_contra h
      have e' : (g x).1 = (g y).1 := e
      exact inc' x y h ⟨(g x).1, le_rfl, e' ▸ le_rfl⟩
    have anti : (Set.range (fun x => (g x).1)).Pairwise Incomp := by
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
      exact inc' x y (fun e => h (by rw [e]))
    have := hP _ anti
    rw [Cardinal.mk_range_eq _ inj, Cardinal.mk_ord_toType] at this
    exact absurd this (not_le.2 (Order.lt_succ_of_not_isMax (not_isMax _)))
  obtain ⟨x0, hx0⟩ := stop
  let g : Set.Iio x0 → Ordinal.{w} := fun y => ((f y.1).2.map Prod.snd).getD 0
  refine ⟨(f x0).1, f0 x0, Set.range g, ?_, ?_⟩
  · exact Cardinal.mk_range_le_lift.trans (Cardinal.lift_le.2 (hW x0))
  · intro p s hs a ha
    by_cases h : ∃ y, y < x0 ∧ ∃ p' a', (f y).2 = some (p', a') ∧ ¬ Incomp s.1 p'
    · obtain ⟨y, hy, p', a', e, hc⟩ := h
      obtain ⟨r, h1, h2⟩ := not_not.1 hc
      have v1 : ForcesVal τ (r, s.2) i a := mono τ (show (r, s.2) ≤ s from ⟨h1, le_rfl⟩) ha
      have v2 : ForcesVal τ (r, s.2) i a' :=
        mono τ (show (r, s.2) ≤ (p', (f y).1) from ⟨h2, hs.2.trans (fa y x0 hy.le)⟩)
          ((fR y).1 _ _ e).1
      refine ⟨⟨y, hy⟩, ?_⟩
      simp only [g, e, Option.map_some, Option.getD_some]
      exact hτ.2 _ _ _ _ v2 v1
    · exfalso
      apply (fR x0).2 hx0
      refine ⟨s.1, a, s.2, hs.2, ha, fun y hy p' a' e => ?_⟩
      by_contra hc
      exact h ⟨y, hy, p', a', e, hc⟩

theorem all {P : Type u} {Q : Type v} [Preorder P] [Preorder Q] (κ : Cardinal.{u})
    (hκ : ℵ₀ ≤ κ) (hP : AntichainsLE P κ) (hQ : ChainClosedLE Q κ) {I : Type u} (hI : #I ≤ κ)
    (τ : I → Ordinal.{w} → P × Q → Prop) (hτ : IsFunctionName τ) (q0 : Q) :
    ∃ q ≤ q0, ∃ Y : Set Ordinal.{w},
        lift.{u} #Y ≤ lift.{w + 1} κ ∧ ∀ p : P, ForcesRangeIn τ (p, q) Y := by
  classical
  let W := κ.ord.ToType
  have hW : ∀ x : W, #(Set.Iio x) ≤ κ := fun x => (Cardinal.mk_Iio_ord_toType x).le
  have hWc : #W = κ := Cardinal.mk_ord_toType κ
  obtain ⟨e⟩ : Nonempty (I ↪ W) := by
    change #I ≤ #W
    rw [hWc]
    exact hI
  obtain ⟨f, f0, _, fR⟩ := rec_chain κ hκ hQ q0 hW (D := Set Ordinal.{w})
    (fun x _ z => lift.{u} #z.2 ≤ lift.{w + 1} κ ∧
      ∀ i, e i = x → ∀ p : P, ∀ s ≤ (p, z.1), ∀ a, ForcesVal τ s i a → a ∈ z.2)
    (by
      intro x _ b _ _
      by_cases h : ∃ i, e i = x
      · obtain ⟨i, hi⟩ := h
        obtain ⟨q, hq, Y, hY, hr⟩ := one κ hκ hP hQ τ hτ i b
        refine ⟨(q, Y), hq, hY, fun j hj => ?_⟩
        have : j = i := e.injective (hj.trans hi.symm)
        subst this
        exact hr
      · exact ⟨(b, ∅), le_rfl, by simp, fun i hi => absurd ⟨i, hi⟩ h⟩)
  have hc : IsChain (· ≤ ·) (insert q0 (Set.range (fun x => (f x).1))) := by
    apply IsChain.insert
    · rintro a ⟨y, rfl⟩ b ⟨z, rfl⟩ _
      rcases le_total y z with h | h
      · exact Or.inr (by rename_i fa _; exact fa y z h)
      · exact Or.inl (by rename_i fa _; exact fa z y h)
    · rintro b ⟨y, rfl⟩ _
      exact Or.inr (f0 y)
  have hs : lift.{u} #(insert q0 (Set.range (fun x => (f x).1)) : Set Q) ≤ lift.{v} κ := by
    have h1 : lift.{u} #(Set.range (fun x => (f x).1)) ≤ lift.{v} κ :=
      Cardinal.mk_range_le_lift.trans (Cardinal.lift_le.2 hWc.le)
    have h2 := Cardinal.lift_le.{u}.2
      (Cardinal.mk_insert_le (s := Set.range (fun x => (f x).1)) (a := q0))
    rw [Cardinal.lift_add, Cardinal.lift_one] at h2
    have hk : ℵ₀ ≤ lift.{v} κ := Cardinal.aleph0_le_lift.2 hκ
    exact h2.trans (Cardinal.add_le_of_le hk h1 (Cardinal.one_le_aleph0.trans hk))
  obtain ⟨q, hq⟩ := hQ _ hc hs
  refine ⟨q, hq q0 (Set.mem_insert _ _), ⋃ x, (f x).2, ?_, ?_⟩
  · have hk : ℵ₀ ≤ lift.{w + 1} κ := Cardinal.aleph0_le_lift.2 hκ
    have h := Cardinal.mk_iUnion_le_lift (fun x => (f x).2)
    rw [hWc] at h
    refine h.trans ?_
    refine (mul_le_mul' le_rfl (ciSup_le' fun x => (fR x).1)).trans ?_
    exact (Cardinal.mul_eq_self hk).le
  · intro p i s hs a ha
    refine Set.mem_iUnion.2 ⟨e i, (fR (e i)).2 i rfl p s ?_ a ha⟩
    exact ⟨hs.1, hs.2.trans (hq _ (Set.mem_insert_of_mem _ ⟨e i, rfl⟩))⟩

end OMA_H_S


open Cardinal OMA.S_mo_137318 in
theorem OMA.solution : type_of% @OMA.S_mo_137318.main := by
  refine ⟨?_, ?_⟩
  · intro P Q _ _ κ hκ hP hQ I hI τ hτ q0
    exact OMA_H_S.all κ hκ hP hQ hI τ hτ q0
  · intro P _ κ hκ hP I hI τ hτ
    let τ' := fun i a (r : P × PUnit.{1}) => τ i a r.1
    have hQ : ChainClosedLE PUnit.{1} κ := fun _ _ _ => ⟨PUnit.unit, fun _ _ => le_rfl⟩
    have key : ∀ (r : P) (i : I) a,
        ForcesVal τ' (r, PUnit.unit) i a ↔ ForcesVal τ r i a := by
      intro r i a
      constructor
      · intro h s hs
        obtain ⟨t, ht, m, htm, hm⟩ := h (s, PUnit.unit) ⟨hs, le_rfl⟩
        exact ⟨t.1, ht.1, m.1, htm.1, hm⟩
      · intro h s hs
        obtain ⟨t, ht, m, htm, hm⟩ := h s.1 hs.1
        exact ⟨(t, PUnit.unit), ⟨ht, le_rfl⟩, (m, PUnit.unit), ⟨htm, le_rfl⟩, hm⟩
    have hτ' : IsFunctionName τ' := by
      refine ⟨fun i r => ?_, fun i r a b h1 h2 => ?_⟩
      · obtain ⟨s, hs, a, ha⟩ := hτ.1 i r.1
        exact ⟨(s, PUnit.unit), ⟨hs, le_rfl⟩, a, (key s i a).2 ha⟩
      · exact hτ.2 i r.1 a b ((key r.1 i a).1 h1) ((key r.1 i b).1 h2)
    obtain ⟨_, _, Y, hY, hr⟩ := OMA_H_S.all κ hκ hP hQ hI τ' hτ' PUnit.unit
    refine ⟨Y, hY, fun p i s hs a ha => ?_⟩
    exact hr p i (s, PUnit.unit) ⟨hs, le_rfl⟩ a ((key s i a).2 ha)
