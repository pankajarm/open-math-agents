import OMAStatements.S_mo_433157_c2
import Mathlib

namespace OMA.S_mo_433157_c2
namespace P6
lemma unb (A : Type) [SemilatticeSup A] (htop : ¬ ∃ t : A, ∀ x : A, x ≤ t) :
    ∃ W : Set A, IsChain (· ≤ ·) W ∧ W.IsWF ∧ ∀ a : A, ¬ ∀ w ∈ W, w ≤ a := by
  let C := {s : Set A // IsChain (· ≤ ·) s ∧ s.IsWF}
  let R : C → C → Prop := fun s t =>
    s.val ⊆ t.val ∧ ∀ x ∈ s.val, ∀ y ∈ t.val, y < x → y ∈ s.val
  have tr : ∀ {s t u : C}, R s t → R t u → R s u := by
    intro s t u h k
    exact ⟨h.1.trans k.1, fun x hx y hy l =>
      h.2 x hx y (k.2 x (h.1 hx) y hy l) l⟩
  have bound : ∀ d : Set C, IsChain R d → ∃ u, ∀ s ∈ d, R s u := by
    intro d hd
    let U : Set A := {x | ∃ s ∈ d, x ∈ s.val}
    have cmp : ∀ s ∈ d, ∀ t ∈ d, R s t ∨ R t s := by
      intro s hs t ht
      by_cases e : s = t
      · subst t
        exact Or.inl ⟨Set.Subset.rfl, fun _ _ _ hy _ => hy⟩
      exact hd hs ht e
    have closed : ∀ s ∈ d, ∀ x ∈ s.val, ∀ y ∈ U, y < x → y ∈ s.val := by
      rintro s hs x hx y ⟨t, ht, hy⟩ l
      rcases cmp s hs t ht with h | h
      · exact h.2 x hx y hy l
      · exact h.1 hy
    have chain : IsChain (· ≤ ·) U := by
      rintro x ⟨s, hs, hx⟩ y ⟨t, ht, hy⟩ ne
      rcases cmp s hs t ht with h | h
      · exact t.property.1 (h.1 hx) hy ne
      · exact s.property.1 hx (h.1 hy) ne
    have wf : U.IsWF := by
      let P : A → Prop := fun x => ∀ hx : x ∈ U,
        Acc (Subrel (· < ·) (· ∈ U)) ⟨x, hx⟩
      constructor
      rintro ⟨x, hx⟩
      obtain ⟨s, hs, hxs⟩ := show ∃ s ∈ d, x ∈ s.val from hx
      suffices P x from this hx
      refine Set.WellFoundedOn.induction (r := (· < ·)) s.property.2 hxs (P := P) ?_
      intro z hz ih hu
      constructor
      rintro ⟨y, hy⟩ l
      exact ih y (closed s hs z hz y hy l) l hy
    exact ⟨⟨U, chain, wf⟩, fun s hs =>
      ⟨fun _ hx => ⟨s, hs, hx⟩, closed s hs⟩⟩
  obtain ⟨m, hm⟩ := exists_maximal_of_chains_bounded bound tr
  refine ⟨m.val, m.property.1, m.property.2, ?_⟩
  intro a ha
  apply htop
  refine ⟨a, fun b => ?_⟩
  have upper : ∀ x ∈ m.val, x ≤ a ⊔ b :=
    fun x hx => (ha x hx).trans le_sup_left
  let t : C := ⟨insert (a ⊔ b) m.val,
    m.property.1.insert (fun x hx _ => Or.inr (upper x hx)),
    Set.isWF_insert.mpr m.property.2⟩
  have ext : R m t := by
    refine ⟨Set.subset_insert _ _, ?_⟩
    intro x hx y hy l
    rcases Set.mem_insert_iff.mp hy with e | h
    · subst y
      exact (not_lt_of_ge (upper x hx) l).elim
    exact h
  exact le_sup_right.trans (ha _ ((hm t ext).1 (Set.mem_insert _ _)))

section
variable {A : Type} [Lattice A]

lemma t_0 {f : A → A} {a : A} : a ∈ tower f a := fun _ h0 _ _ => h0
lemma t_f {f : A → A} {a x : A} (h : x ∈ tower f a) : f x ∈ tower f a := fun S h0 h1 h2 => h1 _ (h S h0 h1 h2)
lemma t_l {f : A → A} {a : A} {T : Set A} (h : T ⊆ tower f a) (hne : T.Nonempty) {s : A} (hs : IsLUB T s) : s ∈ tower f a :=
  fun S h0 h1 h2 => h2 T (fun _ ht => h ht S h0 h1 h2) hne s hs
lemma t_ind {f : A → A} {a : A} (p : A → Prop) (h0 : p a) (h1 : ∀ x ∈ tower f a, p x → p (f x))
    (h2 : ∀ T ⊆ tower f a, T.Nonempty → (∀ t ∈ T, p t) → ∀ s, IsLUB T s → p s) : ∀ x ∈ tower f a, p x := by
  intro x hx
  exact (hx {y | y ∈ tower f a ∧ p y} ⟨t_0, h0⟩ (fun y hy => ⟨t_f hy.1, h1 y hy.1 hy.2⟩)
    (fun T hT hne s hs => ⟨t_l (fun t ht => (hT ht).1) hne hs, h2 T (fun t ht => (hT ht).1) hne (fun t ht => (hT ht).2) s hs⟩)).2
lemma t_ge {f : A → A} {a : A} (hf : Monotone f) (h0 : a ≤ f a) : ∀ x ∈ tower f a, a ≤ x :=
  t_ind _ le_rfl (fun _ _ h => h0.trans (hf h)) (fun _ _ ⟨t, ht⟩ h s hs => (h t ht).trans (hs.1 ht))

variable {f : A → A} {a : A} (hf : Monotone f) (h0 : a ≤ f a)
include hf h0
lemma t_le : ∀ x ∈ tower f a, x ≤ f x :=
  t_ind _ h0 (fun _ _ h => hf h) (fun _ _ _ h s hs => hs.2 fun t ht => (h t ht).trans (hf (hs.1 ht)))

lemma t_A (c : A) (hcm : c ∈ tower f a) (hc : ∀ x ∈ tower f a, x < c → f x ≤ c) : ∀ x ∈ tower f a, x ≤ c ∨ f c ≤ x := by
  apply t_ind
  · exact Or.inl (t_ge hf h0 c hcm)
  · rintro x hx (h | h)
    · rcases h.lt_or_eq with h | h
      · exact Or.inl (hc x hx h)
      · exact Or.inr (by rw [h])
    · exact Or.inr (h.trans (t_le hf h0 x hx))
  · intro T _ _ h s hs
    by_cases h1 : ∀ t ∈ T, t ≤ c
    · exact Or.inl (hs.2 h1)
    · push Not at h1
      obtain ⟨t, ht, h2⟩ := h1
      exact Or.inr (((h t ht).resolve_left h2).trans (hs.1 ht))

lemma t_B : ∀ c ∈ tower f a, ∀ x ∈ tower f a, x < c → f x ≤ c := by
  apply t_ind
  · intro x hx hlt
    exact absurd hlt (not_lt_of_ge (t_ge hf h0 x hx))
  · intro c hcc h x hx hlt
    rcases t_A hf h0 c hcc h x hx with h1 | h1
    · exact hf h1
    · exact absurd hlt (not_lt_of_ge h1)
  · intro T hT _ h s hs x hx hlt
    have h1 : ¬ ∀ t ∈ T, t ≤ x := fun h1 => absurd hlt (not_lt_of_ge (hs.2 h1))
    push Not at h1
    obtain ⟨t, ht, h2⟩ := h1
    rcases t_A hf h0 t (hT ht) (h t ht) x hx with h3 | h3
    · exact (h t ht x hx (lt_of_le_of_ne h3 fun e => h2 e.ge)).trans (hs.1 ht)
    · exact absurd ((t_le hf h0 t (hT ht)).trans h3) h2

lemma t_lt_f (c : A) (hc : c ∈ tower f a) (x : A) (hx : x ∈ tower f a) (h : x < f c) : x ≤ c :=
  (t_A hf h0 c hc (t_B hf h0 c hc) x hx).resolve_right (not_le_of_gt h)

lemma t_chain : IsChain (· ≤ ·) (tower f a) := by
  intro x hx y hy _
  rcases t_A hf h0 y hy (t_B hf h0 y hy) x hx with h | h
  · exact Or.inl h
  · exact Or.inr ((t_le hf h0 y hy).trans h)

lemma t_wf : (tower f a).IsWF := by
  have key : ∀ x ∈ tower f a, ∀ hx : x ∈ tower f a, Acc (Subrel (· < ·) (· ∈ tower f a)) ⟨x, hx⟩ := by
    apply t_ind
    · intro hx
      constructor
      rintro ⟨y, hy⟩ l
      exact absurd (show y < a from l) (not_lt_of_ge (t_ge hf h0 y hy))
    · intro c hc h hx
      constructor
      rintro ⟨y, hy⟩ l
      rcases (t_lt_f hf h0 c hc y hy l).lt_or_eq with h1 | h1
      · exact (h hc).inv h1
      · subst h1; exact h hy
    · intro T hT _ h s hs hx
      constructor
      rintro ⟨y, hy⟩ l
      have h1 : ¬ ∀ t ∈ T, t ≤ y := fun h1 => absurd (show y < s from l) (not_lt_of_ge (hs.2 h1))
      push Not at h1
      obtain ⟨t, ht, h2⟩ := h1
      refine (h t ht (hT ht)).inv (show y < t from ?_)
      rcases (t_chain hf h0).total hy (hT ht) with h3 | h3
      · exact lt_of_le_of_ne h3 fun e => h2 e.ge
      · exact absurd h3 h2
  constructor
  rintro ⟨x, hx⟩
  exact key x hx hx

lemma t_fix {s : A} (hs : IsLUB (tower f a) s) : f s = s :=
  have h := t_l Set.Subset.rfl ⟨a, t_0⟩ hs
  le_antisymm (hs.1 (t_f h)) (t_le hf h0 s h)
end

lemma gap {A : Type} [Lattice A] (C D : Set A) (hC : IsChain (· ≤ ·) C) (wC : C.IsWF)
    (hD : IsChain (· ≤ ·) D) (wD : ∀ S ⊆ D, S.Nonempty → ∃ m ∈ S, ∀ d ∈ S, d ≤ m)
    (cd : ∀ c ∈ C, ∀ d ∈ D, c ≤ d) (no : ∀ x, (∀ c ∈ C, c ≤ x) → (∀ d ∈ D, x ≤ d) → False) :
    ∃ f : A → A, Monotone f ∧ ∀ x, f x ≠ x := by
  classical
  have ex : ∀ x, ∃ y, (y ∈ C ∧ ¬ y ≤ x ∧ ∀ c ∈ C, ¬ c ≤ x → y ≤ c) ∨
      ((∀ c ∈ C, c ≤ x) ∧ y ∈ D ∧ ¬ x ≤ y ∧ ∀ d ∈ D, ¬ x ≤ d → d ≤ y) := by
    intro x
    by_cases h : ∀ c ∈ C, c ≤ x
    · have h1 : ¬ ∀ d ∈ D, x ≤ d := fun h1 => no x h h1
      push Not at h1
      obtain ⟨d, hd, h2⟩ := h1
      obtain ⟨m, hm, h3⟩ := wD {d ∈ D | ¬ x ≤ d} (fun _ h => h.1) ⟨d, hd, h2⟩
      exact ⟨m, Or.inr ⟨h, hm.1, hm.2, fun d hd h => h3 d ⟨hd, h⟩⟩⟩
    · push Not at h
      obtain ⟨c, hc, h2⟩ := h
      have wS : ({c ∈ C | ¬ c ≤ x} : Set A).IsWF := wC.mono fun _ h => h.1
      have hne : ({c ∈ C | ¬ c ≤ x} : Set A).Nonempty := ⟨c, hc, h2⟩
      have hm := wS.min_mem hne
      refine ⟨wS.min hne, Or.inl ⟨hm.1, hm.2, fun c hc h => ?_⟩⟩
      rcases hC.total hm.1 hc with h3 | h3
      · exact h3
      · rcases h3.lt_or_eq with h4 | h4
        · exact absurd h4 (wS.not_lt_min hne ⟨hc, h⟩)
        · exact h4.ge
  choose f hf using ex
  refine ⟨f, fun x x' hx => ?_, fun x h => ?_⟩
  · rcases hf x with h | h <;> rcases hf x' with h' | h'
    · exact h.2.2 _ h'.1 fun h1 => h'.2.1 (h1.trans hx)
    · exact cd _ h.1 _ h'.2.1
    · exact absurd ((h.1 _ h'.1).trans hx) h'.2.1
    · exact h'.2.2.2 _ h.2.1 fun h1 => h.2.2.1 (hx.trans h1)
  · rcases hf x with h' | h'
    · rw [h] at h'; exact h'.2.1 le_rfl
    · rw [h] at h'; exact h'.2.2.1 le_rfl

lemma davis {A : Type} [Lattice A] (S : Set A) (hS : ¬ ∃ s, IsLUB S s) : ∃ f : A → A, Monotone f ∧ ∀ x, f x ≠ x := by
  letI : SemilatticeSup {x : A // x ∈ lowerBounds (upperBounds S)} :=
    Subtype.semilatticeSup (by intro x y hx hy u hu; exact sup_le (hx hu) (hy hu))
  obtain ⟨W, w1, w2, w3⟩ := unb {x : A // x ∈ lowerBounds (upperBounds S)} (by
    rintro ⟨t, ht⟩
    refine hS ⟨t.1, fun s hs => ht ⟨s, fun u hu => hu hs⟩, t.2⟩)
  let C : Set A := Subtype.val '' W
  have noC : ¬ ∃ m, IsLUB C m := by
    rintro ⟨m, hm⟩
    have hmL : m ∈ lowerBounds (upperBounds S) := by
      intro u hu
      exact hm.2 (by rintro _ ⟨c, _, rfl⟩; exact c.2 hu)
    exact w3 ⟨m, hmL⟩ fun w hw => hm.1 ⟨w, hw, rfl⟩
  letI : SemilatticeInf {x : A // x ∈ upperBounds C} :=
    Subtype.semilatticeInf (by intro x y hx hy c hc; exact le_inf (hx hc) (hy hc))
  obtain ⟨V, v1, v2, v3⟩ := unb {x : A // x ∈ upperBounds C}ᵒᵈ (by
    rintro ⟨t, ht⟩
    exact noC ⟨(OrderDual.ofDual t).1, (OrderDual.ofDual t).2, fun u hu => ht (OrderDual.toDual ⟨u, hu⟩)⟩)
  let D : Set A := (fun v : {x : A // x ∈ upperBounds C}ᵒᵈ => (OrderDual.ofDual v).1) '' V
  refine gap C D ?_ ?_ ?_ ?_ ?_ ?_
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _
    exact w1.total ha hb
  · rw [Set.isWF_iff_no_descending_seq]
    intro g hg hgC
    choose h h1 h2 using hgC
    refine (Set.isWF_iff_no_descending_seq.1 w2) h (fun m n hmn => ?_) h1
    change (h n).1 < (h m).1
    rw [h2, h2]; exact hg hmn
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _
    exact (v1.total ha hb).symm
  · intro S hS hne
    have wS : ({v ∈ V | (OrderDual.ofDual v).1 ∈ S} : Set _).IsWF := v2.mono fun _ h => h.1
    obtain ⟨d, hd⟩ := hne
    obtain ⟨v, hv, rfl⟩ := hS hd
    have hm := wS.min_mem ⟨v, hv, hd⟩
    refine ⟨_, hm.2, fun d' hd' => ?_⟩
    obtain ⟨v', hv', rfl⟩ := hS hd'
    rcases v1.total hm.1 hv' with h3 | h3
    · exact h3
    · rcases h3.lt_or_eq with h4 | h4
      · exact absurd h4 (wS.not_lt_min ⟨v, hv, hd⟩ ⟨hv', hd'⟩)
      · exact le_of_eq (congrArg (fun v => (OrderDual.ofDual v).1) h4)
  · rintro c hc _ ⟨v, hv, rfl⟩
    exact (OrderDual.ofDual v).2 hc
  · intro x h1 h2
    exact v3 (OrderDual.toDual ⟨x, h1⟩) fun v hv => h2 _ ⟨v, hv, rfl⟩
end P6
end OMA.S_mo_433157_c2

open OMA.S_mo_433157_c2

theorem OMA.solution : type_of% @OMA.S_mo_433157_c2.main := by
  refine ⟨fun A _ => ⟨fun h S => ?_, fun h f hf => ?_⟩, fun A _ f a hf h0 ha =>
    ⟨P6.t_0, P6.t_chain hf ha, P6.t_wf hf ha, fun x hx => ⟨lt_of_le_of_ne (P6.t_le hf ha x hx) (h0 x).symm, P6.t_f hx⟩, ?_⟩⟩
  · by_contra hS
    obtain ⟨f, hf, h0⟩ := P6.davis S hS
    obtain ⟨x, hx⟩ := h f hf
    exact h0 x hx
  · obtain ⟨a, ha⟩ := h ∅
    have ha' : a ≤ f a := ha.2 (by simp)
    obtain ⟨s, hs⟩ := h (tower f a)
    exact ⟨s, P6.t_fix hf ha' hs⟩
  · rintro ⟨s, hs⟩
    exact h0 s (P6.t_fix hf ha hs)
