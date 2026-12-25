import OMAStatements.S_mo_196250
import Mathlib

namespace OMA_H_S
open OMA.S_mo_196250 Cardinal

universe u

lemma obstr {P α : Type u} [Preorder P] (f : α → P)
    (h : ∀ i j : α, i ≠ j → ¬ Compatible (f i) (f j)) : ¬ HasChainCondition P (#α) := by
  intro hc
  have inj : Function.Injective f := by
    intro i j e
    by_contra hn
    exact h i j hn ⟨f i, le_refl _, e ▸ le_refl _⟩
  have := hc (Set.range f) (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    exact h i j (fun e => hne (e ▸ rfl)))
  rw [mk_range_eq f inj] at this
  exact lt_irrefl _ this

lemma compat {X : Type u} (I : ProperIdeal X) (S T : IdealForcing I) :
    letI := idealForcingPreorder I
    Compatible S T ↔ S.1 ∩ T.1 ∉ I.mem := by
  letI := idealForcingPreorder I
  constructor
  · rintro ⟨R, h1, h2⟩ h
    apply R.2
    change R.1 \ S.1 ∈ I.mem at h1
    change R.1 \ T.1 ∈ I.mem at h2
    refine I.subset_mem ?_ (I.union_mem h (I.union_mem h1 h2))
    intro x hx
    by_cases a : x ∈ S.1
    · by_cases b : x ∈ T.1
      · exact Or.inl ⟨a, b⟩
      · exact Or.inr (Or.inr ⟨hx, b⟩)
    · exact Or.inr (Or.inl ⟨hx, a⟩)
  · intro h
    refine ⟨⟨S.1 ∩ T.1, h⟩, ?_, ?_⟩
    · change (S.1 ∩ T.1) \ S.1 ∈ I.mem
      exact I.subset_mem (fun x hx => (hx.2 hx.1.1).elim) I.empty_mem
    · change (S.1 ∩ T.1) \ T.1 ∈ I.mem
      exact I.subset_mem (fun x hx => (hx.2 hx.1.2).elim) I.empty_mem

lemma bound {P Y : Type u} [Preorder P] {κ : Cardinal.{u}} (R : P → Y → Prop) (p₀ : P)
    (hc : HasChainCondition P κ) (hR : IsFunctionalForcingRel R) :
    #(PossibleValues R p₀) < κ := by
  have : ∀ y : PossibleValues R p₀, ∃ q : P, q ≤ p₀ ∧ R q y.1 := fun y => y.2
  choose q _ hq using this
  have key : ∀ a b, Compatible (q a) (q b) → a = b := by
    rintro a b ⟨r, h1, h2⟩
    exact Subtype.ext (hR.2 (hR.1 h1 (hq a)) (hR.1 h2 (hq b)))
  have inj : Function.Injective q := fun a b e =>
    key a b ⟨q a, le_refl _, e ▸ le_refl _⟩
  have := hc (Set.range q) (by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hne h
    exact hne (key a b h ▸ rfl))
  rwa [mk_range_eq q inj] at this

end OMA_H_S

open OMA.S_mo_196250 OMA_H_S Cardinal in
theorem OMA.solution : type_of% @OMA.S_mo_196250.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X I κ
    letI := idealForcingPreorder I
    refine ⟨compat I, ?_, ?_⟩
    · intro hc 𝒜 h1 h2
      let A : Set (IdealForcing I) := {s | s.1 ∈ 𝒜}
      have hA : IsForcingAntichain A := by
        intro a ha b hb hne h
        exact (compat I a b).1 h (h2 ha hb (fun e => hne (Subtype.ext e)))
      have e : #A = #𝒜 := by
        apply Cardinal.mk_congr
        exact
          { toFun := fun a => ⟨a.1.1, a.2⟩
            invFun := fun s => ⟨⟨s.1, h1 _ s.2⟩, s.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      exact e ▸ hc A hA
    · intro hs A hA
      let v : IdealForcing I → Set X := fun s => s.1
      have inj : Function.Injective v := fun a b e => Subtype.ext e
      have := hs (v '' A) (by
        rintro _ ⟨a, _, rfl⟩
        exact a.2) (by
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
        by_contra h
        exact hA ha hb (fun e => hne (e ▸ rfl)) ((compat I a b).2 h))
      exact (mk_image_eq inj).symm.trans_lt this
  · intro P _ D κ hD
    have down : ∀ a b : D, Compatible (a : P) (b : P) → Compatible a b := by
      rintro a b ⟨r, h1, h2⟩
      obtain ⟨d, hd, h⟩ := hD r
      exact ⟨⟨d, hd⟩, h.trans h1, h.trans h2⟩
    constructor
    · intro hc A hA
      have : ∀ a : A, ∃ d : D, (d : P) ≤ a.1 := by
        intro a
        obtain ⟨d, hd, h⟩ := hD a.1
        exact ⟨⟨d, hd⟩, h⟩
      choose f hf using this
      have key : ∀ a b : A, Compatible (f a) (f b) → a = b := by
        rintro a b ⟨r, h1, h2⟩
        by_contra hn
        refine hA a.2 b.2 (fun e => hn (Subtype.ext e)) ⟨r.1, ?_, ?_⟩
        · exact le_trans (show (r : P) ≤ (f a : P) from h1) (hf a)
        · exact le_trans (show (r : P) ≤ (f b : P) from h2) (hf b)
      have inj : Function.Injective f := fun a b e =>
        key a b ⟨f a, le_refl _, e ▸ le_refl _⟩
      have := hc (Set.range f) (by
        rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hne h
        exact hne (key a b h ▸ rfl))
      rwa [mk_range_eq f inj] at this
    · intro hc A hA
      have := hc (Subtype.val '' A) (by
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne h
        exact hA ha hb (fun e => hne (e ▸ rfl)) (down a b h))
      rwa [mk_image_eq Subtype.val_injective] at this
  · intro P α _ f h
    exact obstr f h
  · intro X α I S h1 h2
    letI := idealForcingPreorder I
    let f : α → IdealForcing I := fun i => ⟨S i, h1 i⟩
    refine obstr (P := IdealForcing I) f ?_
    intro i j hij h
    apply (compat I _ _).1 h
    change S i ∩ S j ∈ I.mem
    rw [(h2 i j hij).inter_eq]
    exact I.empty_mem
  · intro P Y _ κ R p₀ hc hR
    exact bound R p₀ hc hR
  · intro P Y ι _ κ lam R p₀ hc hle hreg hI hR
    refine lt_of_le_of_lt (mk_iUnion_le_sum_mk) ?_
    exact Cardinal.sum_lt_of_isRegular hreg hI (fun i => (bound (R i) p₀ hc (hR i)).trans_le hle)
  · intro M ι T μ _ hM
    letI : Preorder (LevyCollapse M ι T μ) := levyCollapsePreorder
    intro i y p
    classical
    have : ∃ m : M, p.fn i m = none := by
      by_contra h
      have hs : ∀ m, (p.fn i m).isSome := by
        intro m
        rw [Option.isSome_iff_ne_none]
        exact fun e => h ⟨m, e⟩
      have : #M ≤ #{ x : ι × M | (p.fn x.1 x.2).isSome } :=
        mk_le_of_injective (f := fun m => ⟨(i, m), hs m⟩)
          (fun a b e => (Prod.mk.inj (Subtype.ext_iff.1 e)).2)
      exact absurd (hM.trans this) (not_le.2 p.small_supp)
    obtain ⟨m, hm⟩ := this
    let g : (j : ι) → M → Option (T j) := fun j m' =>
      if h : j = i ∧ m' = m then some (h.1 ▸ y) else p.fn j m'
    have hg : g i m = some y := by
      simp [g]
    have small : #{ x : ι × M | (g x.1 x.2).isSome } < μ := by
      have sub : { x : ι × M | (g x.1 x.2).isSome } ⊆
          insert (i, m) { x : ι × M | (p.fn x.1 x.2).isSome } := by
        rintro ⟨j, m'⟩ h
        by_cases e : j = i ∧ m' = m
        · exact Or.inl (by rw [e.1, e.2])
        · right
          simpa [g, e] using h
      refine lt_of_le_of_lt ((mk_le_mk_of_subset sub).trans mk_insert_le) ?_
      exact Cardinal.add_lt_of_lt ‹_› p.small_supp (one_lt_aleph0.trans_le ‹_›)
    refine ⟨⟨g, small⟩, m, ?_, hg⟩
    intro j m' z hz
    change g j m' = some z
    have : ¬ (j = i ∧ m' = m) := by
      rintro ⟨rfl, rfl⟩
      rw [hm] at hz
      cases hz
    simp only [g, dif_neg this]
    exact hz
  · intro M ι J T μ _ hμ hJ
    letI : Preorder (LevyCollapse M ι T μ) := levyCollapsePreorder
    intro c hc
    classical
    let g : (i : ι) → M → Option (T i) := fun i m =>
      if h : ∃ j, ((c j).fn i m).isSome then (c h.choose).fn i m else none
    have small : #{ x : ι × M | (g x.1 x.2).isSome } < μ := by
      have sub : { x : ι × M | (g x.1 x.2).isSome } ⊆
          ⋃ j : J, { x : ι × M | ((c j).fn x.1 x.2).isSome } := by
        intro x hx
        by_cases h : ∃ j, ((c j).fn x.1 x.2).isSome
        · exact Set.mem_iUnion.2 h
        · simp [g, h] at hx
      refine lt_of_le_of_lt ((mk_le_mk_of_subset sub).trans mk_iUnion_le_sum_mk) ?_
      exact Cardinal.sum_lt_of_isRegular hμ hJ (fun j => (c j).small_supp)
    refine ⟨⟨g, small⟩, fun j i m y hy => ?_⟩
    change g i m = some y
    have h : ∃ j, ((c j).fn i m).isSome := ⟨j, by rw [hy]; rfl⟩
    simp only [g, dif_pos h]
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 h.choose_spec
    rw [hz]
    rcases le_total j h.choose with l | l
    · have := hc _ _ l i m y hy
      rw [hz] at this
      exact this
    · have := hc _ _ l i m z hz
      rw [hy] at this
      exact this.symm
