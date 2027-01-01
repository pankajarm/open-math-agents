import OMAStatements.S_arxiv_1806_02753_c2
import Mathlib

namespace LiouvilleN
open OMA.S_arxiv_1806_02753_c2
open scoped Classical Pointwise

/-- Number of `g ∈ E` with `f g = z`. -/
private noncomputable def cnt {G Z : Type} (E : Finset G) (f : G → Z) (z : Z) : ℕ :=
  (E.filter fun g => f g = z).card

private noncomputable def dist {G Z : Type} (E : Finset G) (f h : G → Z) : ℝ :=
  ∑ z ∈ E.image f ∪ E.image h, |(cnt E f z : ℝ) - cnt E h z|

private theorem cnt_push {G Z W : Type} (E : Finset G) (f : G → Z) (r : Z → W) (T : Finset Z)
    (hT : E.image f ⊆ T) (w : W) :
    (cnt E (fun g => r (f g)) w : ℝ) = ∑ z ∈ T.filter (fun z => r z = w), (cnt E f z : ℝ) := by
  rw [cnt, ← Nat.cast_sum, Finset.card_eq_sum_card_fiberwise (f := f) (t := T.filter fun z => r z = w)]
  · congr 1
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [cnt, Finset.filter_filter]
    congr 1
    ext g
    simp only [Finset.mem_filter] at hz ⊢
    constructor
    · rintro ⟨a, _, c⟩; exact ⟨a, c⟩
    · rintro ⟨a, c⟩; exact ⟨a, by rw [c]; exact hz.2, c⟩
  · intro g hg
    have hg' := Finset.mem_filter.1 (Finset.mem_coe.1 hg)
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hT (Finset.mem_image_of_mem _ hg'.1), hg'.2⟩)

private theorem dist_push {G Z W : Type} (E : Finset G) (f h : G → Z) (r : Z → W) :
    dist E (fun g => r (f g)) (fun g => r (h g)) ≤ dist E f h := by
  set T := E.image f ∪ E.image h with hT
  have h1 : ∀ w, |(cnt E (fun g => r (f g)) w : ℝ) - cnt E (fun g => r (h g)) w|
      ≤ ∑ z ∈ T.filter (fun z => r z = w), |(cnt E f z : ℝ) - cnt E h z| := by
    intro w
    rw [cnt_push E f r T Finset.subset_union_left, cnt_push E h r T Finset.subset_union_right,
      ← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  refine (Finset.sum_le_sum fun w _ => h1 w).trans ?_
  have h2 : ∀ z ∈ T, r z ∈ E.image (fun g => r (f g)) ∪ E.image (fun g => r (h g)) := by
    intro z hz
    rcases Finset.mem_union.1 hz with hz | hz <;> obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hz
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hg)
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hg)
  rw [Finset.sum_fiberwise_of_maps_to h2]
  exact le_rfl

/-- Drop the largest element of a finite set. -/
private noncomputable def dropMax {X : Type} [LinearOrder X] (s : Finset X) : Finset X :=
  s.filter fun a => ∃ b ∈ s, a < b

private theorem drop_insert {X : Type} [LinearOrder X] (s : Finset X) (z : X) (hz : ∀ a ∈ s, a < z) :
    dropMax (insert z s) = s := by
  ext a
  simp only [dropMax, Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | h, b, rfl | hb, hab⟩
    · exact absurd hab (lt_irrefl _)
    · exact absurd (hab.trans (hz b hb)) (lt_irrefl _)
    · exact h
    · exact h
  · exact fun h => ⟨Or.inr h, z, Or.inl rfl, hz a h⟩

private theorem smul_drop {G X : Type} [Group G] [MulAction G X] [LinearOrder X]
    (hm : ∀ g : G, StrictMono fun a : X => g • a) (g : G) (s : Finset X) (z : X)
    (hz : ∀ a ∈ s, a < z) : dropMax (g • insert z s) = g • s := by
  rw [Finset.smul_finset_insert, drop_insert]
  intro a ha
  obtain ⟨b, hb, rfl⟩ := Finset.mem_smul_finset.1 ha
  exact hm g (hz b hb)

private theorem down {G X : Type} [Group G] [MulAction G X] [LinearOrder X] [NoMaxOrder X]
    (hm : ∀ g : G, StrictMono fun a : X => g • a) (n : ℕ) (h : IsLiouville G X (n + 1)) :
    IsLiouville G X n := by
  intro ε hε F hF
  rcases isEmpty_or_nonempty X with hX | hX
  · refine ⟨{1}, by simp, fun x _ y _ => ?_⟩
    have : x = y := Subsingleton.elim _ _
    subst this
    simp [symmDiffSize, hε.le]
  obtain ⟨z, hz⟩ : ∃ z : X, ∀ x ∈ F, ∀ a ∈ x, a < z := by
    obtain ⟨M, hM⟩ := (F.biUnion id).exists_le
    obtain ⟨z, hz⟩ := exists_gt M
    exact ⟨z, fun x hx a ha => (hM a (Finset.mem_biUnion.2 ⟨x, hx, ha⟩)).trans_lt hz⟩
  obtain ⟨E, hE, hE'⟩ := h ε hε (F.image (insert z)) (by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    rw [Finset.card_insert_of_notMem (fun h => lt_irrefl _ (hz y hy z h)), hF y hy])
  refine ⟨E, hE, fun x hx y hy => le_trans ?_
    (hE' _ (Finset.mem_image_of_mem _ hx) _ (Finset.mem_image_of_mem _ hy))⟩
  have := dist_push E (fun g : G => g • insert z x) (fun g : G => g • insert z y) dropMax
  simp only [smul_drop hm _ x z (hz x hx), smul_drop hm _ y z (hz y hy)] at this
  unfold dist cnt at this
  refine le_of_eq_of_le ?_ (this.trans_eq ?_) <;> (unfold symmDiffSize mult; congr!)

private theorem amen {G X : Type} [Group G] [MulAction G X] (ha : Amenable G)
    (ht : StronglyTransitive G X) (n : ℕ) : IsLiouville G X n := by
  intro ε hε F hF
  rcases F.eq_empty_or_nonempty with rfl | ⟨x0, hx0⟩
  · exact ⟨{1}, by simp, by simp⟩
  have hk : ∀ x : Finset X, ∃ k : G, x ∈ F → k • x0 = x := by
    intro x
    by_cases hx : x ∈ F
    · obtain ⟨k, hk⟩ := ht x0 x (by rw [hF _ hx0, hF _ hx])
      exact ⟨k, fun _ => hk⟩
    · exact ⟨1, fun h => absurd h hx⟩
  choose k hk using hk
  obtain ⟨E, hE, hE'⟩ := ha (ε / 2) (by positivity) (F.image k)
  refine ⟨E, hE, fun x hx y hy => ?_⟩
  set A := E.image (fun g => g * k x)
  set B := E.image (fun g => g * k y)
  have hc : ∀ w ∈ F, ∀ z, mult E w z = ((E.image (fun g => g * k w)).filter fun h => h • x0 = z).card := by
    intro w hw z
    rw [mult, Finset.filter_image, Finset.card_image_of_injective _ (mul_left_injective _)]
    congr 1
    ext g
    simp only [Finset.mem_filter, mul_smul, hk w hw]
  have h1 : ∀ z, |(mult E x z : ℝ) - mult E y z| ≤ (((symmDiff A B).filter fun h => h • x0 = z).card : ℝ) := by
    intro z
    rw [hc x hx, hc y hy, abs_sub_le_iff]
    have e1 : ∀ A B : Finset G, ((A.filter fun h => h • x0 = z).card : ℝ) -
        (B.filter fun h => h • x0 = z).card ≤ (((symmDiff A B).filter fun h => h • x0 = z).card : ℝ) := by
      intro A B
      rw [sub_le_iff_le_add]
      norm_cast
      refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
      intro h
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_symmDiff]
      tauto
    exact ⟨e1 A B, by have := e1 B A; rwa [symmDiff_comm] at this⟩
  have h2 : symmDiffSize E x y ≤ ((symmDiff A B).card : ℝ) := by
    refine (Finset.sum_le_sum fun z _ => h1 z).trans ?_
    rw [← Nat.cast_sum]
    norm_cast
    exact (Finset.sum_card_fiberwise_eq_card_filter _ _ _).le.trans (Finset.card_filter_le _ _)
  have h3 : (symmDiff A B).card ≤ (symmDiff A E).card + (symmDiff B E).card := by
    refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
    intro h
    simp only [Finset.mem_union, Finset.mem_symmDiff]
    tauto
  have h4 := hE' _ (Finset.mem_image_of_mem k hx)
  have h5 := hE' _ (Finset.mem_image_of_mem k hy)
  have h6 : ((symmDiff A B).card : ℝ) ≤ (symmDiff A E).card + (symmDiff B E).card := by exact_mod_cast h3
  linarith

private theorem finitary {G X : Type} [Group G] [MulAction G X]
    (h : ∀ σ : Equiv.Perm X, {a | σ a ≠ a}.Finite → ∃ g : G, ∀ a, g • a = σ a) (n : ℕ) :
    IsLiouville G X n := by
  intro ε hε F hF
  set Y : Finset X := F.biUnion id with hY
  have hs : ∀ σ : Equiv.Perm Y, ∃ g : G, ∀ a, g • a = Equiv.Perm.ofSubtype σ a := fun σ =>
    h _ (Y.finite_toSet.subset fun a ha => by
      by_contra hn
      exact ha (Equiv.Perm.ofSubtype_apply_of_not_mem σ hn))
  choose g hg using hs
  have gi : Function.Injective g := by
    intro σ τ e
    refine Equiv.Perm.ofSubtype_injective (Equiv.ext fun a => ?_)
    rw [← hg, ← hg, e]
  have sm : ∀ σ : Equiv.Perm Y, ∀ x : Finset X, g σ • x = x.image (Equiv.Perm.ofSubtype σ) := by
    intro σ x
    ext a
    simp only [Finset.mem_smul_finset, Finset.mem_image, hg]
  refine ⟨Finset.univ.image g, Finset.univ_nonempty.image _, fun x hx y hy => ?_⟩
  have hsub : ∀ w ∈ F, ∀ a ∈ w, a ∈ Y := fun w hw a ha => Finset.mem_biUnion.2 ⟨w, hw, ha⟩
  -- a permutation of `Y` that maps `x` onto `y`
  obtain ⟨τ, hτ⟩ : ∃ τ : Equiv.Perm Y, x.image (Equiv.Perm.ofSubtype τ) = y := by
    have hc : ∀ w ∈ F, Fintype.card {a : Y // (a : X) ∈ w} = n := by
      intro w hw
      rw [← hF w hw, ← Fintype.card_coe w]
      exact Fintype.card_congr ⟨fun a => ⟨a.1.1, a.2⟩, fun a => ⟨⟨a.1, hsub w hw _ a.2⟩, a.2⟩,
        fun _ => rfl, fun _ => rfl⟩
    let e : {a : Y // (a : X) ∈ x} ≃ {a : Y // (a : X) ∈ y} :=
      Fintype.equivOfCardEq (by rw [hc x hx, hc y hy])
    refine ⟨e.extendSubtype, Finset.eq_of_subset_of_card_le ?_ ?_⟩
    · intro b hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
      rw [Equiv.Perm.ofSubtype_apply_of_mem _ (hsub x hx a ha)]
      exact e.extendSubtype_mem ⟨a, hsub x hx a ha⟩ ha
    · rw [Finset.card_image_of_injective _ (Equiv.injective _), hF x hx, hF y hy]
  have hcount : ∀ z, mult (Finset.univ.image g) x z = mult (Finset.univ.image g) y z := by
    intro z
    have e : ∀ w, mult (Finset.univ.image g) w z =
        (Finset.univ.filter fun σ : Equiv.Perm Y => w.image (Equiv.Perm.ofSubtype σ) = z).card := by
      intro w
      rw [mult, Finset.filter_image, Finset.card_image_of_injective _ gi]
      simp only [sm]
    rw [e, e]
    symm
    refine Finset.card_bij (fun σ _ => σ * τ) ?_ (fun σ _ ρ _ h => mul_right_cancel h) ?_
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      rw [map_mul, Equiv.Perm.coe_mul, ← Finset.image_image, hτ, hσ]
    · intro ρ hρ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
      refine ⟨ρ * τ⁻¹, ?_, by group⟩
      rw [← hτ, Finset.image_image, ← Equiv.Perm.coe_mul, ← map_mul, inv_mul_cancel_right, hρ]
  have : symmDiffSize (Finset.univ.image g) x y = 0 :=
    Finset.sum_eq_zero fun z _ => by rw [hcount]; simp
  rw [this]; positivity

end LiouvilleN

open LiouvilleN in
theorem OMA.solution : type_of% @OMA.S_arxiv_1806_02753_c2.main := by
  intro G X _ _
  refine ⟨fun {_ _} hm m n hmn h => ?_, amen, finitary⟩
  induction hmn with
  | refl => exact h
  | step _ ih => exact ih (down hm _ h)
