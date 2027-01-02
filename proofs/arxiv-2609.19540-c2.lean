import OMAStatements.S_arxiv_2609_19540_c2
import Mathlib

namespace Peel
open OMA.S_arxiv_2609_19540_c2
open Classical

/-- First step of a peeling sequence. -/
lemma cons_mem (S : Finset Pl) (v : Pl) (t : List Pl) :
    v :: t ∈ Peelings S ↔ v ∈ S.filter (IsVertex S) ∧ t ∈ Peelings (S.erase v) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hS : {x | x ∈ v :: t} = (S : Set Pl) := by ext x; exact h2 x
    obtain ⟨hv, ht⟩ := List.nodup_cons.1 h1
    refine ⟨Finset.mem_filter.2 ⟨(h2 v).1 (by simp), hS ▸ h3 v t List.suffix_rfl⟩, ht, fun x => ?_, fun w u hu =>
      h3 w u (hu.trans (List.suffix_cons v t))⟩
    rw [Finset.mem_erase, ← h2 x, List.mem_cons]
    constructor
    · intro hx; exact ⟨fun h => hv (h ▸ hx), Or.inr hx⟩
    · rintro ⟨hx, h | h⟩
      · exact absurd h hx
      · exact h
  · rintro ⟨h0, h1, h2, h3⟩
    obtain ⟨hvS, hv⟩ := Finset.mem_filter.1 h0
    have hmem : ∀ x, x ∈ v :: t ↔ x ∈ S := by
      intro x
      rw [List.mem_cons, h2 x, Finset.mem_erase]
      by_cases hx : x = v
      · subst hx; simp [hvS]
      · simp [hx]
    refine ⟨List.nodup_cons.2 ⟨fun h => by simpa using (h2 v).1 h, h1⟩, hmem, fun w u hu => ?_⟩
    rcases List.suffix_cons_iff.1 hu with h | h
    · obtain ⟨rfl, rfl⟩ := List.cons.inj h
      have hS : {x | x ∈ w :: u} = (S : Set Pl) := by ext x; exact hmem x
      rw [hS]; exact hv
    · exact h3 w u h

lemma empty_peel : Peelings ∅ = {[]} := by
  ext l
  constructor
  · rintro ⟨-, h, -⟩
    exact List.eq_nil_iff_forall_not_mem.2 fun x hx => by simpa using (h x).1 hx
  · rintro rfl
    exact ⟨List.nodup_nil, by simp, fun v t h => by simpa using List.eq_nil_of_suffix_nil h⟩

lemma union (S : Finset Pl) (hS : S.Nonempty) :
    Peelings S = ⋃ v ∈ S.filter (IsVertex S), (List.cons v) '' Peelings (S.erase v) := by
  ext l
  simp only [Set.mem_iUnion, Set.mem_image, exists_prop]
  constructor
  · intro hl
    cases l with
    | nil => obtain ⟨x, hx⟩ := hS; exact absurd ((hl.2.1 x).2 hx) (by simp)
    | cons v t => exact ⟨v, ((cons_mem S v t).1 hl).1, t, ((cons_mem S v t).1 hl).2, rfl⟩
  · rintro ⟨v, hv, t, ht, rfl⟩
    exact (cons_mem S v t).2 ⟨hv, ht⟩

lemma fin : ∀ (n : ℕ) (S : Finset Pl), S.card = n → (Peelings S).Finite := by
  intro n
  induction n with
  | zero => intro S h; rw [Finset.card_eq_zero.1 h, empty_peel]; exact Set.finite_singleton _
  | succ n ih =>
    intro S h
    rw [union S (Finset.card_pos.1 (by omega))]
    refine Set.Finite.biUnion (Finset.finite_toSet _) fun v hv => (ih _ ?_).image _
    rw [Finset.card_erase_of_mem (Finset.mem_filter.1 hv).1, h]; rfl

lemma recursion (S : Finset Pl) (hS : S.Nonempty) :
    g S = ∑ v ∈ S.filter (IsVertex S), g (S.erase v) := by
  have hf : ∀ v, (Peelings (S.erase v)).Finite := fun v => fin _ _ rfl
  have h : Peelings S = ((S.filter (IsVertex S)).biUnion fun v => (hf v).toFinset.image (List.cons v) :
      Finset (List Pl)) := by
    rw [union S hS]; ext l; simp
  rw [g, h, Set.ncard_coe_finset, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.card_image_of_injective _ (List.cons_injective), g, Set.ncard_eq_toFinset_card _ (hf v)]
  · intro v _ w _ hvw
    rw [Function.onFun, Finset.disjoint_left]
    intro l h1 h2
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨b, _, hb⟩ := Finset.mem_image.1 h2
    exact hvw (List.cons.inj hb).1.symm

/-- A finite set lies in the convex hull of its vertices. -/
lemma sub_hull (S : Finset Pl) : (S : Set Pl) ⊆ convexHull ℝ (S.filter (IsVertex S) : Set Pl) := by
  have h1 := closure_convexHull_extremePoints (S.finite_toSet.isCompact_convexHull (𝕜 := ℝ)) (convex_convexHull ℝ _)
  have h2 : (convexHull ℝ (S : Set Pl)).extremePoints ℝ = (S.filter (IsVertex S) : Set Pl) := by
    ext x
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, IsVertex]
    exact ⟨fun h => ⟨extremePoints_convexHull_subset h, h⟩, fun h => h.2⟩
  rw [h2, (Finset.finite_toSet _).isClosed_convexHull (𝕜 := ℝ) |>.closure_eq] at h1
  rw [h1]
  exact subset_convexHull ℝ _

lemma vertex_pos (S : Finset Pl) (hS : S.Nonempty) : 0 < (S.filter (IsVertex S)).card := by
  rw [Finset.card_pos, ← Finset.coe_nonempty, ← convexHull_nonempty_iff (𝕜 := ℝ)]
  exact (Finset.coe_nonempty.2 hS).mono (sub_hull S)

lemma vertex_two (S : Finset Pl) (hS : 2 ≤ S.card) : 2 ≤ (S.filter (IsVertex S)).card := by
  by_contra hc
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1
    (le_antisymm (by omega) (vertex_pos S (Finset.card_pos.1 (by omega))))
  have h := sub_hull S
  rw [ha, Finset.coe_singleton, convexHull_singleton] at h
  have := Finset.card_le_card (show S ⊆ {a} from fun x hx => by simpa using h hx)
  simp at this; omega

lemma vertex_three (S : Finset Pl) (hg : GeneralPosition S) (hS : 3 ≤ S.card) :
    3 ≤ (S.filter (IsVertex S)).card := by
  by_contra hc
  obtain ⟨a, b, -, hab⟩ := Finset.card_eq_two.1 (le_antisymm (by omega) (vertex_two S (by omega)))
  have h := sub_hull S
  rw [hab, Finset.coe_pair] at h
  obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card_iff.1 (show 2 < S.card by omega)
  refine hg x hx y hy z hz hxy hxz hyz ?_
  have hline : Collinear ℝ (line[ℝ, a, b] : Set Pl) :=
    (collinear_iff_finrank_le_one).2 (by
      rw [← direction_affineSpan, AffineSubspace.affineSpan_coe, direction_affineSpan]
      exact collinear_iff_finrank_le_one.1 (collinear_pair ℝ a b))
  refine hline.subset ?_
  rintro w (rfl | rfl | rfl)
  · exact (convexHull_subset_affineSpan _) (h hx)
  · exact (convexHull_subset_affineSpan _) (h hy)
  · exact (convexHull_subset_affineSpan _) (h hz)

lemma gp_erase {S : Finset Pl} (h : GeneralPosition S) (v : Pl) : GeneralPosition (S.erase v) :=
  fun a ha b hb c hc => h a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) c (Finset.mem_of_mem_erase hc)

lemma erase_card {S : Finset Pl} {v : Pl} (hv : v ∈ S.filter (IsVertex S)) : (S.erase v).card = S.card - 1 :=
  Finset.card_erase_of_mem (Finset.mem_filter.1 hv).1

lemma upper : ∀ (n : ℕ) (S : Finset Pl), S.card = n → g S ≤ n.factorial := by
  intro n
  induction n with
  | zero => intro S h; rw [Finset.card_eq_zero.1 h, g, empty_peel]; simp
  | succ n ih =>
    intro S h
    rw [recursion S (Finset.card_pos.1 (by omega)), Nat.factorial_succ]
    refine (Finset.sum_le_card_nsmul _ _ _ fun v hv => ih _ (by rw [erase_card hv, h]; rfl)).trans ?_
    rw [smul_eq_mul, ← h]
    exact Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)

/-- One step of the lower bound. -/
lemma step (S : Finset Pl) (k L : ℕ) (hS : S.Nonempty) (hk : k ≤ (S.filter (IsVertex S)).card)
    (hL : ∀ v ∈ S.filter (IsVertex S), L ≤ g (S.erase v)) : k * L ≤ g S := by
  rw [recursion S hS]
  refine (Nat.mul_le_mul_right L hk).trans ?_
  rw [← smul_eq_mul]
  exact Finset.card_nsmul_le_sum _ _ _ hL

lemma low1 (S : Finset Pl) (h : S.card = 1) : 1 ≤ g S := by
  have hS : S.Nonempty := Finset.card_pos.1 (by omega)
  have := step S 1 1 hS (vertex_pos S hS) fun v hv => by
    rw [Finset.card_eq_zero.1 (show (S.erase v).card = 0 by rw [erase_card hv, h]), g, empty_peel]; simp
  simpa using this

lemma lower : ∀ (n : ℕ) (S : Finset Pl), GeneralPosition S → S.card = n + 2 → 2 * 3 ^ n ≤ g S := by
  intro n
  induction n with
  | zero =>
    intro S _ h
    exact step S 2 1 (Finset.card_pos.1 (by omega)) (vertex_two S (by omega)) fun v hv =>
      low1 _ (by rw [erase_card hv, h])
  | succ n ih =>
    intro S hg h
    have := step S 3 (2 * 3 ^ n) (Finset.card_pos.1 (by omega)) (vertex_three S hg (by omega)) fun v hv =>
      ih _ (gp_erase hg v) (by rw [erase_card hv, h]; rfl)
    calc 2 * 3 ^ (n + 1) = 3 * (2 * 3 ^ n) := by ring
      _ ≤ _ := this

end Peel

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_19540_c2.main :=
  ⟨fun S hS => Peel.recursion S hS, fun S hg hS => ⟨Peel.vertex_three S hg hS,
    Peel.lower (S.card - 2) S hg (by omega), Peel.upper _ S rfl⟩⟩
