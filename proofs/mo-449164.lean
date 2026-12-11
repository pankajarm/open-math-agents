import OMAStatements.S_mo_449164
import Mathlib

namespace W270E
open Finset OMA.S_mo_449164
open scoped Classical

lemma card_sup {α : Type*} [Fintype α] (U : Finset α) :
    (univ.filter (fun B : Finset α => U ⊆ B)).card = 2 ^ (Fintype.card α - U.card) := by
  rw [← card_compl, ← card_powerset]
  apply card_nbij' (fun B => B \ U) (fun C => C ∪ U)
  · intro B _
    simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_subset]
    intro x hx
    rw [mem_sdiff] at hx
    exact mem_compl.2 hx.2
  · intro C _
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    exact subset_union_right
  · intro B hB
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hB
    exact sdiff_union_of_subset hB
  · intro C hC
    simp only [coe_powerset, Set.mem_powerset_iff, coe_subset] at hC
    apply union_sdiff_cancel_right
    rw [disjoint_left]
    intro x hx hxU
    exact (mem_compl.1 (hC hx)) hxU

lemma IE {α : Type*} [Fintype α] (F : Finset (Finset α)) :
    ((univ.filter fun B : Finset α => ∀ A ∈ F, ¬ A ⊆ B).card : ℤ) = countSum F := by
  unfold countSum
  have h1 : ∀ T ∈ F.powerset, (-1:ℤ) ^ T.card * 2 ^ (Fintype.card α - (T.biUnion id).card) =
      ∑ B : Finset α, if T.biUnion id ⊆ B then (-1:ℤ) ^ T.card else 0 := by
    intro T _
    rw [← sum_filter, sum_const, card_sup, nsmul_eq_mul, mul_comm]
    push_cast; rfl
  rw [sum_congr rfl h1, sum_comm, card_eq_sum_ones, Nat.cast_sum, sum_filter]
  apply sum_congr rfl
  intro B _
  have hP : F.powerset.filter (fun T => T.biUnion id ⊆ B) = (F.filter (· ⊆ B)).powerset := by
    ext T
    simp only [mem_filter, mem_powerset, biUnion_subset, id]
    constructor
    · rintro ⟨h1, h2⟩ A hA; exact mem_filter.2 ⟨h1 hA, h2 A hA⟩
    · intro h; exact ⟨fun A hA => (mem_filter.1 (h hA)).1, fun A hA => (mem_filter.1 (h hA)).2⟩
  rw [← sum_filter, hP, sum_powerset_neg_one_pow_card]
  by_cases h : ∀ A ∈ F, ¬ A ⊆ B
  · rw [if_pos h, if_pos]
    · simp
    · rw [filter_eq_empty_iff]; exact h
  · rw [if_neg h, if_neg]
    push Not at h
    obtain ⟨A, hA, hAB⟩ := h
    intro he
    have : A ∈ F.filter (· ⊆ B) := mem_filter.2 ⟨hA, hAB⟩
    rw [he] at this; simp at this

end W270E

namespace W270E
open Finset OMA.S_mo_449164
open scoped Classical

lemma minorModel_map {U V V' : Type*} {p : U → U → Prop} {h : V → V → Prop}
    {h' : V' → V' → Prop} (σ : V → V') (hσ : Function.Injective σ)
    (hh : ∀ x y, h x y → h' (σ x) (σ y)) : minorModel p h → minorModel p h' := by
  rintro ⟨b, hne, hdisj, hconn, hedge⟩
  refine ⟨fun i => σ '' b i, fun i => (hne i).image σ, ?_, ?_, ?_⟩
  · intro i j hij
    exact (Set.disjoint_image_iff hσ).mpr (hdisj i j hij)
  · rintro i _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (hconn i x hx y hy).lift σ (fun v w hvw =>
      ⟨Set.mem_image_of_mem σ hvw.1, Set.mem_image_of_mem σ hvw.2.1, hh v w hvw.2.2⟩)
  · intro i j hij
    obtain ⟨x, hx, y, hy, hxy⟩ := hedge i j hij
    exact ⟨σ x, Set.mem_image_of_mem σ hx, σ y, Set.mem_image_of_mem σ hy, hh x y hxy⟩

lemma obstructed_of {m n : ℕ} {A B : Finset (Edge m n)} (σ : Vertex m n → Vertex m n)
    (hσ : Function.Injective σ) (hh : ∀ x y, adj A x y → adj B (σ x) (σ y)) :
    obstructed A → obstructed B := by
  rintro (h | h)
  · exact Or.inl (minorModel_map σ hσ hh h)
  · exact Or.inr (minorModel_map σ hσ hh h)

lemma obstructed_mono {m n : ℕ} {A B : Finset (Edge m n)} (hAB : A ⊆ B) :
    obstructed A → obstructed B := by
  apply obstructed_of id Function.injective_id
  rintro (i | j) (i' | j') h
  · exact h
  · exact hAB h
  · exact hAB h
  · exact h

lemma obstructed_map {m n : ℕ} (g : Relabel m n) {A : Finset (Edge m n)} :
    obstructed A → obstructed (A.map (rename m n g).toEmbedding) := by
  apply obstructed_of (Equiv.sumCongr g.1 g.2) (Equiv.injective _)
  rintro (i | j) (i' | j') h
  · exact h
  · exact mem_map_of_mem (rename m n g).toEmbedding (a := (i, j')) h
  · exact mem_map_of_mem (rename m n g).toEmbedding (a := (i', j)) h
  · exact h

lemma map_one_eq {m n : ℕ} (A : Finset (Edge m n)) :
    A.map (rename m n 1).toEmbedding = A := by
  rw [map_one]; ext e; simp; rfl

lemma exists_min {m n : ℕ} (B : Finset (Edge m n)) (hB : obstructed B) :
    ∃ A ⊆ B, minimalObstruction A := by
  obtain ⟨A, hA, hmin⟩ := (B.powerset.filter obstructed).exists_min_image card
    ⟨B, mem_filter.2 ⟨mem_powerset_self B, hB⟩⟩
  refine ⟨A, mem_powerset.1 (mem_filter.1 hA).1, (mem_filter.1 hA).2, fun C hC hCo => ?_⟩
  have := hmin C (mem_filter.2 ⟨mem_powerset.2 (hC.subset.trans
    (mem_powerset.1 (mem_filter.1 hA).1)), hCo⟩)
  exact absurd (card_lt_card hC) (not_lt.2 this)

lemma part1 {m n : ℕ} (B : Finset (Edge m n)) : admissible B ↔ ¬ obstructed B := by
  constructor
  · intro hadm hob
    obtain ⟨A, hAB, hA⟩ := exists_min B hob
    apply hadm A _ hAB
    unfold forbidden
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨1, A, hA, (map_one_eq A).symm⟩
  · intro hno A hA hAB
    unfold forbidden at hA
    simp only [mem_filter, mem_univ, true_and] at hA
    obtain ⟨g, A0, hA0, rfl⟩ := hA
    exact hno (obstructed_mono hAB (obstructed_map g hA0.1))

end W270E

namespace W270E
open Finset OMA.S_mo_449164
open scoped Classical

lemma part2 (m n : ℕ) : (((Finset.univ.filter fun B : Finset (Edge m n) => ¬ obstructed B).card : ℤ) =
      countSum (forbidden m n)) := by
  rw [← IE (forbidden m n)]
  congr 2
  ext B
  simp only [mem_filter, mem_univ, true_and]
  exact (part1 B).symm

lemma map_inv_map {m n : ℕ} (g : Relabel m n) (B : Finset (Edge m n)) :
    (B.map (rename m n g).toEmbedding).map (rename m n g⁻¹).toEmbedding = B := by
  ext e; simp [mem_map_equiv, map_inv, Equiv.Perm.inv_def]

lemma adm_map {m n : ℕ} (g : Relabel m n) {B : Finset (Edge m n)} (h : admissible B) :
    admissible (B.map (rename m n g).toEmbedding) := by
  rw [part1] at h ⊢
  intro ho
  exact h (map_inv_map g B ▸ obstructed_map g⁻¹ ho)

abbrev Adm (m n : ℕ) := {B : Finset (Edge m n) // admissible B}

def act (m n : ℕ) : MulAction (Relabel m n) (Adm m n) where
  smul g B := ⟨B.1.map (rename m n g).toEmbedding, adm_map g B.2⟩
  one_smul B := Subtype.ext (map_one_eq B.1)
  mul_smul g h B := Subtype.ext (by
    change B.1.map (rename m n (g * h)).toEmbedding =
      (B.1.map (rename m n h).toEmbedding).map (rename m n g).toEmbedding
    rw [map_map]; congr 1)

lemma fixed_iff {m n : ℕ} (g : Relabel m n) (B : Finset (Edge m n))
    (hB : B.map (rename m n g).toEmbedding = B) (e : Edge m n) (k : ℕ) :
    e ∈ B → ((rename m n g) ^ k) e ∈ B := by
  intro he
  induction k with
  | zero => simpa using he
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ← hB]
    exact mem_map_of_mem _ ih

lemma fixed_cycle {m n : ℕ} (g : Relabel m n) (B : Finset (Edge m n))
    (hB : B.map (rename m n g).toEmbedding = B) (e e' : Edge m n)
    (h : Equiv.Perm.SameCycle (rename m n g) e e') : e ∈ B → e' ∈ B := by
  intro he
  obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
  rw [← hk]; exact fixed_iff g B hB e k he

lemma fix_card {m n : ℕ} (g : Relabel m n) :
    letI := act m n
    (Fintype.card (MulAction.fixedBy (Adm m n) g) : ℤ) = countSum (projected g) := by
  letI := act m n
  set q : Edge m n → EdgeOrbit g := fun e => Quotient.mk _ e with hq
  have hqeq : ∀ e e', q e = q e' ↔ Equiv.Perm.SameCycle (rename m n g) e e' := by
    intro e e'; exact Quotient.eq
  rw [← IE (projected g)]
  apply congrArg (fun k : ℕ => (k : ℤ))
  have hpre : ∀ O : Finset (EdgeOrbit g), (univ.filter fun e => q e ∈ O).image q = O := by
    intro O; ext o
    simp only [mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨e, he, rfl⟩; exact he
    · intro ho
      induction o using Quotient.inductionOn with
      | h e => exact ⟨e, ho, rfl⟩
  have hfixpre : ∀ B : Finset (Edge m n), B.map (rename m n g).toEmbedding = B →
      (univ.filter fun e => q e ∈ B.image q) = B := by
    intro B hB; ext e
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨e', he', hq'⟩
      exact fixed_cycle g B hB e' e ((hqeq e' e).1 hq') he'
    · intro he; exact ⟨e, he, rfl⟩
  have hpreFix : ∀ O : Finset (EdgeOrbit g),
      (univ.filter fun e => q e ∈ O).map (rename m n g).toEmbedding =
        univ.filter fun e => q e ∈ O := by
    intro O; ext e
    simp only [mem_map_equiv, mem_filter, mem_univ, true_and]
    have : q ((rename m n g).symm e) = q e := (hqeq _ _).2 ⟨1, by simp⟩
    rw [this]
  have hsub : ∀ (A : Finset (Edge m n)) (O : Finset (EdgeOrbit g)),
      A ⊆ (univ.filter fun e => q e ∈ O) ↔ A.image q ⊆ O := by
    intro A O
    simp only [subset_iff, mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro h _ ⟨e, he, rfl⟩; exact h he
    · intro h e he; exact h ⟨e, he, rfl⟩
  have hproj : ∀ O : Finset (EdgeOrbit g), (∀ A' ∈ projected g, ¬ A' ⊆ O) ↔
      admissible (univ.filter fun e => q e ∈ O) := by
    intro O
    unfold projected admissible
    simp only [mem_image]
    constructor
    · intro h A hA hAO
      exact h _ ⟨A, hA, rfl⟩ ((hsub A O).1 hAO)
    · rintro h _ ⟨A, hA, rfl⟩ hAO
      exact h A hA ((hsub A O).2 hAO)
  rw [← Fintype.card_subtype]
  apply Fintype.card_congr
  exact {
    toFun := fun B => ⟨B.1.1.image q, by
      have hBf' : B.1.1.map (rename m n g).toEmbedding = B.1.1 := congrArg Subtype.val B.2
      rw [hproj, hfixpre B.1.1 hBf']
      exact B.1.2⟩
    invFun := fun O => ⟨⟨univ.filter fun e => q e ∈ O.1, (hproj O.1).1 O.2⟩,
      Subtype.ext (hpreFix O.1)⟩
    left_inv := fun B => by
      have hBf' : B.1.1.map (rename m n g).toEmbedding = B.1.1 := congrArg Subtype.val B.2
      apply Subtype.ext; apply Subtype.ext
      exact hfixpre B.1.1 hBf'
    right_inv := fun O => Subtype.ext (hpre O.1) }

end W270E

open scoped Classical in
theorem OMA.solution : type_of% @OMA.S_mo_449164.main := by
  intro m n
  refine ⟨fun B => W270E.part1 B, W270E.part2 m n, ?_⟩
  letI := W270E.act m n
  refine ⟨MulAction.orbitRel (OMA.S_mo_449164.Relabel m n) (W270E.Adm m n), ?_, ?_⟩
  · intro B C
    change B ∈ MulAction.orbit _ C ↔ _
    rw [MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨g, hg⟩; exact ⟨g, congrArg Subtype.val hg⟩
    · rintro ⟨g, hg⟩; exact ⟨g, Subtype.ext hg⟩
  · rw [Nat.card_eq_fintype_card]
    have hB := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
      (G := OMA.S_mo_449164.Relabel m n) (X := W270E.Adm m n)
    have hG : Fintype.card (OMA.S_mo_449164.Relabel m n) = m.factorial * n.factorial := by
      simp [Fintype.card_prod, Fintype.card_perm]
    rw [← hG, ← Nat.cast_mul]
    convert congrArg (fun k : ℕ => (k : ℤ)) hB.symm using 1
    push_cast
    exact Finset.sum_congr rfl fun g _ => (W270E.fix_card g).symm

