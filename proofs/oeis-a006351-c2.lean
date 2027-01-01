import OMAStatements.S_oeis_a006351_c2
import Mathlib

/-! Proof of oeis-a006351-c2. Part (i) is the former edition's proof upstream
(proofs/oeis-a006351.lean, @mashingaan's PR 181956 shortening @MattGaiser's PR 43569), copied in
namespace Kurkov with the statement namespace renamed; parts (ii) to (iv) are new here. -/

namespace SPN
open Finset OMA.S_oeis_a006351_c2

variable {n : ℕ}

def Lam (H : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ H, ∀ B ∈ H, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

open Classical in
noncomputable def For (S : Finset (Fin n)) : Finset (Finset (Finset (Fin n))) :=
  S.powerset.powerset.filter (fun H => (∀ A ∈ H, A.Nonempty) ∧ Lam H ∧ ∀ x ∈ S, {x} ∈ H)

open Classical in
noncomputable def Hie (S : Finset (Fin n)) : Finset (Finset (Finset (Fin n))) :=
  (For S).filter (fun H => S ∈ H)

theorem mem_For {S : Finset (Fin n)} {H : Finset (Finset (Fin n))} :
    H ∈ For S ↔ (∀ A ∈ H, A ⊆ S) ∧ (∀ A ∈ H, A.Nonempty) ∧ Lam H ∧ ∀ x ∈ S, {x} ∈ H := by
  simp only [For, mem_filter, mem_powerset]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun A hA => mem_powerset.mp (h1 hA), h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun A hA => mem_powerset.mpr (h1 A hA), h2⟩

theorem mem_Hie {S : Finset (Fin n)} {H : Finset (Finset (Fin n))} :
    H ∈ Hie S ↔ H ∈ For S ∧ S ∈ H := by
  simp only [Hie, mem_filter]

theorem Lam.mono {H H' : Finset (Finset (Fin n))} (h : Lam H) (hs : H' ⊆ H) : Lam H' :=
  fun A hA B hB => h A (hs hA) B (hs hB)

noncomputable def top (a : Fin n) (H : Finset (Finset (Fin n))) : Finset (Fin n) :=
  (H.filter (fun A => a ∈ A)).sup id

theorem top_eq {a : Fin n} {H : Finset (Finset (Fin n))} {M : Finset (Fin n)} (hM : M ∈ H)
    (ha : a ∈ M) (hmax : ∀ A ∈ H, a ∈ A → A ⊆ M) : top a H = M := by
  apply le_antisymm
  · apply Finset.sup_le
    intro A hA
    rw [mem_filter] at hA
    exact hmax A hA.1 hA.2
  · exact Finset.le_sup (f := id) (mem_filter.mpr ⟨hM, ha⟩)

theorem exists_max {S : Finset (Fin n)} {H : Finset (Finset (Fin n))} {a : Fin n}
    (hH : H ∈ For S) (ha : a ∈ S) : ∃ M ∈ H, a ∈ M ∧ ∀ A ∈ H, a ∈ A → A ⊆ M := by
  obtain ⟨_, _, hlam, hsing⟩ := mem_For.mp hH
  have hC : (H.filter (fun A => a ∈ A)).Nonempty :=
    ⟨{a}, mem_filter.mpr ⟨hsing a ha, mem_singleton_self a⟩⟩
  obtain ⟨M, hM, hMmax⟩ := exists_max_image _ card hC
  rw [mem_filter] at hM
  refine ⟨M, hM.1, hM.2, fun A hA haA => ?_⟩
  rcases hlam A hA M hM.1 with h | h | h
  · exact h
  · have hc := hMmax A (mem_filter.mpr ⟨hA, haA⟩)
    rw [eq_of_subset_of_card_le h hc]
  · exact absurd (Finset.disjoint_left.mp h haA) (not_not.mpr hM.2)

theorem top_spec {S : Finset (Fin n)} {H : Finset (Finset (Fin n))} {a : Fin n}
    (hH : H ∈ For S) (ha : a ∈ S) :
    top a H ∈ H ∧ a ∈ top a H ∧ ∀ A ∈ H, a ∈ A → A ⊆ top a H := by
  obtain ⟨M, hM, haM, hmax⟩ := exists_max hH ha
  rw [top_eq hM haM hmax]
  exact ⟨hM, haM, hmax⟩

/-- Splitting off the tree that holds the edge `a`. -/
theorem fiber_card {S : Finset (Fin n)} {a : Fin n} {B : Finset (Fin n)} (hBS : B ⊆ S)
    (haB : a ∈ B) :
    ((For S).filter (fun H => top a H = B)).card = (Hie B ×ˢ For (S \ B)).card := by
  classical
  have ha : a ∈ S := hBS haB
  apply Finset.card_nbij' (fun H => (H.filter (· ⊆ B), H.filter (· ⊆ S \ B)))
    (fun p => p.1 ∪ p.2)
  · intro H hH
    rw [mem_coe, mem_filter] at hH
    obtain ⟨hH, htop⟩ := hH
    obtain ⟨hsub, hne, hlam, hsing⟩ := mem_For.mp hH
    obtain ⟨hT, _, _⟩ := top_spec hH ha
    rw [htop] at hT
    rw [mem_coe, mem_product, mem_Hie, mem_For, mem_For]
    refine ⟨⟨⟨fun A hA => (mem_filter.mp hA).2, fun A hA => hne A (mem_filter.mp hA).1,
      hlam.mono (filter_subset _ _), fun x hx => mem_filter.mpr ⟨hsing x (hBS hx),
      singleton_subset_iff.mpr hx⟩⟩, mem_filter.mpr ⟨hT, subset_refl _⟩⟩,
      fun A hA => (mem_filter.mp hA).2, fun A hA => hne A (mem_filter.mp hA).1,
      hlam.mono (filter_subset _ _), fun x hx => mem_filter.mpr ⟨hsing x (sdiff_subset hx),
      singleton_subset_iff.mpr hx⟩⟩
  · rintro ⟨H1, H2⟩ hp
    rw [mem_coe, mem_product, mem_Hie] at hp
    obtain ⟨⟨h1, hB1⟩, h2⟩ := hp
    obtain ⟨hsub1, hne1, hlam1, hsing1⟩ := mem_For.mp h1
    obtain ⟨hsub2, hne2, hlam2, hsing2⟩ := mem_For.mp h2
    have hU : H1 ∪ H2 ∈ For S := by
      rw [mem_For]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro A hA
        rcases mem_union.mp hA with hA | hA
        · exact (hsub1 A hA).trans hBS
        · exact (hsub2 A hA).trans sdiff_subset
      · intro A hA
        rcases mem_union.mp hA with hA | hA
        · exact hne1 A hA
        · exact hne2 A hA
      · intro A hA C hC
        rcases mem_union.mp hA with hA | hA <;> rcases mem_union.mp hC with hC | hC
        · exact hlam1 A hA C hC
        · right; right
          exact Finset.disjoint_of_subset_left (hsub1 A hA)
            (Finset.disjoint_of_subset_right (hsub2 C hC) disjoint_sdiff)
        · right; right
          exact Finset.disjoint_of_subset_right (hsub1 C hC)
            (Finset.disjoint_of_subset_left (hsub2 A hA) sdiff_disjoint)
        · exact hlam2 A hA C hC
      · intro x hx
        by_cases hxB : x ∈ B
        · exact mem_union_left _ (hsing1 x hxB)
        · exact mem_union_right _ (hsing2 x (mem_sdiff.mpr ⟨hx, hxB⟩))
    rw [mem_coe, mem_filter]
    refine ⟨hU, top_eq (mem_union_left _ hB1) haB ?_⟩
    intro A hA haA
    rcases mem_union.mp hA with hA | hA
    · exact hsub1 A hA
    · exact absurd haB (mem_sdiff.mp (hsub2 A hA haA)).2
  · intro H hH
    rw [mem_coe, mem_filter] at hH
    obtain ⟨hH, htop⟩ := hH
    obtain ⟨hsub, _, hlam, _⟩ := mem_For.mp hH
    obtain ⟨hT, _, hmax⟩ := top_spec hH ha
    rw [htop] at hT hmax
    ext A
    simp only [mem_union, mem_filter]
    constructor
    · rintro (h | h)
      · exact h.1
      · exact h.1
    · intro hA
      rcases hlam A hA B hT with h | h | h
      · exact Or.inl ⟨hA, h⟩
      · exact Or.inl ⟨hA, hmax A hA (h haB)⟩
      · refine Or.inr ⟨hA, fun x hx => mem_sdiff.mpr ⟨hsub A hA hx, ?_⟩⟩
        exact Finset.disjoint_left.mp h hx
  · rintro ⟨H1, H2⟩ hp
    rw [mem_coe, mem_product, mem_Hie] at hp
    obtain ⟨⟨h1, _⟩, h2⟩ := hp
    obtain ⟨hsub1, hne1, _, _⟩ := mem_For.mp h1
    obtain ⟨hsub2, hne2, _, _⟩ := mem_For.mp h2
    simp only [Prod.mk.injEq]
    constructor
    · ext A
      simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨h | h, hAB⟩
        · exact h
        · exfalso
          obtain ⟨x, hx⟩ := hne2 A h
          exact (mem_sdiff.mp (hsub2 A h hx)).2 (hAB hx)
      · intro h
        exact ⟨Or.inl h, hsub1 A h⟩
    · ext A
      simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨h | h, hAB⟩
        · exfalso
          obtain ⟨x, hx⟩ := hne1 A h
          exact (mem_sdiff.mp (hAB hx)).2 (hsub1 A h hx)
        · exact h
      · intro h
        exact ⟨Or.inr h, hsub2 A h⟩

end SPN

namespace SPN
open Finset OMA.S_oeis_a006351_c2

variable {n : ℕ}

theorem For_split {S : Finset (Fin n)} {a : Fin n} (ha : a ∈ S) :
    (For S).card = ∑ B ∈ S.powerset.filter (fun B => a ∈ B),
      (Hie B).card * (For (S \ B)).card := by
  classical
  rw [card_eq_sum_card_fiberwise (f := top a) (t := S.powerset.filter (fun B => a ∈ B))]
  · apply sum_congr rfl
    intro B hB
    rw [mem_filter, mem_powerset] at hB
    rw [← card_product]
    convert fiber_card hB.1 hB.2
  · intro H hH
    rw [mem_coe] at hH
    obtain ⟨hT, haT, _⟩ := top_spec hH ha
    rw [mem_coe, mem_filter, mem_powerset]
    exact ⟨(mem_For.mp hH).1 _ hT, haT⟩

theorem For_empty : (For (∅ : Finset (Fin n))).card = 1 := by
  rw [card_eq_one]
  refine ⟨∅, ?_⟩
  ext H
  rw [mem_singleton, mem_For]
  constructor
  · rintro ⟨hsub, hne, _, _⟩
    rw [eq_empty_iff_forall_notMem]
    intro A hA
    obtain ⟨x, hx⟩ := hne A hA
    exact notMem_empty x (hsub A hA hx)
  · rintro rfl
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Lam]

theorem Hie_single (x : Fin n) : (Hie ({x} : Finset (Fin n))).card = 1 := by
  rw [card_eq_one]
  refine ⟨{{x}}, ?_⟩
  ext H
  rw [mem_singleton, mem_Hie, mem_For]
  constructor
  · rintro ⟨⟨hsub, hne, _, _⟩, hx⟩
    ext A
    rw [mem_singleton]
    constructor
    · intro hA
      obtain ⟨y, hy⟩ := hne A hA
      have := hsub A hA
      rw [subset_singleton_iff] at this
      rcases this with h | h
      · rw [h] at hy; exact absurd hy (notMem_empty y)
      · exact h
    · rintro rfl; exact hx
  · rintro rfl
    refine ⟨⟨?_, ?_, ?_, ?_⟩, mem_singleton_self _⟩
    · intro A hA; rw [mem_singleton] at hA; rw [hA]
    · intro A hA; rw [mem_singleton] at hA; rw [hA]; exact singleton_nonempty x
    · intro A hA B hB; rw [mem_singleton] at hA hB; rw [hA, hB]; left; exact subset_refl _
    · intro y hy; rw [mem_singleton] at hy; rw [hy]; exact mem_singleton_self _

/-- A forest on `S` with at least two trees is a tree on `S` with its root removed. -/
theorem two_hie {S : Finset (Fin n)} (hS : S.Nonempty) :
    2 * (Hie S).card = (For S).card + if S.card = 1 then 1 else 0 := by
  classical
  have hsplit := card_filter_add_card_filter_not (s := For S) (fun H => S ∈ H)
  have hHie : Hie S = (For S).filter (fun H => S ∈ H) := by
    ext H; rw [mem_Hie, mem_filter]
  rw [← hHie] at hsplit
  by_cases h1 : S.card = 1
  · obtain ⟨x, rfl⟩ := card_eq_one.mp h1
    rw [if_pos h1, Hie_single]
    have h0 : ((For ({x} : Finset (Fin n))).filter (fun H => ¬ {x} ∈ H)).card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro H hH
      obtain ⟨_, _, _, hsing⟩ := mem_For.mp hH
      exact not_not.mpr (hsing x (mem_singleton_self x))
    rw [Hie_single] at hsplit
    omega
  · rw [if_neg h1]
    have h2 : 2 ≤ S.card := by
      have := hS.card_pos
      omega
    have hc : ((For S).filter (fun H => ¬ S ∈ H)).card = (Hie S).card := by
      apply Finset.card_nbij' (fun H => insert S H) (fun H => H.erase S)
      · intro H hH
        rw [mem_coe, mem_filter] at hH
        obtain ⟨hH, hSH⟩ := hH
        obtain ⟨hsub, hne, hlam, hsing⟩ := mem_For.mp hH
        rw [mem_coe, mem_Hie, mem_For]
        refine ⟨⟨?_, ?_, ?_, ?_⟩, mem_insert_self _ _⟩
        · intro A hA
          rcases mem_insert.mp hA with h | h
          · rw [h]
          · exact hsub A h
        · intro A hA
          rcases mem_insert.mp hA with h | h
          · rw [h]; exact hS
          · exact hne A h
        · intro A hA C hC
          rcases mem_insert.mp hA with h | h <;> rcases mem_insert.mp hC with h' | h'
          · left; rw [h, h']
          · right; left; rw [h]; exact hsub C h'
          · left; rw [h']; exact hsub A h
          · exact hlam A h C h'
        · intro x hx
          exact mem_insert_of_mem (hsing x hx)
      · intro H hH
        rw [mem_coe, mem_Hie] at hH
        obtain ⟨hH, _⟩ := hH
        obtain ⟨hsub, hne, hlam, hsing⟩ := mem_For.mp hH
        rw [mem_coe, mem_filter, mem_For]
        refine ⟨⟨fun A hA => hsub A (mem_of_mem_erase hA),
          fun A hA => hne A (mem_of_mem_erase hA), hlam.mono (erase_subset _ _), ?_⟩,
          notMem_erase S H⟩
        intro x hx
        apply mem_erase.mpr ⟨?_, hsing x hx⟩
        intro hxS
        rw [← hxS, card_singleton] at h2
        omega
      · intro H hH
        rw [mem_coe, mem_filter] at hH
        exact erase_insert hH.2
      · intro H hH
        rw [mem_coe, mem_Hie] at hH
        exact insert_erase hH.2
    omega

/-- The recurrence of the forest numbers, by the tree that holds `a`. -/
theorem For_rec {S : Finset (Fin n)} {a : Fin n} (ha : a ∈ S) :
    (For S).card = (For (S.erase a)).card +
      ∑ B ∈ (S.powerset.filter (fun B => a ∈ B)).erase S,
        (For B).card * (For (S \ B)).card := by
  have hsp := For_split ha
  have h2 : 2 * (For S).card = ∑ B ∈ S.powerset.filter (fun B => a ∈ B),
      ((For B).card + if B.card = 1 then 1 else 0) * (For (S \ B)).card := by
    rw [hsp, mul_sum]
    apply sum_congr rfl
    intro B hB
    rw [mem_filter] at hB
    rw [← two_hie ⟨a, hB.2⟩, mul_assoc]
  simp only [add_mul, sum_add_distrib] at h2
  have hT : S ∈ S.powerset.filter (fun B => a ∈ B) := mem_filter.mpr ⟨mem_powerset_self S, ha⟩
  rw [← add_sum_erase _ _ hT, sdiff_self, bot_eq_empty, For_empty, mul_one] at h2
  have h3 : ∑ B ∈ S.powerset.filter (fun B => a ∈ B),
      (if B.card = 1 then 1 else 0) * (For (S \ B)).card = (For (S.erase a)).card := by
    have ha' : ({a} : Finset (Fin n)) ∈ S.powerset.filter (fun B => a ∈ B) :=
      mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr ha), mem_singleton_self a⟩
    rw [sum_eq_single_of_mem _ ha']
    · rw [card_singleton, if_pos rfl, one_mul, sdiff_singleton_eq_erase]
    · intro B hB hBa
      rw [mem_filter] at hB
      rw [if_neg, zero_mul]
      intro h1
      obtain ⟨y, rfl⟩ := card_eq_one.mp h1
      rw [mem_singleton] at hB
      exact hBa (by rw [hB.2])
  rw [h3] at h2
  omega

end SPN

namespace SPN
open Finset OMA.S_oeis_a006351_c2

variable {n : ℕ}

theorem a_zero : a 0 = 0 := by rw [a.eq_1]

theorem a_one : a 1 = 1 := by rw [a.eq_2]

theorem a_step (m : ℕ) : a (m + 2) = a (m + 1) +
    ∑ k ∈ range (m + 2), (m + 1).choose k * (a (k + 1) * a (m + 1 - k)) := by
  rw [a.eq_3, Fin.sum_univ_eq_sum_range (fun k => (m + 1).choose (k + 1) * a (k + 1) *
    a (m + 1 - k)) (m + 1),
    sum_range_succ (fun k => (m + 1).choose k * (a (k + 1) * a (m + 1 - k))) (m + 1),
    Nat.sub_self, a_zero, mul_zero, mul_zero, add_zero, ← sum_range_reflect]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  have h1 : m + 1 - 1 - j + 1 = m + 1 - j := by omega
  have h2 : m + 1 - (m + 1 - 1 - j) = j + 1 := by omega
  rw [h1, h2, Nat.choose_symm (by omega : j ≤ m + 1)]
  ring

theorem sum_by_card {S : Finset (Fin n)} {x : Fin n} (hx : x ∈ S) (g : ℕ → ℕ) :
    ∑ B ∈ S.powerset.filter (fun B => x ∈ B), g B.card =
      ∑ k ∈ range (S.card), (S.card - 1).choose k * g (k + 1) := by
  have h1 : ∑ B ∈ S.powerset.filter (fun B => x ∈ B), g B.card =
      ∑ U ∈ (S.erase x).powerset, g (U.card + 1) := by
    apply Finset.sum_nbij' (fun B => B.erase x) (fun U => insert x U)
    · intro B hB
      rw [mem_filter, mem_powerset] at hB
      rw [mem_powerset]
      exact erase_subset_erase x hB.1
    · intro U hU
      rw [mem_powerset] at hU
      rw [mem_filter, mem_powerset]
      exact ⟨insert_subset hx (hU.trans (erase_subset x S)), mem_insert_self x U⟩
    · intro B hB
      rw [mem_filter] at hB
      exact insert_erase hB.2
    · intro U hU
      rw [mem_powerset] at hU
      exact erase_insert (fun h => notMem_erase x S (hU h))
    · intro B hB
      rw [mem_filter] at hB
      rw [card_erase_of_mem hB.2]
      have := card_pos.mpr ⟨x, hB.2⟩
      congr 1
      omega
  rw [h1, sum_powerset_apply_card (fun k => g (k + 1)), card_erase_of_mem hx]
  have hp := card_pos.mpr ⟨x, hx⟩
  rw [show S.card - 1 + 1 = S.card by omega]
  rfl

/-- The forest numbers are A006351. -/
theorem For_card : ∀ k : ℕ, ∀ S : Finset (Fin n), S.card = k + 1 → (For S).card = a (k + 1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro S hS
    obtain ⟨x, hx⟩ : S.Nonempty := card_pos.mp (by omega)
    rcases k with _ | m
    · obtain ⟨y, rfl⟩ := card_eq_one.mp hS
      have h := two_hie (singleton_nonempty y)
      rw [Hie_single, card_singleton, if_pos rfl] at h
      rw [a_one]
      omega
    · rw [For_rec hx]
      have hE : (For (S.erase x)).card = a (m + 1) :=
        ih m (by omega) _ (by rw [card_erase_of_mem hx, hS]; rfl)
      have hsum : ∑ B ∈ (S.powerset.filter (fun B => x ∈ B)).erase S,
          (For B).card * (For (S \ B)).card =
          ∑ B ∈ S.powerset.filter (fun B => x ∈ B), a B.card * a (m + 2 - B.card) := by
        rw [← sum_erase (s := S.powerset.filter (fun B => x ∈ B)) (a := S)
          (f := fun B => a B.card * a (m + 2 - B.card)) (by rw [hS, Nat.sub_self, a_zero,
            mul_zero])]
        apply sum_congr rfl
        intro B hB
        rw [mem_erase, mem_filter, mem_powerset] at hB
        obtain ⟨hBS, hBsub, hxB⟩ := hB
        have hlt : B.card < S.card := card_lt_card (ssubset_of_subset_of_ne hBsub hBS)
        have hpos := card_pos.mpr ⟨x, hxB⟩
        have hB1 : (For B).card = a B.card := by
          have := ih (B.card - 1) (by omega) B (by omega)
          rw [this]; congr 1; omega
        have hc : (S \ B).card = S.card - B.card := card_sdiff_of_subset hBsub
        have hB2 : (For (S \ B)).card = a (m + 2 - B.card) := by
          have := ih ((S \ B).card - 1) (by omega) (S \ B) (by omega)
          rw [this]; congr 1; omega
        rw [hB1, hB2]
      rw [hE, hsum, sum_by_card hx (fun j => a j * a (m + 2 - j)), hS, a_step]
      congr 1
      apply sum_congr rfl
      intro k hk
      rw [show m + 1 + 1 - 1 = m + 1 by omega, show m + 2 - (k + 1) = m + 1 - k by omega]

end SPN

namespace SPN
open Finset OMA.S_oeis_a006351_c2

variable {n : ℕ}

theorem isHier_iff {H : Finset (Finset (Fin n))} :
    IsHierarchy H ↔ H ∈ Hie (univ : Finset (Fin n)) := by
  rw [mem_Hie, mem_For]
  unfold IsHierarchy Lam
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨fun A _ => subset_univ A, h1, h2, fun x _ => h4 x⟩, h3⟩
  · rintro ⟨⟨_, h1, h2, h4⟩, h3⟩
    exact ⟨h1, h2, h3, fun x => h4 x (mem_univ x)⟩

open Classical in
/-- The number of blocks strictly above `A` (the depth of the node `A`). -/
noncomputable def depth (H : Finset (Finset (Fin n))) (A : Finset (Fin n)) : ℕ :=
  (H.filter (fun C => A ⊂ C)).card

open Classical in
/-- The kinds alternate with the depth; the root has kind `t`. -/
noncomputable def lab (H : Finset (Finset (Fin n))) (t : Bool) (A : Finset (Fin n)) : Bool :=
  if A ∈ H ∧ 1 < A.card then Bool.xor t (Nat.bodd (depth H A)) else false

theorem depth_univ (H : Finset (Finset (Fin n))) : depth H univ = 0 := by
  classical
  unfold depth
  rw [card_eq_zero, filter_eq_empty_iff]
  intro C _ hC
  exact ssubset_irrefl _ (_root_.ssubset_of_ssubset_of_subset hC (subset_univ C))

theorem depth_child {H : Finset (Finset (Fin n))} (hH : IsHierarchy H) {A B : Finset (Fin n)}
    (hc : IsChild H A B) : depth H A = depth H B + 1 := by
  classical
  obtain ⟨hne, hlam, _, _⟩ := hH
  obtain ⟨hA, hB, hAB, hmin⟩ := hc
  unfold depth
  have e : H.filter (fun C => A ⊂ C) = insert B (H.filter (fun C => B ⊂ C)) := by
    ext C
    rw [mem_insert, mem_filter, mem_filter]
    constructor
    · rintro ⟨hC, hAC⟩
      rcases hlam C hC B hB with h | h | h
      · left
        by_contra hne'
        exact hmin C hC hAC (ssubset_of_subset_of_ne h hne')
      · rcases eq_or_ne B C with h' | h'
        · left; exact h'.symm
        · right; exact ⟨hC, ssubset_of_subset_of_ne h h'⟩
      · exfalso
        obtain ⟨x, hx⟩ := hne A hA
        exact disjoint_left.mp h (hAC.subset hx) (hAB.subset hx)
    · rintro (rfl | ⟨hC, hBC⟩)
      · exact ⟨hB, hAB⟩
      · exact ⟨hC, hAB.trans hBC⟩
  rw [e, card_insert_of_notMem]
  rw [mem_filter]
  exact fun h => ssubset_irrefl B h.2

theorem exists_parent {H : Finset (Finset (Fin n))} (hH : IsHierarchy H) {A : Finset (Fin n)}
    (hA : A ∈ H) (hAu : A ≠ univ) : ∃ B, IsChild H A B := by
  classical
  obtain ⟨_, _, hU, _⟩ := hH
  have hne : (H.filter (fun C => A ⊂ C)).Nonempty :=
    ⟨univ, mem_filter.mpr ⟨hU, ssubset_of_subset_of_ne (subset_univ A) hAu⟩⟩
  obtain ⟨B, hB, hBmin⟩ := exists_min_image _ card hne
  rw [mem_filter] at hB
  refine ⟨B, hA, hB.1, hB.2, fun C hC hAC hCB => ?_⟩
  have h1 := hBmin C (mem_filter.mpr ⟨hC, hAC⟩)
  have h2 := card_lt_card hCB
  omega

theorem lab_valid {H : Finset (Finset (Fin n))} (hH : IsHierarchy H) (t : Bool) :
    IsNetwork H (lab H t) := by
  refine ⟨hH, ?_, ?_⟩
  · intro A B hc hA1
    have hs := depth_child hH hc
    obtain ⟨hA, hB, hAB, _⟩ := hc
    have hB1 : 1 < B.card := lt_of_lt_of_le hA1 (card_le_card hAB.subset)
    unfold lab
    rw [if_pos ⟨hA, hA1⟩, if_pos ⟨hB, hB1⟩, hs, Nat.bodd_succ]
    cases t <;> cases Nat.bodd (depth H B) <;> decide
  · intro A hA
    unfold lab
    rw [if_neg]
    rintro ⟨h1, h2⟩
    rcases hA with h | h
    · exact h h1
    · omega

theorem lab_univ {H : Finset (Finset (Fin n))} (hH : IsHierarchy H) (hn : 1 < n) (t : Bool) :
    lab H t univ = t := by
  unfold lab
  rw [if_pos ⟨hH.2.2.1, by rw [card_univ, Fintype.card_fin]; exact hn⟩, depth_univ]
  cases t <;> rfl

/-- The kinds of a network are fixed by the kind of its root. -/
theorem lab_unique {H : Finset (Finset (Fin n))} {κ : Finset (Fin n) → Bool}
    (hN : IsNetwork H κ) : ∀ A, κ A = lab H (κ univ) A := by
  obtain ⟨hH, halt, hnorm⟩ := hN
  suffices h : ∀ k, ∀ A, depth H A = k → κ A = lab H (κ univ) A from fun A => h _ A rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro A hk
    by_cases hint : A ∈ H ∧ 1 < A.card
    · by_cases hAu : A = univ
      · subst hAu
        unfold lab
        rw [if_pos hint, depth_univ]
        cases κ univ <;> rfl
      · obtain ⟨B, hc⟩ := exists_parent hH hint.1 hAu
        have hs := depth_child hH hc
        have hne := halt A B hc hint.2
        have hB := ih (depth H B) (by omega) B rfl
        have hv := (lab_valid hH (κ univ)).2.1 A B hc hint.2
        rw [hB] at hne
        revert hne hv
        generalize κ A = x
        generalize lab H (κ univ) A = y
        generalize lab H (κ univ) B = z
        cases x <;> cases y <;> cases z <;> simp
    · have hAn : A ∉ H ∨ A.card ≤ 1 := by
        by_cases h : A ∈ H
        · right
          by_contra h'
          exact hint ⟨h, by omega⟩
        · left; exact h
      rw [hnorm A hAn]
      unfold lab
      rw [if_neg hint]

theorem networks_eq (n : ℕ) :
    networks n = (Hie (univ : Finset (Fin n))).card * (if n = 1 then 1 else 2) := by
  classical
  unfold networks
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := Hie (univ : Finset (Fin n)))]
  · rw [← smul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro H hH
    have hHh : IsHierarchy H := isHier_iff.mpr hH
    by_cases h1 : n = 1
    · rw [if_pos h1, card_eq_one]
      refine ⟨(H, fun _ => false), ?_⟩
      ext ⟨H', κ⟩
      simp only [mem_filter, mem_univ, true_and, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨hN, rfl⟩
        refine ⟨rfl, funext fun A => hN.2.2 A (Or.inr ?_)⟩
        have := card_le_univ A
        rw [Fintype.card_fin] at this
        omega
      · rintro ⟨rfl, rfl⟩
        refine ⟨⟨hHh, fun A B _ hA1 => ?_, fun _ _ => rfl⟩, rfl⟩
        have := card_le_univ A
        rw [Fintype.card_fin] at this
        omega
    · rw [if_neg h1]
      have hn2 : 1 < n := by
        have := card_pos.mpr (hHh.1 univ hHh.2.2.1)
        rw [card_univ, Fintype.card_fin] at this
        omega
      have hfib : (univ.filter (fun p : Finset (Finset (Fin n)) × (Finset (Fin n) → Bool) =>
          IsNetwork p.1 p.2)).filter (fun p => p.1 = H) =
          {(H, lab H true), (H, lab H false)} := by
        ext ⟨H', κ⟩
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨hN, rfl⟩
          have hf : κ = lab H' (κ univ) := funext (lab_unique hN)
          rcases Bool.eq_false_or_eq_true (κ univ) with h | h
          · refine Or.inl ⟨rfl, ?_⟩
            rw [hf, h]
          · refine Or.inr ⟨rfl, ?_⟩
            rw [hf, h]
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨lab_valid hHh true, rfl⟩
          · exact ⟨lab_valid hHh false, rfl⟩
      rw [hfib, card_pair_eq_two_iff]
      intro heq
      have h2 := congrArg (fun p => p.2 univ) heq
      simp only [lab_univ hHh hn2] at h2
      exact Bool.noConfusion h2
  · intro p hp
    rw [mem_coe, mem_filter] at hp
    exact isHier_iff.mp hp.2.1

theorem forest_univ (n : ℕ) (hn : 1 ≤ n) : (For (univ : Finset (Fin n))).card = a n := by
  have h := For_card (n - 1) (univ : Finset (Fin n)) (by rw [card_univ, Fintype.card_fin]; omega)
  rwa [show n - 1 + 1 = n by omega] at h

theorem hie_univ (n : ℕ) (hn : 2 ≤ n) : a n = 2 * (Hie (univ : Finset (Fin n))).card := by
  have h := two_hie (S := (univ : Finset (Fin n))) (univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
  rw [card_univ, Fintype.card_fin, if_neg (by omega), forest_univ n (by omega)] at h
  omega

theorem networks_a (n : ℕ) (hn : 1 ≤ n) : networks n = a n := by
  rw [networks_eq n]
  by_cases h1 : n = 1
  · subst h1
    rw [if_pos rfl]
    have h := two_hie (S := (univ : Finset (Fin 1))) univ_nonempty
    rw [card_univ, Fintype.card_fin, if_pos rfl, forest_univ 1 le_rfl, a_one] at h
    rw [a_one]
    omega
  · rw [if_neg h1, hie_univ n (by omega), mul_comm]

theorem totalPartitions_eq (n : ℕ) :
    totalPartitions n = (Hie (univ : Finset (Fin n))).card := by
  classical
  unfold totalPartitions
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext H
  rw [mem_filter]
  exact ⟨fun h => isHier_iff.mp h.2, fun h => ⟨mem_univ H, isHier_iff.mpr h⟩⟩

end SPN

namespace Kurkov
open PowerSeries OMA.S_oeis_a006351_c2
abbrev PS := PowerSeries ℚ


noncomputable def transport (g : PS) : ℕ → PS
  | 0 => 1
  | n + 1 => (g * transport g n).derivativeFun

/-- The chain rule transports the iterated derivatives to one row operator. -/
theorem jets_eq (A g : PS) (hA : A.constantCoeff = 0)
    (hODE : A.derivativeFun = g.subst A) (n : ℕ) :
    derivativeFun^[n + 1] A = (g * transport g n).subst A := by
  have hsub := HasSubst.of_constantCoeff_zero' hA
  induction n with
  | zero => simpa [transport] using hODE
  | succ n ih =>
    calc
      _ = ((derivativeFun^[n + 1]) A).derivativeFun :=
        Function.iterate_succ_apply' derivativeFun (n + 1) A
      _ = _ := by
        rw [ih, transport]
        change derivative ℚ ((g * transport g n).subst A) =
          (g * derivative ℚ (g * transport g n)).subst A
        rw [derivative_subst hsub, subst_mul hsub]
        change (derivative ℚ (g * transport g n)).subst A * A.derivativeFun =
          g.subst A * (derivative ℚ (g * transport g n)).subst A
        rw [hODE, mul_comm]





noncomputable def rowsC (n : ℕ) : PS :=
  PowerSeries.mk fun k => (A379460 n k : ℚ)

noncomputable def differences (n : ℕ) : PS :=
  (1 - X) * rowsC n

theorem differences_step (n : ℕ) :
    differences (n + 1) = ((1 + X) * rowsC n).derivativeFun := by
  ext k
  change _ = coeff k (derivative ℚ ((1 + X) * rowsC n))
  rw [coeff_derivative]
  cases k with
  | zero =>
    simp [differences, rowsC, add_mul, sub_mul, coeff_succ_X_mul, A379460, add_comm]
  | succ k =>
    simp only [differences, rowsC, add_mul, sub_mul, map_sub, map_add, one_mul,
      coeff_succ_X_mul, coeff_mk]
    push_cast [A379460] <;> ring

noncomputable def kernel : PS := (1 + X) * rowsC 0

theorem differences_zero : differences 0 = 1 := by
  ext k
  cases k with
  | zero => simp [differences, rowsC, sub_mul, A379460]
  | succ k =>
    simp [differences, rowsC, sub_mul, coeff_succ_X_mul, coeff_one, A379460]

theorem kernel_mul_one_sub_X : kernel * (1 - X) = 1 + X := by
  calc
    kernel * (1 - X) = (1 + X) * differences 0 := by
      unfold kernel differences
      ring
    _ = 1 + X := by rw [differences_zero, mul_one]

theorem kernel_mul_differences (n : ℕ) :
    kernel * differences n = (1 + X) * rowsC n := by
  unfold differences
  rw [← mul_assoc, kernel_mul_one_sub_X]

noncomputable def rowsB (n : ℕ) : PS :=
  PowerSeries.mk fun k => A379459 n k / (k.factorial : ℚ)

theorem kernel_expanded : kernel = 1 + C 2 * X * rowsC 0 := by
  ext k
  cases k with
  | zero =>
    simp [kernel, add_mul, mul_assoc, rowsC, A379460]
  | succ k =>
    simp [kernel, add_mul, mul_assoc, rowsC, A379460, coeff_succ_X_mul,
      coeff_C_mul, coeff_one, one_add_one_eq_two]

theorem kernel_rowsB_coeff (n k : ℕ) :
    coeff (k + 1) (kernel * rowsB n) =
      coeff (k + 1) (rowsB n) + 2 * ∑ j ∈ Finset.range (k + 1), coeff j (rowsB n) := by
  have h :
      kernel * rowsB n = rowsB n + C 2 * (X * (rowsB n * rowsC 0)) := by
    rw [kernel_expanded]
    ring
  rw [h, map_add, coeff_C_mul, coeff_succ_X_mul, coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    coeff i (rowsB n) * coeff j (rowsC 0))]
  simp [rowsC, A379460]

theorem rowsB_step (n : ℕ) :
    rowsB (n + 1) = (kernel * rowsB n).derivativeFun := by
  ext k
  change _ = coeff k (derivative ℚ (kernel * rowsB n))
  rw [coeff_derivative, kernel_rowsB_coeff]
  simp only [rowsB, coeff_mk, A379459]
  rw [Nat.factorial_succ]
  push_cast
  field_simp
  <;> ring









noncomputable def egf : PS :=
  PowerSeries.mk fun k => (a k : ℚ) / (k.factorial : ℚ)

theorem egf_zero : egf.constantCoeff = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [egf, a]

theorem coeff_egf_derivative (n : ℕ) :
    coeff n (derivative ℚ egf) =
      (a (n + 1) : ℚ) / (n.factorial : ℚ) := by
  rw [coeff_derivative]
  simp only [egf, coeff_mk, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp

theorem choose_scaled (m k : ℕ) (hk : k ≤ m) :
    (m.choose k : ℚ) / (m.factorial : ℚ) =
      1 / ((k.factorial : ℚ) * ((m - k).factorial : ℚ)) := by
  have h : (m.choose k : ℚ) * (k.factorial : ℚ) * ((m - k).factorial : ℚ) =
      (m.factorial : ℚ) := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hk)
  field_simp
  simpa [mul_assoc] using h

theorem egf_differential_equation :
    derivative ℚ egf = 1 + egf + egf * derivative ℚ egf := by
  ext n
  cases n with
  | zero =>
    rw [coeff_egf_derivative]
    simp [egf, a, coeff_mul]
  | succ m =>
    rw [map_add, map_add, coeff_one, if_neg (Nat.succ_ne_zero m), zero_add,
      coeff_egf_derivative, coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      coeff i egf * coeff j (derivative ℚ egf))]
    rw [Finset.sum_range_succ']
    simp only [egf, coeff_mk, a.eq_1, Nat.cast_zero, zero_div, zero_mul, add_zero]
    change (a (m + 2) : ℚ) / ((m + 1).factorial : ℚ) =
      (a (m + 1) : ℚ) / ((m + 1).factorial : ℚ) + _
    rw [a.eq_3, Nat.cast_add, Nat.cast_sum, add_div, Finset.sum_div]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ =>
      (((m + 1).choose (i + 1) * a (i + 1) * a (m + 1 - i) : ℕ) : ℚ) /
        ((m + 1).factorial : ℚ))]
    apply Finset.sum_congr rfl
    intro i hi
    have hle : i + 1 ≤ m + 1 := by simpa using Finset.mem_range.mp hi
    have hidx : m + 1 - (i + 1) + 1 = m + 1 - i := by omega
    have hd := coeff_egf_derivative (m + 1 - (i + 1))
    unfold egf at hd
    rw [hd]
    simp only [Nat.cast_mul, hidx]
    calc
      _ = (a (i + 1) : ℚ) * (a (m + 1 - i) : ℚ) *
          ((m + 1).choose (i + 1) / ((m + 1).factorial : ℚ)) := by ring
      _ = _ := by
        rw [choose_scaled _ _ hle]
        ring


theorem egf_ode : egf.derivativeFun = kernel.subst egf := by
  have hsub := HasSubst.of_constantCoeff_zero' egf_zero
  have h : 1 - egf ≠ 0 := by
    intro hz
    have hc := congrArg (fun f : PS => f.constantCoeff) hz
    simp [egf_zero] at hc
  apply mul_right_cancel₀ h
  have hs := congrArg (PowerSeries.subst egf) kernel_mul_one_sub_X
  have hs' : (kernel.subst egf) * (1 - egf) = 1 + egf := by
    simpa only [subst_mul hsub, subst_add hsub, subst_sub hsub, subst_X hsub,
      ← coe_substAlgHom hsub, map_one] using hs
  rw [hs']
  change derivative ℚ egf * (1 - egf) = 1 + egf
  linear_combination egf_differential_equation

theorem subst_constant (f : PS) :
    constantCoeff (f.subst egf) = f.constantCoeff := by
  have hsub := HasSubst.of_constantCoeff_zero' egf_zero
  have h := constantCoeff_subst_eq_zero egf_zero (f - C f.constantCoeff) (by simp)
  change constantCoeff ((f - C f.constantCoeff).subst egf) = 0 at h
  rw [subst_sub hsub, map_sub, subst_C] at h
  change constantCoeff (f.subst egf) -
    constantCoeff (C f.constantCoeff) = 0 at h
  simpa using sub_eq_zero.mp h

theorem differences_transport (n : ℕ) : differences n = transport kernel n := by
  induction n with
  | zero => exact differences_zero
  | succ n ih => rw [differences_step, transport, ← ih, kernel_mul_differences]

theorem rowsB_zero : rowsB 0 = transport kernel 1 := by
  ext k
  change _ = coeff k (derivative ℚ (kernel * 1))
  rw [mul_one]
  rw [coeff_derivative, kernel_expanded]
  simp only [map_add, coeff_one, Nat.succ_ne_zero, if_false, zero_add, coeff_succ_X_mul,
    coeff_mul_X_pow, mul_assoc, coeff_C_mul, rowsC, coeff_mk, A379460, mul_one,
    rowsB, A379459, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp

theorem rowsB_transport (n : ℕ) : rowsB n = transport kernel (n + 1) := by
  induction n with
  | zero => exact rowsB_zero
  | succ n ih =>
    rw [rowsB_step, transport, ih]

theorem row_value (n : ℕ) :
    (transport kernel n).constantCoeff = (a (n + 1) : ℚ) := by
  have h := congrArg (fun f : PS => f.constantCoeff)
    (jets_eq egf kernel egf_zero egf_ode n)
  have hc : kernel.constantCoeff = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [kernel, add_mul, rowsC, A379460]
  rw [subst_constant, map_mul, hc, one_mul] at h
  have hd := constantCoeff_iterate_derivative egf (n + 1)
  change ((derivativeFun (R := ℚ))^[n + 1] egf).constantCoeff =
    ((n + 1).factorial : ℚ) * coeff (n + 1) egf at hd
  rw [hd] at h
  rw [← h]
  simp only [egf, coeff_mk]
  field_simp

theorem solution_body (n : ℕ) (hn : 1 < n) :
    A379459 (n - 2) 0 = (a n : ℚ) ∧ A379460 (n - 1) 0 = a n := by
  have hB := congrArg (fun f : PS => f.constantCoeff)
    (rowsB_transport (n - 2))
  have hC := congrArg (fun f : PS => f.constantCoeff)
    (differences_transport (n - 1))
  rw [row_value, show n - 2 + 1 + 1 = n by omega] at hB
  rw [row_value, show n - 1 + 1 = n by omega] at hC
  refine ⟨?_, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply] at hB
    simpa [rowsB] using hB
  · have hh : (A379460 (n - 1) 0 : ℚ) = (a n : ℚ) := by
      rw [← coeff_zero_eq_constantCoeff_apply] at hC
      simpa [differences, rowsC, sub_mul] using hC
    exact_mod_cast hh


end Kurkov

namespace SPNexp
open PowerSeries OMA.S_oeis_a006351_c2 Kurkov

theorem totalPartitions_zero : totalPartitions 0 = 0 := by
  rw [SPN.totalPartitions_eq, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro H hH
  obtain ⟨hne, _, hU, _⟩ := SPN.isHier_iff.mpr hH
  obtain ⟨x, _⟩ := hne _ hU
  exact x.elim0

theorem totalPartitions_one : totalPartitions 1 = 1 := by
  rw [SPN.totalPartitions_eq]
  have h := SPN.two_hie (S := (Finset.univ : Finset (Fin 1))) Finset.univ_nonempty
  rw [Finset.card_univ, Fintype.card_fin, if_pos rfl, SPN.forest_univ 1 le_rfl, SPN.a_one] at h
  omega

/-- The e.g.f. of A000311. -/
noncomputable def tpgf : PS :=
  PowerSeries.mk fun k => (totalPartitions k : ℚ) / (k.factorial : ℚ)

theorem tpgf_zero : tpgf.constantCoeff = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [tpgf, totalPartitions_zero]

theorem two_tpgf : tpgf + tpgf = egf + X := by
  ext k
  rw [map_add, map_add, coeff_X]
  simp only [tpgf, egf, coeff_mk]
  rcases k with _ | _ | k
  · simp [totalPartitions_zero, a]
  · simp [totalPartitions_one, a]
  · rw [if_neg (by omega), add_zero, SPN.hie_univ (k + 2) (by omega),
      ← SPN.totalPartitions_eq]
    push_cast
    ring

theorem subst_const (f g : PS) (hg : g.constantCoeff = 0) :
    constantCoeff (f.subst g) = f.constantCoeff := by
  have hsub := HasSubst.of_constantCoeff_zero' hg
  have h := constantCoeff_subst_eq_zero hg (f - C f.constantCoeff) (by simp)
  change constantCoeff ((f - C f.constantCoeff).subst g) = 0 at h
  rw [subst_sub hsub, map_sub, subst_C] at h
  change constantCoeff (f.subst g) -
    constantCoeff (C f.constantCoeff) = 0 at h
  simpa using sub_eq_zero.mp h

/-- A power series with `D' = D * G` and `D(0) = 0` is zero. -/
theorem ode_uniq (D G : PS) (h : derivative ℚ D = D * G) (h0 : constantCoeff D = 0) :
    D = 0 := by
  have key : ∀ m k, k ≤ m → coeff k D = 0 := by
    intro m
    induction m with
    | zero =>
      intro k hk
      rw [Nat.le_zero.mp hk, coeff_zero_eq_constantCoeff_apply, h0]
    | succ m ih =>
      intro k hk
      rcases Nat.lt_or_eq_of_le hk with hk | rfl
      · exact ih k (by omega)
      · have hc := congrArg (coeff m) h
        have hm : ((m : ℚ) + 1) ≠ 0 := by positivity
        rw [coeff_derivative, coeff_mul, Finset.sum_eq_zero] at hc
        · exact (mul_eq_zero.mp hc).resolve_right hm
        · intro p hp
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
          rw [ih p.1 (by omega), zero_mul]
  ext k
  rw [map_zero]
  exact key k k le_rfl

theorem half_zero (Z : PS) (h : Z + Z = 0) : Z = 0 := by
  ext k
  have hk := congrArg (coeff k) h
  rw [map_add, map_zero] at hk
  rw [map_zero]
  linarith

/-- Kruchinin's formula: the e.g.f. of A006351 is `exp(B(x)) - 1`, `B` the e.g.f. of A000311. -/
theorem kruchinin : egf = (exp ℚ).subst tpgf - 1 := by
  have hsub := HasSubst.of_constantCoeff_zero' tpgf_zero
  have hE : derivative ℚ ((exp ℚ).subst tpgf) =
      (exp ℚ).subst tpgf * derivative ℚ tpgf := by
    rw [derivative_subst hsub, derivative_exp]
  have hE0 : constantCoeff ((exp ℚ).subst tpgf) = 1 := by
    rw [subst_const _ _ tpgf_zero, constantCoeff_exp]
  have hT : derivative ℚ tpgf + derivative ℚ tpgf = derivative ℚ egf + 1 := by
    have h := congrArg (derivative ℚ) two_tpgf
    rw [map_add, map_add, derivative_X] at h
    exact h
  have hY : derivative ℚ egf = (1 + egf) * derivative ℚ tpgf := by
    have hz : (derivative ℚ egf - (1 + egf) * derivative ℚ tpgf) +
        (derivative ℚ egf - (1 + egf) * derivative ℚ tpgf) = 0 := by
      linear_combination egf_differential_equation - (1 + egf) * hT
    exact sub_eq_zero.mp (half_zero _ hz)
  have hD := ode_uniq (1 + egf - (exp ℚ).subst tpgf) (derivative ℚ tpgf) (by
    rw [map_sub, map_add, hE, Derivation.map_one_eq_zero, zero_add, hY]
    ring) (by
    rw [map_sub, map_add, hE0, map_one, egf_zero]
    ring)
  linear_combination hD

end SPNexp

theorem OMA.solution : type_of% @OMA.S_oeis_a006351_c2.main :=
  ⟨Kurkov.solution_body, SPN.networks_a,
    fun n hn => by rw [SPN.hie_univ n hn, SPN.totalPartitions_eq], SPNexp.kruchinin⟩
