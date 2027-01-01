import OMAStatements.S_mo_352984_c2
import Mathlib

open Cardinal OMA.S_mo_352984_c2

namespace W4b352984

theorem greatest (P : Set (ℕ → ℕ) → Prop) (S : Set Cardinal.{0})
    (hS : S = {κ | κ ≤ 𝔠 ∧ ∀ F : Set (ℕ → ℕ), (∀ f ∈ F, IsTwoToOne f) → #F < κ → P F}) :
    IsGreatest S (sSup S) := by
  have ne : S.Nonempty := ⟨0, by
    rw [hS]
    exact ⟨zero_le, fun F _ h => absurd h (not_lt.mpr (zero_le))⟩⟩
  have bd : BddAbove S := ⟨𝔠, fun κ h => by rw [hS] at h; exact h.1⟩
  refine ⟨?_, fun κ h => le_csSup bd h⟩
  have key : sSup S ∈ {κ | κ ≤ 𝔠 ∧ ∀ F : Set (ℕ → ℕ), (∀ f ∈ F, IsTwoToOne f) → #F < κ → P F} := by
    refine ⟨csSup_le ne fun κ h => by rw [hS] at h; exact h.1, fun F hF h => ?_⟩
    obtain ⟨κ, hκ, hlt⟩ := exists_lt_of_lt_csSup ne h
    rw [hS] at hκ
    exact hκ.2 F hF hlt
  exact hS ▸ key

theorem fin_fib {f : ℕ → ℕ} (hf : IsTwoToOne f) (y : ℕ) : (f ⁻¹' {y}).Finite :=
  Set.finite_of_encard_le_coe (k := 2) (hf y)

/-- Diagonal construction for a sequence of 2-to-1 functions. -/
theorem diag (f : ℕ → ℕ → ℕ) (hf : ∀ i, IsTwoToOne (f i)) :
    ∃ J : Set ℕ, J.Infinite ∧ ∀ i, AlmostInjOn (f i) J := by
  have step (s : Finset ℕ) (k : ℕ) : ∃ m, (∀ a ∈ s, a < m) ∧ ∀ i < k, ∀ a ∈ s, f i m ≠ f i a := by
    have fin : ((⋃ a ∈ s, Set.Iic a) ∪ ⋃ i ∈ Finset.range k, ⋃ a ∈ s, f i ⁻¹' {f i a}).Finite := by
      apply Set.Finite.union
      · exact s.finite_toSet.biUnion fun a _ => Set.finite_Iic a
      · exact (Finset.range k).finite_toSet.biUnion fun i _ =>
          s.finite_toSet.biUnion fun a _ => fin_fib (hf i) _
    obtain ⟨m, hm⟩ := fin.exists_notMem
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists, Set.mem_Iic, Finset.mem_range,
      Set.mem_preimage, Set.mem_singleton_iff] at hm
    exact ⟨m, fun a ha => not_le.mp (hm.1 a ha), fun i hi a ha => hm.2 i hi a ha⟩
  choose g hg1 hg2 using step
  let s : ℕ → Finset ℕ := fun k => Nat.rec ∅ (fun k t => insert (g t k) t) k
  let x : ℕ → ℕ := fun k => g (s k) k
  have mem (k l : ℕ) (h : k < l) : x k ∈ s l := by
    induction l, h using Nat.le_induction with
    | base => exact Finset.mem_insert_self _ _
    | succ l _ ih => exact Finset.mem_insert_of_mem ih
  have mono : StrictMono x := fun k l h => hg1 (s l) l _ (mem k l h)
  refine ⟨Set.range x, Set.infinite_range_of_injective mono.injective, fun i => ?_⟩
  apply ((Set.finite_Iic i).image fun k => f i (x k)).subset
  intro y hy
  obtain ⟨a, b, ⟨⟨k, rfl⟩, hk⟩, ⟨⟨l, rfl⟩, hl⟩, hne⟩ := Set.one_lt_encard_iff.mp hy
  have hk : f i (x k) = y := hk
  have hl : f i (x l) = y := hl
  have key (k l : ℕ) (h : k < l) (e : f i (x k) = f i (x l)) : l ≤ i := by
    by_contra hi
    exact hg2 (s l) l i (not_le.mp hi) _ (mem k l h) e.symm
  rcases lt_trichotomy k l with h | h | h
  · exact ⟨l, key k l h (hk.trans hl.symm), hl⟩
  · exact absurd (by rw [h]) hne
  · exact ⟨k, key l k h (hl.trans hk.symm), hk⟩

theorem split (J : Set ℕ) (hJ : J.Infinite) :
    ∃ A B : Set ℕ, A.Infinite ∧ B.Infinite ∧ A ⊆ J ∧ B ⊆ J ∧ Disjoint A B := by
  have := hJ.to_subtype
  classical
  let e := Nat.orderEmbeddingOfSet J
  have hm (n : ℕ) : e n ∈ J := by
    have : e n ∈ Set.range e := ⟨n, rfl⟩
    rwa [Nat.orderEmbeddingOfSet_range] at this
  refine ⟨Set.range fun n => e (2 * n), Set.range fun n => e (2 * n + 1), ?_, ?_, ?_, ?_, ?_⟩
  · exact Set.infinite_range_of_injective fun a b h => by have := e.injective h; omega
  · exact Set.infinite_range_of_injective fun a b h => by have := e.injective h; omega
  · rintro _ ⟨n, rfl⟩; exact hm _
  · rintro _ ⟨n, rfl⟩; exact hm _
  · rw [Set.disjoint_left]
    rintro _ ⟨a, rfl⟩ ⟨b, h⟩
    have := e.injective h
    omega

theorem sub : good21 ⊆ good22 := by
  rintro κ ⟨h1, h2⟩
  refine ⟨h1, fun F hF hc => ?_⟩
  obtain ⟨J, hJ, h⟩ := h2 F hF hc
  obtain ⟨A, B, hA, hB, sA, sB, d⟩ := split J hJ
  refine ⟨A, B, hA, hB, fun f hf => (h f hf).subset ?_⟩
  rintro _ ⟨⟨a, ha, rfl⟩, ⟨b, hb, e⟩⟩
  exact Set.one_lt_encard_iff.mpr ⟨a, b, ⟨sA ha, rfl⟩, ⟨sB hb, e⟩, fun h =>
    Set.disjoint_left.mp d ha (h ▸ hb)⟩

theorem one_mem : ℵ₁ ∈ good21 := by
  refine ⟨aleph_one_le_continuum, fun F hF hc => ?_⟩
  have hc : F.Countable := by
    rw [← Cardinal.le_aleph0_iff_set_countable, ← Order.lt_succ_iff, Cardinal.succ_aleph0]
    exact hc
  rcases F.eq_empty_or_nonempty with rfl | ne
  · exact ⟨Set.univ, Set.infinite_univ, by simp⟩
  · obtain ⟨f, rfl⟩ := hc.exists_eq_range ne
    obtain ⟨J, hJ, h⟩ := diag f fun i => hF _ ⟨i, rfl⟩
    exact ⟨J, hJ, by rintro _ ⟨i, rfl⟩; exact h i⟩

end W4b352984

open W4b352984 in
theorem OMA.solution : type_of% @OMA.S_mo_352984_c2.main := by
  have g1 : IsGreatest good21 j21 := greatest _ _ rfl
  have g2 : IsGreatest good22 j22 := greatest _ _ rfl
  have a := g1.2 one_mem
  have b := g2.2 (sub g1.1)
  exact ⟨g1, g2, a, b, g2.1.1, fun h => le_antisymm b (g2.1.1.trans (h.trans_le a))⟩
