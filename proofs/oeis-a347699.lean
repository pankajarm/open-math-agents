import OMAStatements.S_oeis_a347699
import Mathlib

namespace OMA.W223.A347699
open OMA.S_oeis_a347699

def S (k : ℕ) : Multiset {s : Finset (Fin k) // s.Nonempty} :=
  (Finset.univ : Finset (Fin k)).val.map singletonColumn

lemma S_card (k : ℕ) : (S k).card = k := by simp [S]

lemma singleton_inj (k : ℕ) : Function.Injective (@singletonColumn k) := by
  intro i j h
  have := congrArg Subtype.val h
  simpa [singletonColumn] using this

lemma S_nodup (k : ℕ) : (S k).Nodup :=
  Multiset.Nodup.map (singleton_inj k) Finset.univ.nodup

lemma S_le (k : ℕ) (m : Multiset {s : Finset (Fin k) // s.Nonempty})
    (h : ∀ i, singletonColumn i ∈ m) : S k ≤ m := by
  rw [Multiset.le_iff_subset (S_nodup k)]
  intro x hx
  simp only [S, Multiset.mem_map] at hx
  obtain ⟨i, _, rfl⟩ := hx
  exact h i

lemma S_map (k : ℕ) (σ : Equiv.Perm (Fin k)) : (S k).map (relabel σ) = S k := by
  have h1 : ∀ i, relabel σ (singletonColumn i) = singletonColumn (σ i) := by
    intro i
    apply Subtype.ext
    simp [relabel, singletonColumn]
  simp only [S, Multiset.map_map]
  have : (relabel σ ∘ singletonColumn) = singletonColumn ∘ σ := funext h1
  rw [this, ← Multiset.map_map, Multiset.map_univ_val_equiv]

def toCov (k l : ℕ) (a : nonzeroMatrices k l) : minimalCovers k l :=
  ⟨a.1 + S k, by rw [Multiset.card_add, S_card, a.2]; omega, fun i => by
    apply Multiset.mem_add.2; right; simp [S]⟩

def toMat (k l : ℕ) (m : minimalCovers k l) : nonzeroMatrices k l :=
  ⟨m.1 - S k, by rw [Multiset.card_sub (S_le k m.1 m.2.2), S_card, m.2.1]; omega⟩

theorem aux : ∀ (k l : ℕ), 0 < k →
      Nonempty (Quot (@matrixRel k l) ≃ Quot (@coverRel k l)) := by
  intro k l _
  refine ⟨Equiv.mk (Quot.map (toCov k l) ?_) (Quot.map (toMat k l) ?_) ?_ ?_⟩
  · rintro a b ⟨σ, h⟩
    refine ⟨σ, ?_⟩
    simp only [toCov, Multiset.map_add, S_map, h]
  · rintro a b ⟨σ, h⟩
    refine ⟨σ, ?_⟩
    simp only [toMat]
    have ha : a.1 = (a.1 - S k) + S k := (tsub_add_cancel_of_le (S_le k a.1 a.2.2)).symm
    have hb : b.1 = (a.1 - S k).map (relabel σ) + S k := by
      rw [← h]; conv_lhs => rw [ha]
      rw [Multiset.map_add, S_map]
    rw [hb, add_tsub_cancel_right]
  · intro x
    induction x using Quot.ind with
    | mk a =>
      show Quot.mk _ (toMat k l (toCov k l a)) = Quot.mk _ a
      congr 1
      apply Subtype.ext
      simp [toMat, toCov]
  · intro x
    induction x using Quot.ind with
    | mk a =>
      show Quot.mk _ (toCov k l (toMat k l a)) = Quot.mk _ a
      congr 1
      apply Subtype.ext
      simp only [toMat, toCov]
      exact tsub_add_cancel_of_le (S_le k a.1 a.2.2)

end OMA.W223.A347699

theorem OMA.solution : type_of% @OMA.S_oeis_a347699.main := OMA.W223.A347699.aux
