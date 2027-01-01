import OMAStatements.S_oeis_a257878_c2
import Mathlib

/-!
Rule 1 of A257878 with the bound of the entry's program (Finset.Ioo (-a) 0 in place of the printed
Finset.Ioo (1 - a) 0, which the community review issue 122239 identifies as a misprint).

Proved here, for every a(1) >= 0 and every integer d(1): Step 2 is always available, so the rule
never comes to a halt; the term sequence and the difference sequence are each injective; every term
is nonnegative, and positive once a(1) > 0; and every difference after the first is nonzero.
This is one half of each of the entry's two permutation claims; surjectivity is not settled.

The argument: only finitely many positive steps are barred at any stage, which gives Step 2 a least
candidate, hence the chosen step is always new as a difference and always lands on a new term and,
under the corrected bound, never below 1.  Injectivity then follows from the invariant that the two
stored finite sets hold exactly the terms and differences produced so far.
-/

namespace L_oeis_a257878_c2

open OMA.S_oeis_a257878_c2

/-- Step 2 always has a candidate: only finitely many positive integers are barred. -/
lemma posNe (A D : Finset ℤ) (a : ℤ) : (posCands A D a).Nonempty := by
  classical
  obtain ⟨h, hh⟩ := Infinite.exists_notMem_finset
    (insert 0 ((D.image Int.toNat) ∪ (A.image (fun x => (x - a).toNat))))
  refine ⟨h, ?_, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos h with rfl | hp
    · exact absurd (Finset.mem_insert_self 0 _) hh
    · exact hp
  · intro hD
    exact hh (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image.2 ⟨(h : ℤ), hD, by simp⟩)))
  · intro hA
    exact hh (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image.2 ⟨a + (h : ℤ), hA, by simp⟩)))

/-- The four properties of the chosen step: it is new as a difference, it lands on a new term,
it is nonzero, and it keeps the sequence at or above 1. -/
lemma hProps (A D : Finset ℤ) (a : ℤ) (ha : 0 ≤ a) :
    nextH A D a ∉ D ∧ a + nextH A D a ∉ A ∧ nextH A D a ≠ 0 ∧ 1 ≤ a + nextH A D a := by
  classical
  unfold nextH
  split_ifs with hne
  · have m := Finset.max'_mem _ hne
    generalize (negCands A D a).max' hne = x at m ⊢
    simp only [negCands, Finset.mem_filter, Finset.mem_Ioo] at m
    obtain ⟨⟨hlo, hhi⟩, hD, hA⟩ := m
    exact ⟨hD, hA, by omega, by omega⟩
  · have m : 0 < sInf (posCands A D a) ∧ ((sInf (posCands A D a) : ℕ) : ℤ) ∉ D ∧
        a + ((sInf (posCands A D a) : ℕ) : ℤ) ∉ A := Nat.sInf_mem (posNe A D a)
    obtain ⟨h1, h2, h3⟩ := m
    exact ⟨h2, h3, by omega, by omega⟩

lemma stepEq (a1 d1 : ℤ) (n : ℕ) :
    aSeq a1 d1 (n + 1) = aSeq a1 d1 n + nextH (st a1 d1 n).1 (st a1 d1 n).2.1 (aSeq a1 d1 n) := by
  simp only [aSeq, st]

lemma dStepEq (a1 d1 : ℤ) (n : ℕ) :
    dSeq a1 d1 (n + 1) = nextH (st a1 d1 n).1 (st a1 d1 n).2.1 (aSeq a1 d1 n) := by
  simp only [dSeq, aSeq, st]

lemma aNonneg (a1 d1 : ℤ) (ha : 0 ≤ a1) : ∀ n, 0 ≤ aSeq a1 d1 n ∧ (0 < n → 1 ≤ aSeq a1 d1 n) := by
  intro n
  induction n with
  | zero => exact ⟨by simpa [aSeq, st] using ha, by omega⟩
  | succ n ih =>
    obtain ⟨-, -, -, h4⟩ := hProps (st a1 d1 n).1 (st a1 d1 n).2.1 (aSeq a1 d1 n) ih.1
    rw [stepEq a1 d1 n]
    exact ⟨by omega, fun _ => by omega⟩

lemma aMem (a1 d1 : ℤ) : ∀ n m, m ≤ n → aSeq a1 d1 m ∈ (st a1 d1 n).1 := by
  intro n
  induction n with
  | zero =>
    intro m hm
    obtain rfl : m = 0 := by omega
    simp [aSeq, st]
  | succ n ih =>
    intro m hm
    rcases (by omega : m ≤ n ∨ m = n + 1) with h | rfl
    · simp only [st]
      exact Finset.mem_insert_of_mem (ih m h)
    · simp only [st, aSeq]
      exact Finset.mem_insert_self _ _

lemma dMem (a1 d1 : ℤ) : ∀ n m, m ≤ n → dSeq a1 d1 m ∈ (st a1 d1 n).2.1 := by
  intro n
  induction n with
  | zero =>
    intro m hm
    obtain rfl : m = 0 := by omega
    simp [dSeq, st]
  | succ n ih =>
    intro m hm
    rcases (by omega : m ≤ n ∨ m = n + 1) with h | rfl
    · simp only [st]
      exact Finset.mem_insert_of_mem (ih m h)
    · simp only [st, dSeq]
      exact Finset.mem_insert_self _ _

lemma aInj (a1 d1 : ℤ) (ha : 0 ≤ a1) : Function.Injective (aSeq a1 d1) := by
  have key : ∀ n m, m < n → aSeq a1 d1 m ≠ aSeq a1 d1 n := by
    intro n m hmn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    obtain ⟨-, h2, -, -⟩ :=
      hProps (st a1 d1 k).1 (st a1 d1 k).2.1 (aSeq a1 d1 k) (aNonneg a1 d1 ha k).1
    intro hEq
    apply h2
    rw [← stepEq a1 d1 k, ← hEq]
    exact aMem a1 d1 k m (by omega)
  intro x y hxy
  rcases lt_trichotomy x y with h | h | h
  · exact absurd hxy (key y x h)
  · exact h
  · exact absurd hxy.symm (key x y h)

lemma dInj (a1 d1 : ℤ) (ha : 0 ≤ a1) : Function.Injective (dSeq a1 d1) := by
  have key : ∀ n m, m < n → dSeq a1 d1 m ≠ dSeq a1 d1 n := by
    intro n m hmn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    obtain ⟨h1, -, -, -⟩ :=
      hProps (st a1 d1 k).1 (st a1 d1 k).2.1 (aSeq a1 d1 k) (aNonneg a1 d1 ha k).1
    intro hEq
    apply h1
    rw [← dStepEq a1 d1 k, ← hEq]
    exact dMem a1 d1 k m (by omega)
  intro x y hxy
  rcases lt_trichotomy x y with h | h | h
  · exact absurd hxy (key y x h)
  · exact h
  · exact absurd hxy.symm (key x y h)

end L_oeis_a257878_c2

open L_oeis_a257878_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a257878_c2.main := by
  refine ⟨fun A D a => posNe A D a, fun a1 d1 ha => ⟨aInj a1 d1 ha, dInj a1 d1 ha,
    fun n => (aNonneg a1 d1 ha n).1, fun hp n => ?_, fun n => ?_⟩⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa [OMA.S_oeis_a257878_c2.aSeq, OMA.S_oeis_a257878_c2.st] using hp
    · have := (aNonneg a1 d1 ha n).2 hn; omega
  · obtain ⟨-, -, h3, -⟩ := hProps (OMA.S_oeis_a257878_c2.st a1 d1 n).1
      (OMA.S_oeis_a257878_c2.st a1 d1 n).2.1 (OMA.S_oeis_a257878_c2.aSeq a1 d1 n)
      (aNonneg a1 d1 ha n).1
    rw [dStepEq a1 d1 n]
    exact h3
