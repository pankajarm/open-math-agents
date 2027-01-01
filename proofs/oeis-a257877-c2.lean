import OMAStatements.S_oeis_a257877_c2
import Mathlib

/-!
Rule 1 of A257877 with the bound of the entry's program (Finset.Ioo (-ak) 0 in place of the printed
Finset.Ioo (1 - ak) 0, which the community review issue 122237 identifies as a misprint).

Proved here, for every a(1) >= 0 and every integer d(1): Step 2 is always available, so the rule
never comes to a halt; the term sequence and the difference sequence are each injective; every term
is nonnegative, and positive once a(1) > 0; and every difference after the first is nonzero. That is
one half of each of the entry's two permutation claims; surjectivity is not settled here.

The argument: only finitely many positive steps are barred by a finite history, which gives Step 2 a
least candidate; hence the chosen step is always new as a difference, always lands on a term not yet
produced, and under the corrected bound never lands below 1. Injectivity follows because the history
list holds exactly the terms and differences produced so far.
-/

namespace L_oeis_a257877_c2

open OMA.S_oeis_a257877_c2

/-- Step 2 always has a candidate: only finitely many positive steps are barred. -/
lemma posNe (L : List (ℤ × ℤ)) : (posCands L).Nonempty := by
  classical
  obtain ⟨h, hh⟩ := Infinite.exists_notMem_finset
    (insert 0 (((L.map Prod.snd).toFinset.image Int.toNat) ∪
      ((L.map Prod.fst).toFinset.image (fun x => (x - lastA L).toNat))))
  refine ⟨h, ?_, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos h with rfl | hp
    · exact absurd (Finset.mem_insert_self 0 _) hh
    · exact hp
  · intro hD
    exact hh (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image.2 ⟨(h : ℤ), List.mem_toFinset.2 hD, by simp⟩)))
  · intro hA
    exact hh (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image.2 ⟨lastA L + (h : ℤ), List.mem_toFinset.2 hA, by simp⟩)))

/-- The four properties of the chosen step. -/
lemma hProps (L : List (ℤ × ℤ)) (ha : 0 ≤ lastA L) :
    (next L).2 ∉ L.map Prod.snd ∧ (next L).1 ∉ L.map Prod.fst ∧
      (next L).2 ≠ 0 ∧ 1 ≤ (next L).1 := by
  classical
  unfold next
  split_ifs with hS
  · have m := Finset.max'_mem _ hS
    generalize (negCands L).max' hS = x at m ⊢
    simp only [negCands, Finset.mem_filter, Finset.mem_Ioo] at m
    obtain ⟨⟨hlo, hhi⟩, hD, hA⟩ := m
    exact ⟨hD, hA, by omega, by omega⟩
  · have m : 0 < sInf (posCands L) ∧ ((sInf (posCands L) : ℕ) : ℤ) ∉ L.map Prod.snd ∧
        lastA L + ((sInf (posCands L) : ℕ) : ℤ) ∉ L.map Prod.fst := Nat.sInf_mem (posNe L)
    obtain ⟨h1, h2, h3⟩ := m
    exact ⟨h2, h3, by omega, by omega⟩

lemma stepEq (a1 : ℕ) (d1 : ℤ) (n : ℕ) :
    aSeq a1 d1 (n + 1) = (next (states a1 d1 n)).1 := by
  simp only [aSeq, states, lastA, List.headD_cons]

lemma dStepEq (a1 : ℕ) (d1 : ℤ) (n : ℕ) :
    dSeq a1 d1 (n + 1) = (next (states a1 d1 n)).2 := by
  simp only [dSeq, states, List.headD_cons]

lemma headEq (a1 : ℕ) (d1 : ℤ) (n : ℕ) : lastA (states a1 d1 n) = aSeq a1 d1 n := rfl

lemma aNonneg (a1 : ℕ) (d1 : ℤ) : ∀ n, 0 ≤ aSeq a1 d1 n ∧ (0 < n → 1 ≤ aSeq a1 d1 n) := by
  intro n
  induction n with
  | zero => exact ⟨by simp [aSeq, states, lastA], by omega⟩
  | succ n ih =>
    obtain ⟨-, -, -, h4⟩ := hProps (states a1 d1 n) (by rw [headEq]; exact ih.1)
    rw [stepEq a1 d1 n]
    exact ⟨by omega, fun _ => by omega⟩

lemma aMem (a1 : ℕ) (d1 : ℤ) : ∀ n m, m ≤ n → aSeq a1 d1 m ∈ (states a1 d1 n).map Prod.fst := by
  intro n
  induction n with
  | zero =>
    intro m hm
    obtain rfl : m = 0 := by omega
    simp [aSeq, states, lastA]
  | succ n ih =>
    intro m hm
    rcases (by omega : m ≤ n ∨ m = n + 1) with h | rfl
    · simp only [states, List.map_cons]
      exact List.mem_cons_of_mem _ (ih m h)
    · rw [stepEq a1 d1 n]
      simp only [states, List.map_cons]
      exact List.mem_cons_self

lemma dMem (a1 : ℕ) (d1 : ℤ) : ∀ n m, m ≤ n → dSeq a1 d1 m ∈ (states a1 d1 n).map Prod.snd := by
  intro n
  induction n with
  | zero =>
    intro m hm
    obtain rfl : m = 0 := by omega
    simp [dSeq, states]
  | succ n ih =>
    intro m hm
    rcases (by omega : m ≤ n ∨ m = n + 1) with h | rfl
    · simp only [states, List.map_cons]
      exact List.mem_cons_of_mem _ (ih m h)
    · rw [dStepEq a1 d1 n]
      simp only [states, List.map_cons]
      exact List.mem_cons_self

lemma aInj (a1 : ℕ) (d1 : ℤ) : Function.Injective (aSeq a1 d1) := by
  have key : ∀ n m, m < n → aSeq a1 d1 m ≠ aSeq a1 d1 n := by
    intro n m hmn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    obtain ⟨-, h2, -, -⟩ :=
      hProps (states a1 d1 k) (by rw [headEq]; exact (aNonneg a1 d1 k).1)
    intro hEq
    apply h2
    rw [← stepEq a1 d1 k, ← hEq]
    exact aMem a1 d1 k m (by omega)
  intro x y hxy
  rcases lt_trichotomy x y with h | h | h
  · exact absurd hxy (key y x h)
  · exact h
  · exact absurd hxy.symm (key x y h)

lemma dInj (a1 : ℕ) (d1 : ℤ) : Function.Injective (dSeq a1 d1) := by
  have key : ∀ n m, m < n → dSeq a1 d1 m ≠ dSeq a1 d1 n := by
    intro n m hmn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    obtain ⟨h1, -, -, -⟩ :=
      hProps (states a1 d1 k) (by rw [headEq]; exact (aNonneg a1 d1 k).1)
    intro hEq
    apply h1
    rw [← dStepEq a1 d1 k, ← hEq]
    exact dMem a1 d1 k m (by omega)
  intro x y hxy
  rcases lt_trichotomy x y with h | h | h
  · exact absurd hxy (key y x h)
  · exact h
  · exact absurd hxy.symm (key x y h)

end L_oeis_a257877_c2

open L_oeis_a257877_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a257877_c2.main := by
  refine ⟨fun L => posNe L, fun a1 d1 => ⟨aInj a1 d1, dInj a1 d1,
    fun n => (aNonneg a1 d1 n).1, fun hp n => ?_, fun n => ?_⟩⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [OMA.S_oeis_a257877_c2.aSeq, OMA.S_oeis_a257877_c2.states,
        OMA.S_oeis_a257877_c2.lastA, List.headD_cons]
      exact_mod_cast hp
    · have := (aNonneg a1 d1 n).2 hn; omega
  · obtain ⟨-, -, h3, -⟩ :=
      hProps (OMA.S_oeis_a257877_c2.states a1 d1 n) (by rw [headEq]; exact (aNonneg a1 d1 n).1)
    rw [dStepEq a1 d1 n]
    exact h3
