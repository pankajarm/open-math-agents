import OMAStatements.S_mo_387203_c2
import Mathlib

namespace MO387203C2

open OMA.S_mo_387203_c2

lemma enc_sum {n : ℕ} (M : ℤ) (v : Fin n → ℤ × ℤ) (S : Finset (Fin n)) :
    ∑ i ∈ S, enc M (v i) = (∑ i ∈ S, v i).1 + M * (∑ i ∈ S, v i).2 := by
  simp only [enc, Finset.sum_add_distrib, Prod.fst_sum, Prod.snd_sum, Finset.mul_sum]

lemma abs_fst_sum_le {n : ℕ} (v : Fin n → ℤ × ℤ) (S : Finset (Fin n)) :
    |(∑ i ∈ S, v i).1| ≤ ∑ i, |(v i).1| := by
  rw [Prod.fst_sum]
  calc |∑ i ∈ S, (v i).1| ≤ ∑ i ∈ S, |(v i).1| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |(v i).1| := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => abs_nonneg _)

lemma part1 (n : ℕ) (v : Fin n → ℤ × ℤ) (c : ℤ × ℤ) (M : ℤ) (hM : (∑ i, |(v i).1|) + |c.1| < M)
    (S : Finset (Fin n)) : (∑ i ∈ S, v i = c ↔ ∑ i ∈ S, enc M (v i) = enc M c) := by
  rw [enc_sum]
  constructor
  · intro h; rw [h]; rfl
  · intro h
    set X := (∑ i ∈ S, v i).1 with hX
    set Y := (∑ i ∈ S, v i).2 with hY
    have hb := abs_fst_sum_le v S
    rw [← hX] at hb
    have hXc : |X - c.1| < M := by
      calc |X - c.1| ≤ |X| + |c.1| := abs_sub _ _
        _ < M := by linarith
    have hEq : X - c.1 = M * (c.2 - Y) := by simp only [enc] at h; linarith
    have hY0 : c.2 - Y = 0 := by
      by_contra hne
      have h1 : 1 ≤ |c.2 - Y| := Int.one_le_abs hne
      have hMpos : 0 < M := lt_of_le_of_lt (abs_nonneg _) hXc
      have : M ≤ |X - c.1| := by
        rw [hEq, abs_mul, abs_of_pos hMpos]
        nlinarith
      linarith
    have hX' : X = c.1 := by rw [hY0, mul_zero] at hEq; linarith
    exact Prod.ext hX' (by linarith)

end MO387203C2

open OMA.S_mo_387203_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_387203_c2.main := by
  refine ⟨MO387203C2.part1, ?_, ?_⟩
  · intro M hM
    refine ⟨fun _ => (M, -1), (0, 0), ?_, Finset.univ, ?_, ?_⟩
    · simp [abs_of_pos hM]
    · simp [enc]
    · simp
  · intro n v S
    have htot : ∑ i ∈ S, v i + ∑ i ∈ Sᶜ, v i = ∑ i, v i := Finset.sum_add_sum_compl S v
    constructor
    · intro h
      rw [h] at htot
      ext
      · have := congrArg Prod.fst htot; simp at this; simp; linarith
      · have := congrArg Prod.snd htot; simp at this; simp; linarith
    · intro h
      rw [h] at htot
      ext
      · have := congrArg Prod.fst htot; simp at this; simp; linarith
      · have := congrArg Prod.snd htot; simp at this; simp; linarith
