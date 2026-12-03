import OMAStatements.S_mo_293020
import Mathlib

namespace OMA.W264Q

open OMA.S_mo_293020

theorem total_cons {k m : ℕ} (j : Fin (2 * k)) (y : Fin m → Fin (2 * k)) :
    total (Fin.cons j y : Fin (m + 1) → Fin (2 * k)) = face j + total y := by
  unfold total
  rw [Fin.sum_univ_succ]
  simp

theorem card_eq (k m : ℕ) (s : ℤ) :
    Nat.card {x : Fin m → Fin (2 * k) // total x = s} = ways k m s := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  induction m generalizing s with
  | zero =>
    simp [ways, total]
    by_cases hs : s = 0
    · simp [hs]
    · simp [hs, Ne.symm hs]
  | succ m ih =>
    rw [ways, ← (Fin.consEquiv fun _ => Fin (2 * k)).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← ih (s - face j)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [show (Fin.consEquiv fun _ => Fin (2 * k)) (j, y) =
      (Fin.cons j y : Fin (m + 1) → Fin (2 * k)) from rfl, total_cons]
    have e : (face j + total y = s) ↔ (total y = s - face j) :=
      ⟨fun h => by linarith, fun h => by linarith⟩
    exact if_congr e rfl rfl

theorem face_abs {k : ℕ} (j : Fin (2 * k)) : |face j| ≤ 2 * (k : ℤ) - 1 := by
  unfold face
  have := j.isLt
  rw [abs_le]
  constructor <;> omega

theorem ways_support (k m : ℕ) (s : ℤ) (h : ways k m s ≠ 0) :
    |s| ≤ m * (2 * (k : ℤ) - 1) := by
  induction m generalizing s with
  | zero =>
    simp only [ways] at h
    split_ifs at h with hs
    · simp [hs]
    · exact absurd rfl h
  | succ m ih =>
    simp only [ways] at h
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h1 := ih _ hj
    have h2 := face_abs j
    have h3 : |s| ≤ |s - face j| + |face j| := by
      have := abs_add_le (s - face j) (face j)
      simpa using this
    push_cast
    linarith

end OMA.W264Q

theorem OMA.solution : type_of% @OMA.S_mo_293020.main := by
  refine ⟨OMA.W264Q.card_eq, ?_⟩
  intro n m k hk B
  have hm : ∀ (k m : ℕ) (s : ℤ), OMA.S_mo_293020.mass k m s =
      (OMA.S_mo_293020.ways k m s : ℚ) / (2 * (k : ℚ)) ^ m := by
    intro k m s
    unfold OMA.S_mo_293020.mass
    rw [OMA.W264Q.card_eq]
  have h2 : ∀ s : ℤ, |OMA.S_mo_293020.mass 1 n s - OMA.S_mo_293020.mass k m s| =
      |(OMA.S_mo_293020.ways 1 n s : ℚ) / 2 ^ n -
        (OMA.S_mo_293020.ways k m s : ℚ) / (2 * (k : ℚ)) ^ m| := by
    intro s
    rw [hm, hm]
    norm_num
  simp only [h2]
  apply tsum_eq_sum
  intro s hs
  have hB : B < |s| := by
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hs
    rw [lt_abs]
    rcases hs with h | h
    · right; linarith
    · left; exact h
  have hB1 : (n : ℤ) ≤ B := le_max_left _ _
  have hB2 : (m : ℤ) * (2 * (k : ℤ) - 1) ≤ B := le_max_right _ _
  have z1 : OMA.S_mo_293020.ways 1 n s = 0 := by
    by_contra h
    have := OMA.W264Q.ways_support 1 n s h
    push_cast at this
    linarith
  have z2 : OMA.S_mo_293020.ways k m s = 0 := by
    by_contra h
    have := OMA.W264Q.ways_support k m s h
    linarith
  rw [z1, z2]
  simp
