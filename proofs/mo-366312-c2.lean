import OMAStatements.S_mo_366312_c2
import Mathlib

namespace W3_366312
open OMA.S_mo_366312_c2

def A6 : Fin 8 → Fin 8 → ℕ := ![![0, 5, 6, 2, 1, 3, 7, 4], ![5, 0, 7, 3, 6, 2, 4, 1],
  ![6, 7, 0, 4, 2, 1, 3, 5], ![2, 3, 4, 0, 7, 5, 1, 6], ![1, 6, 2, 7, 0, 4, 5, 3],
  ![3, 2, 1, 5, 4, 0, 6, 7], ![7, 4, 3, 1, 5, 6, 0, 2], ![4, 1, 5, 6, 3, 7, 2, 0]]

def B1 : Fin 8 → Fin 8 → ℕ := ![![0, 5, 2, 6, 1, 3, 7, 4], ![5, 0, 6, 3, 7, 2, 4, 1],
  ![2, 6, 0, 1, 4, 7, 3, 5], ![6, 3, 1, 0, 2, 4, 5, 7], ![1, 7, 4, 2, 0, 5, 6, 3],
  ![3, 2, 7, 4, 5, 0, 1, 6], ![7, 4, 3, 5, 6, 1, 0, 2], ![4, 1, 5, 7, 3, 6, 2, 0]]

def B2 : Fin 8 → Fin 8 → ℕ := ![![0, 5, 6, 2, 1, 3, 7, 4], ![5, 0, 7, 3, 6, 2, 4, 1],
  ![6, 7, 0, 1, 2, 4, 3, 5], ![2, 3, 1, 0, 4, 5, 6, 7], ![1, 6, 2, 4, 0, 7, 5, 3],
  ![3, 2, 4, 5, 7, 0, 1, 6], ![7, 4, 3, 6, 5, 1, 0, 2], ![4, 1, 5, 7, 3, 6, 2, 0]]

/-- The pattern with entries `1, 2, 3, x` on the 4th subdiagonal. -/
def sx (x : ℕ) : ℕ → ℕ := fun t => if t = 4 then x else t

lemma isC_A6 : IsCompletion 8 A6 := by unfold IsCompletion A6; decide
lemma isC_B1 : IsCompletion 8 B1 := by unfold IsCompletion B1; decide
lemma isC_B2 : IsCompletion 8 B2 := by unfold IsCompletion B2; decide
lemma ext_A6 : Extends 8 (sx 6) A6 := by unfold Extends A6 sx canon; decide
lemma ext_B1 : Extends 8 (sx 7) B1 := by unfold Extends B1 sx canon; decide
lemma ext_B2 : Extends 8 (sx 7) B2 := by unfold Extends B2 sx canon; decide
lemma valid7 : ValidPattern 8 (sx 7) := by unfold ValidPattern CanonAt canon sx; decide

/-- `Extends` only reads `s` on `1, ..., n / 2`. -/
lemma ext_congr {s s' : ℕ → ℕ} {c : Fin 8 → Fin 8 → ℕ}
    (h : ∀ t, 1 ≤ t → t ≤ 4 → s t = s' t) (hc : Extends 8 s' c) : Extends 8 s c := by
  intro u v hvu
  refine ⟨(hc u v hvu).1, fun he => ?_⟩
  have := u.isLt
  rw [(hc u v hvu).2 he, h] <;> omega

lemma valid_cases (s : ℕ → ℕ) (hs : ValidPattern 8 s) :
    (∀ t, 1 ≤ t → t ≤ 4 → s t = sx 6 t) ∨ (∀ t, 1 ≤ t → t ≤ 4 → s t = sx 7 t) := by
  have h1 := (hs 1 le_rfl (by norm_num)).2.2.2.2.1 (by unfold CanonAt canon; decide)
  have h2 := (hs 2 (by norm_num) (by norm_num)).2.2.2.2.1 (by unfold CanonAt canon; decide)
  have h3 := (hs 3 (by norm_num) (by norm_num)).2.2.2.2.1 (by unfold CanonAt canon; decide)
  obtain ⟨l4, u4, n4, m4, -, i4⟩ := hs 4 (by norm_num) (by norm_num)
  have h4 : s 4 = 6 ∨ s 4 = 7 := by
    have i1 := i4 1 le_rfl (by norm_num)
    have i2 := i4 2 (by norm_num) (by norm_num)
    have i3 := i4 3 (by norm_num) (by norm_num)
    rw [h1] at i1; rw [h2] at i2; rw [h3] at i3
    generalize s 4 = x at l4 u4 n4 m4 i1 i2 i3
    norm_num at u4
    interval_cases x <;> first
      | (left; rfl) | (right; rfl)
      | (exfalso; have := i1 rfl; omega) | (exfalso; have := i2 rfl; omega)
      | (exfalso; have := i3 rfl; omega)
      | (exfalso; revert n4; unfold CanonAt canon; decide)
      | (exfalso; revert m4; unfold CanonAt canon; decide)
  have key : ∀ t, 1 ≤ t → t ≤ 4 → t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by intro t; omega
  rcases h4 with h4 | h4
  · left; intro t ht1 ht4
    rcases key t ht1 ht4 with rfl | rfl | rfl | rfl <;> simp [sx, h1, h2, h3, h4]
  · right; intro t ht1 ht4
    rcases key t ht1 ht4 with rfl | rfl | rfl | rfl <;> simp [sx, h1, h2, h3, h4]

end W3_366312

open W3_366312 in
theorem OMA.solution : type_of% @OMA.S_mo_366312_c2.main := by
  refine ⟨fun s hs => ?_, ⟨sx 7, valid7, rfl, rfl, rfl, rfl, B1, B2,
    isC_B1, ext_B1, isC_B2, ext_B2, 0, 2, by decide, by unfold B1 B2; decide⟩⟩
  · rcases valid_cases s hs with h | h
    · exact ⟨A6, isC_A6, ext_congr h ext_A6⟩
    · exact ⟨B1, isC_B1, ext_congr h ext_B1⟩
  
