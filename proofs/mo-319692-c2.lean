import OMAStatements.S_mo_319692_c2
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith

open OMA.S_mo_319692_c2

theorem OMA.solution : type_of% @OMA.S_mo_319692_c2.main := by
  intro G _ C h z m mz nonneg even quad base shift
  refine ⟨?_, ?_, ?_⟩
  · by_contra! bad
    let t := (mz - 2*h z + 2*m)/4
    have inf := base.2 t (by dsimp [t]; linarith)
    have bound : mz ≤ 2*t + 2*h z := by
      apply shift.1
      apply inf.mono
      rintro x ⟨hx, ht⟩
      refine ⟨hx, ?_⟩
      change h (x - z) ≤ _
      linarith [quad x z, nonneg (x + z)]
    dsimp [t] at bound
    linarith
  · by_contra! bad
    let t := (m - 2*h z + 2*mz)/4
    have inf := shift.2 t (by dsimp [t]; linarith)
    have bound : m ≤ 2*t + 2*h z := by
      apply base.1
      apply inf.mono
      rintro x ⟨hx, ht⟩
      refine ⟨hx, ?_⟩
      have q := quad (x - z) z
      rw [sub_add_cancel] at q
      change h (x - z) ≤ t at ht
      linarith [nonneg (x - z - z)]
    dsimp [t] at bound
    linarith
  · intro symm
    by_contra! bad
    let t := (mz - h z + m)/2
    have inf := base.2 t (by dsimp [t]; linarith)
    have bound : mz ≤ t + h z := by
      apply shift.1
      intro finite
      apply inf
      apply (finite.union (finite.image (fun x => -x))).subset
      rintro x ⟨hx, ht⟩
      by_cases small : h (x - z) ≤ t + h z
      · exact Or.inl ⟨hx, small⟩
      · right
        refine ⟨-x, ⟨symm x hx, ?_⟩, neg_neg x⟩
        change h (-x - z) ≤ t + h z
        rw [show -x - z = -(x+z) by rw [neg_add, sub_eq_add_neg], even]
        linarith [quad x z]
    dsimp [t] at bound
    linarith
