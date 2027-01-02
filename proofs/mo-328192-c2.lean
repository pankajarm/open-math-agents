import OMAStatements.S_mo_328192_c2
import Mathlib.CategoryTheory.Triangulated.Subcategory

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

theorem OMA.solution : type_of% @OMA.S_mo_328192_c2.main := by
  intro C D _ _ _ _ _ _ _ _ _ _ _ _ F _ _ _ P hP
  have forward (n : ℕ) (X : C) (h : P.extensionProductIter n X) :
      (P.map F).extensionProductIter n (F.obj X) := by
    induction n generalizing X with
    | zero => exact P.prop_map_obj F h
    | succ n ih =>
      rw [ObjectProperty.extensionProductIter_succ] at h ⊢
      obtain ⟨A, B, i, p, d, ht, hA, hB⟩ := h
      exact ⟨F.obj A, F.obj B, F.map i, F.map p,
        F.map d ≫ (F.commShiftIso (1 : ℤ)).hom.app A, F.map_distinguished _ ht,
        P.prop_map_obj F hA, ih B hB⟩
  have layer : P.map F ≤ F.essImage := by
    rintro Y ⟨X, _, e⟩
    exact ⟨X, e⟩
  have backward (n : ℕ) : (P.map F).extensionProductIter n ≤ F.essImage := by
    induction n with
    | zero => exact layer
    | succ n ih =>
      rw [ObjectProperty.extensionProductIter_succ]
      exact ObjectProperty.extensionProduct_le_of_isTriangulatedClosed₂ layer ih
  intro Y
  constructor
  · rintro ⟨X, ⟨e⟩⟩
    obtain ⟨n, hn⟩ := hP X
    refine ⟨n, ?_⟩
    cases n with
    | zero => exact ⟨X, hn, ⟨e⟩⟩
    | succ n =>
      have h := forward (n + 1) X hn
      rw [ObjectProperty.extensionProductIter_succ] at h ⊢
      exact ObjectProperty.prop_of_iso _ e h
  · rintro ⟨n, hn⟩
    exact backward n Y hn
