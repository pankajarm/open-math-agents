import OMAStatements.S_mo_290561
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_290561

theorem OMA.solution : type_of% @OMA.S_mo_290561.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ C E F
    have h2 := C.two_mul_inv2
    have h3 := C.three_mul_inv3
    cases E; cases F
    simp only [chernChar, whitneySum, chowAdd, ChowClass.mk.injEq]
    refine ⟨trivial, trivial, ?_, ?_⟩
    · grind
    · grind
  · intro R _ C E
    have h2 := C.two_mul_inv2
    have h3 := C.three_mul_inv3
    cases E
    simp only [chernFromChar, chernChar, BundleChern.mk.injEq]
    refine ⟨trivial, trivial, ?_, ?_⟩
    · grind
    · grind
  · intro R _ C a
    have h2 := C.two_mul_inv2
    have h3 := C.three_mul_inv3
    cases a
    simp only [chernChar, chernFromChar, ChowClass.mk.injEq]
    refine ⟨trivial, trivial, ?_, ?_⟩
    · grind
    · grind
  · intro R _ C d₁ d₂
    have h2 := C.two_mul_inv2
    have h3 := C.three_mul_inv3
    simp only [chernChar, lineBundle, chowMul, ChowClass.mk.injEq]
    refine ⟨by ring, by ring, ?_, ?_⟩
    · grind
    · grind
  · intro R _ C E
    have h2 := C.two_mul_inv2
    have h3 := C.three_mul_inv3
    cases E
    simp only [chernChar]
    refine ⟨fun h0 => ⟨h0, trivial⟩, fun h0 h1 => ⟨h0, h1, ?_⟩, fun h0 h1 h2' => ⟨h0, h1, ?_, ?_⟩⟩
    · subst h1; grind
    · subst h1; subst h2'; ring
    · subst h1; subst h2'; grind
