import OMAStatements.S_mo_163655_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Torsion.Field
import Mathlib.Logic.ExistsUnique
import Mathlib.Tactic.Abel

open OMA.S_mo_163655_c2

theorem OMA.solution : type_of% @OMA.S_mo_163655_c2.main := by
  intro B₀ B₁ B₂ _ _ _ _ _ _ d₀ d₁ K one hone hc hconst hdiff
  intro C₀ C₁ C₂ C₃ _ _ D₀ D₁ D₂ inc₁ inc₂ av₀ av₁ av₂
  intro h₁ h₂ r₁ r₂ hz hi hj ha hb
  have exactOne (a : B₁) (b : B₀) (h : d₁ a + K b = 0) (j : d₀ b = 0) :
      (∃ u, d₀ u = a) ∧ b = 0 := by
    have he : D₁ (inc₁ (a,b)) = 0 := by rw [hi,h,j,neg_zero,hz]
    obtain ⟨u,hu⟩ := h₁ _ he
    have hh := ha u
    rw [hu,r₁,Prod.mk.injEq] at hh
    exact ⟨⟨av₀ u,hh.1.symm⟩,hh.2⟩
  refine ⟨?_,?_,?_⟩
  · intro a
    constructor
    · intro h
      exact (exactOne a 0 (by simp [h]) (by simp)).1
    · rintro ⟨u,rfl⟩
      exact hdiff u
  · rintro ⟨a,h⟩
    exact hone (exactOne (-a) one (by simp [h]) hc).2
  · intro w
    obtain ⟨x,hx⟩ := h₂ _ (hj w)
    have hh := hb x
    rw [hx,r₂,Prod.mk.injEq] at hh
    obtain ⟨c,he⟩ := hconst (av₁ x).2 (by simpa using hh.2.symm)
    have hout := hh.1.symm
    rw [he,map_smul] at hout
    refine ⟨c,⟨(av₁ x).1,hout⟩,?_⟩
    rintro t ⟨a,ha'⟩
    have ht : d₁ (a - (av₁ x).1) + K ((t-c) • one) = 0 := by
      rw [map_sub,map_smul,sub_smul]
      rw [← sub_eq_zero.mpr (ha'.trans hout.symm)]
      abel
    have heq := (exactOne _ _ ht (by simp [hc])).2
    exact sub_eq_zero.mp ((smul_eq_zero.mp heq).resolve_right hone)
