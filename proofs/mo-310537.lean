import OMAStatements.S_mo_310537
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_310537.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro L0 L1a L1b L2 _ _ _ _ _ _ _ _ dbar df0 df1 Dbar h
    refine ⟨?_, ?_, ?_⟩
    · ext v
      have := LinearMap.congr_fun h v
      simp only [LinearMap.comp_apply] at this
      simp [OMA.S_mo_310537.defD0, OMA.S_mo_310537.defD1, this]
    · rw [Submodule.Quotient.subsingleton_iff, LinearMap.range_eq_top]
    · intro hs y
      obtain ⟨x, hx⟩ := hs y
      exact ⟨(0, x), by simp [OMA.S_mo_310537.defD1, hx]⟩
  · refine ⟨LinearMap.id, 0, ?_, ?_⟩
    · intro hs
      obtain ⟨x, hx⟩ := hs 1
      simp at hx
    · intro y
      exact ⟨(y, 0), by simp [OMA.S_mo_310537.defD1]⟩
  · intro L0 L1a L1b L2 _ _ _ _ _ _ _ _ _ _ _ _ dbar df0 df1 Dbar h
    intro d0 d1 h0 h1 h2
    have hc : ∀ v, d1 (d0 v) = 0 := by
      intro v
      have := LinearMap.congr_fun h v
      simp only [LinearMap.comp_apply] at this
      simp [d0, d1, OMA.S_mo_310537.defD0, OMA.S_mo_310537.defD1, this]
    have hle : LinearMap.range d0 ≤ LinearMap.ker d1 := by
      rintro _ ⟨v, rfl⟩
      exact hc v
    have e1 := LinearMap.finrank_range_add_finrank_ker d0
    have e2 := LinearMap.finrank_range_add_finrank_ker d1
    have e3 := Submodule.finrank_quotient_add_finrank (LinearMap.range d1)
    have e4 := Submodule.finrank_quotient_add_finrank ((LinearMap.range d0).comap (LinearMap.ker d1).subtype)
    have e5 := (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
    have e6 : Module.finrank ℝ (L1a × L1b) = Module.finrank ℝ L1a + Module.finrank ℝ L1b := Module.finrank_prod
    have key : (h0 : ℤ) - h1 + h2 = (Module.finrank ℝ L0 : ℤ) - (Module.finrank ℝ L1a + Module.finrank ℝ L1b) + Module.finrank ℝ L2 := by
      simp only [h0, h1, h2]
      omega
    refine ⟨key, fun a b => ?_⟩
    rw [a, b] at key
    push_cast at key
    omega
  · intro l0 l1a l1b l2 g n m c1 a b
    linear_combination b - a
