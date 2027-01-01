import OMAStatements.S_mo_107405_c2
import Mathlib

namespace W107405

open OMA.S_mo_107405_c2

theorem z4_cases : ∀ x : ZMod 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide

theorem baer : Module.Baer (ZMod 4) (ZMod 4) := by
  intro I g
  have gc : ∀ (x y : ZMod 4) (hx : x ∈ I) (hy : y ∈ I), x = y → g ⟨x, hx⟩ = g ⟨y, hy⟩ := by
    rintro x y hx hy rfl
    rfl
  have hg : ∀ (x y : ZMod 4) (hy : y ∈ I), g ⟨x * y, I.mul_mem_left x hy⟩ = x * g ⟨y, hy⟩ := by
    intro x y hy
    have h := g.map_smul x ⟨y, hy⟩
    rw [smul_eq_mul] at h
    rw [← h]
    rfl
  have g0 : ∀ h0 : (0 : ZMod 4) ∈ I, g ⟨0, h0⟩ = 0 := by
    intro h0
    exact g.map_zero
  by_cases h1 : (1 : ZMod 4) ∈ I
  · refine ⟨LinearMap.toSpanSingleton (ZMod 4) (ZMod 4) (g ⟨1, h1⟩), fun x hx => ?_⟩
    rw [LinearMap.toSpanSingleton_apply, smul_eq_mul, ← hg x 1 h1]
    exact gc _ _ _ _ (mul_one x)
  have h3 : (3 : ZMod 4) ∉ I := by
    intro h3
    apply h1
    have := I.mul_mem_left 3 h3
    have e : (3 : ZMod 4) * 3 = 1 := by decide
    rwa [e] at this
  have hI : ∀ x ∈ I, x = 0 ∨ x = 2 := by
    intro x hx
    rcases z4_cases x with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact absurd hx h1
    · exact Or.inr rfl
    · exact absurd hx h3
  by_cases h2 : (2 : ZMod 4) ∈ I
  · have hb : 2 * g ⟨2, h2⟩ = 0 := by
      rw [← hg 2 2 h2]
      rw [gc (2 * 2) 0 (I.mul_mem_left 2 h2) (I.zero_mem) (by decide)]
      exact g0 _
    have hb' : g ⟨2, h2⟩ = 0 ∨ g ⟨2, h2⟩ = 2 := by
      rcases z4_cases (g ⟨2, h2⟩) with h | h | h | h
      · exact Or.inl h
      · rw [h] at hb; exact absurd hb (by decide)
      · exact Or.inr h
      · rw [h] at hb; exact absurd hb (by decide)
    rcases hb' with hb0 | hb2
    · refine ⟨0, fun x hx => ?_⟩
      rcases hI x hx with rfl | rfl
      · rw [g0]; rfl
      · rw [hb0]; rfl
    · refine ⟨LinearMap.id, fun x hx => ?_⟩
      rcases hI x hx with rfl | rfl
      · rw [g0]; rfl
      · rw [hb2]; rfl
  · refine ⟨0, fun x hx => ?_⟩
    rcases hI x hx with rfl | rfl
    · rw [g0]; rfl
    · exact absurd hx h2

theorem d_apply (x : ZMod 4) : d x = 2 * x := rfl

theorem two_mem (r : ZMod 4) : 2 * r ∈ Ideal.span {(2 : ZMod 4)} :=
  Ideal.mul_mem_right r _ (Ideal.subset_span rfl)

theorem span_le : Ideal.span {(2 : ZMod 4)} ≤ LinearMap.ker d := by
  intro x hx
  rw [Ideal.mem_span_singleton'] at hx
  obtain ⟨a, rfl⟩ := hx
  rw [LinearMap.mem_ker, d_apply]
  rcases z4_cases a with rfl | rfl | rfl | rfl <;> decide

end W107405

open W107405 in
theorem OMA.solution : type_of% @OMA.S_mo_107405_c2.main := by
  refine ⟨baer.injective, ?_, ?_, ?_⟩
  · ext x
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    simp only [W107405.d_apply]
    revert x
    decide
  · intro ψ
    apply LinearMap.ext
    intro q
    induction q using Submodule.Quotient.induction_on with
    | H r =>
      rw [LinearMap.comp_apply, W107405.d_apply, LinearMap.zero_apply]
      have h : (2 : ZMod 4) • (Submodule.Quotient.mk r :
          ZMod 4 ⧸ Ideal.span {(2 : ZMod 4)}) = 0 := by
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul]
        exact two_mem r
      rw [← smul_eq_mul, ← ψ.map_smul, h, map_zero]
  · refine ⟨(Ideal.span {(2 : ZMod 4)}).liftQ OMA.S_mo_107405_c2.d span_le, fun h => ?_⟩
    have := LinearMap.congr_fun h (Submodule.Quotient.mk 1)
    rw [Submodule.liftQ_apply, W107405.d_apply, LinearMap.zero_apply] at this
    exact absurd this (by decide)
