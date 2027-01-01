import OMAStatements.S_mo_397031_c2
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Quotient.Basic

open OMA.S_mo_397031_c2

theorem OMA.solution : type_of% @OMA.S_mo_397031_c2.main := by
  intro A _ _ j r t ht
  let d := comparison A j r t
  let F := hodge A j r
  have test (x : A × F) : x ∈ LinearMap.ker d ↔ (x.2 : ℂ) = period A t x.1 := by
    rw [LinearMap.mem_ker]
    change period A t x.1 + -(x.2 : ℂ) = 0 ↔ _
    rw [← sub_eq_add_neg, sub_eq_zero, eq_comm]
  by_cases h : j ≤ r
  · have full (z : ℂ) : z ∈ F := by simp [F, hodge, h]
    let p : LinearMap.ker d →ₗ[A] A :=
      (LinearMap.fst A A F).comp (LinearMap.ker d).subtype
    have bij : Function.Bijective p := by
      constructor
      · intro x y he
        change x.val.1 = y.val.1 at he
        refine Subtype.ext (Prod.ext he (Subtype.ext ?_))
        exact ((test _).mp x.property).trans
          ((congrArg (period A t) he).trans ((test _).mp y.property).symm)
      · intro a
        exact ⟨⟨(a, ⟨period A t a, full _⟩), (test _).2 rfl⟩, rfl⟩
    let e := LinearEquiv.ofBijective p bij
    have sur : Function.Surjective d := by
      intro z
      refine ⟨(0, ⟨-z, full _⟩), ?_⟩
      change period A t 0 + -(-z) = z
      rw [map_zero, neg_neg, zero_add]
    exact ⟨fun _ => ⟨⟨e⟩, Submodule.Quotient.subsingleton_iff.mpr
      (LinearMap.range_eq_top.mpr sur)⟩,
      fun he => (not_lt.mpr h he).elim, ⟨fun _ => h, fun _ => e.symm.injective.nontrivial⟩⟩
  · have hz (v : F) : (v : ℂ) = 0 := by
      simpa only [F, hodge, if_neg h, Submodule.mem_bot] using v.property
    have ker : LinearMap.ker d = ⊥ := by
      apply eq_bot_iff.mpr
      intro x hx
      have he : x.1 • t = (0 : ℂ) := ((test x).mp hx).symm.trans (hz x.2)
      exact (Submodule.mem_bot A).2
        (Prod.ext ((smul_eq_zero.mp he).resolve_right ht) (Subtype.ext (hz x.2)))
    have image : LinearMap.range d = LinearMap.range (period A t) := by
      apply Submodule.ext
      intro z
      constructor
      · rintro ⟨x, rfl⟩
        refine ⟨x.1, ?_⟩
        change period A t x.1 = period A t x.1 + -(x.2 : ℂ)
        rw [hz, neg_zero, add_zero]
      · rintro ⟨a, rfl⟩
        refine ⟨(a, 0), ?_⟩
        change period A t a + -(0 : ℂ) = _
        rw [neg_zero, add_zero]
    refine ⟨fun he => (h he).elim, fun _ => ⟨ker,
      ⟨Submodule.quotEquivOfEq _ _ image⟩⟩, ?_⟩
    change Nontrivial (LinearMap.ker d) ↔ _
    rw [ker]
    exact ⟨fun hn => (not_nontrivial _ hn).elim, fun he => (h he).elim⟩
