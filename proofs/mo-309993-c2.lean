import OMAStatements.S_mo_309993_c2
import Mathlib

/-!
Pick `v ≠ 0` in the simple module `V`. The annihilator `m` of `v` is a maximal ideal of the
commutative ring `A = ℂ[G]`, so `K = A ⧸ m` is a field. `K` has countable dimension over `ℂ` (it is
spanned by the images of the countably many `single g 1`), while a transcendental `x ∈ K` would
give the uncountable linearly independent family `(x - c)⁻¹`, `c ∈ ℂ`. So `K` is algebraic over the
algebraically closed `ℂ`, hence `K = ℂ`, so every `a ∈ A` acts on `v` as a scalar and `V = ℂ v`.
-/

open Cardinal

theorem OMA.solution : type_of% @OMA.S_mo_309993_c2.main := by
  intro G _ _ V _ _ hV
  classical
  let : Module ℂ V := Module.compHom V (algebraMap ℂ (MonoidAlgebra ℂ G))
  show FiniteDimensional ℂ V
  have : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) V
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let A := MonoidAlgebra ℂ G
  let m : Ideal A := LinearMap.ker (LinearMap.toSpanSingleton A V v)
  have hm : m.IsMaximal := IsSimpleModule.ker_toSpanSingleton_isMaximal A hv
  let : Field (A ⧸ m) := Ideal.Quotient.field m
  have hrank : Module.rank ℂ (A ⧸ m) ≤ ℵ₀ := by
    have h1 := LinearMap.rank_le_of_surjective (Ideal.Quotient.mkₐ ℂ m).toLinearMap
      Ideal.Quotient.mk_surjective
    have h2 : Module.rank ℂ A = #G := (MonoidAlgebra.basis G ℂ).mk_eq_rank''.symm
    rw [h2] at h1
    exact h1.trans (mk_le_aleph0)
  have halg : Algebra.IsAlgebraic ℂ (A ⧸ m) := by
    refine ⟨fun x => ?_⟩
    by_contra hx
    have li := Transcendental.linearIndependent_sub_inv (F := ℂ) (E := A ⧸ m) hx
    have h3 : #ℂ ≤ Module.rank ℂ (A ⧸ m) := li.cardinal_le_rank
    rw [Cardinal.mk_complex] at h3
    exact absurd (h3.trans hrank) (not_le.mpr Cardinal.aleph0_lt_continuum)
  have hsurj : Function.Surjective (algebraMap ℂ (A ⧸ m)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral.2
  have hspan : Function.Surjective (LinearMap.toSpanSingleton ℂ V v) := by
    intro w
    obtain ⟨a, rfl⟩ := IsSimpleModule.toSpanSingleton_surjective A hv w
    obtain ⟨c, hc⟩ := hsurj (Ideal.Quotient.mk m a)
    refine ⟨c, ?_⟩
    have hmem : a - algebraMap ℂ A c ∈ m := by
      rw [← Ideal.Quotient.eq]
      rw [← hc]
      rfl
    have h0 : (a - algebraMap ℂ A c) • v = 0 := hmem
    rw [sub_smul, sub_eq_zero] at h0
    simp only [LinearMap.toSpanSingleton_apply]
    rw [h0]
    rfl
  exact Module.Finite.of_surjective (LinearMap.toSpanSingleton ℂ V v) hspan
