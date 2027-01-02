import OMAStatements.S_mo_511359_c2
import Mathlib

namespace W511359

open scoped Manifold

lemma no_pou (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (M : Type) [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M] [CompactSpace M] [ConnectedSpace M]
    (ι : Type) [Fintype ι] (φ : ι → M → ℂ) (U : ι → Set M)
    (hφ : ∀ i, MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) (φ i)) (hsum : ∀ x, ∑ i, φ i x = 1)
    (hsupp : ∀ i, Function.support (φ i) ⊆ U i) : ∃ i, U i = Set.univ := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  have hne : ∑ i, φ i x₀ ≠ 0 := by rw [hsum x₀]; exact one_ne_zero
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  refine ⟨i, Set.eq_univ_of_forall fun x => hsupp i ?_⟩
  have hc : φ i x = φ i x₀ := (hφ i).apply_eq_of_compactSpace x x₀
  show φ i x ≠ 0
  rw [hc]
  exact hi

lemma diff_iff (V : Type) [AddCommGroup V] [Module ℂ V] (ω : V →ₗ[ℂ] V →ₗ[ℂ] ℂ)
    (hskew : ∀ x y : V, ω x y = -ω y x) (hbij : Function.Bijective ω)
    (S : V →ₗ[ℂ] V →ₗ[ℂ] V) :
    ((∀ x y, S x y = S y x) ∧ ∀ x y z, ω (S x y) z + ω y (S x z) = 0) ↔
      ∀ x y z, ω (S x y) z = ω (S y x) z ∧ ω (S x y) z = ω (S x z) y := by
  constructor
  · rintro ⟨hsym, hcomp⟩ x y z
    refine ⟨by rw [hsym], ?_⟩
    have h1 := hcomp x y z
    have h2 := hskew y (S x z)
    linear_combination h1 - h2
  · intro h
    refine ⟨fun x y => ?_, fun x y z => ?_⟩
    · apply hbij.1
      ext z
      exact (h x y z).1
    · rw [(h x y z).2, hskew y (S x z)]
      ring

lemma from_cubic (V : Type) [AddCommGroup V] [Module ℂ V] (ω : V →ₗ[ℂ] V →ₗ[ℂ] ℂ)
    (hbij : Function.Bijective ω) (T : V →ₗ[ℂ] V →ₗ[ℂ] V →ₗ[ℂ] ℂ) :
    ∃! S : V →ₗ[ℂ] V →ₗ[ℂ] V, ∀ x y z, ω (S x y) z = T x y z := by
  let e : V ≃ₗ[ℂ] (V →ₗ[ℂ] ℂ) := LinearEquiv.ofBijective ω hbij
  refine ⟨T.compr₂ e.symm.toLinearMap, fun x y z => ?_, fun S' hS' => ?_⟩
  · have : ω (e.symm (T x y)) = T x y := by
      have := e.apply_symm_apply (T x y)
      simpa [e] using this
    simp only [LinearMap.compr₂_apply, LinearEquiv.coe_coe]
    rw [this]
  · apply LinearMap.ext₂
    intro x y
    apply hbij.1
    have h1 : ω (e.symm (T x y)) = T x y := by
      have := e.apply_symm_apply (T x y)
      simpa [e] using this
    ext z
    simp only [LinearMap.compr₂_apply, LinearEquiv.coe_coe]
    rw [h1, hS' x y z]

end W511359

theorem OMA.solution : type_of% @OMA.S_mo_511359_c2.main := by
  refine ⟨fun E _ _ M _ _ _ _ _ ι _ φ U hφ hsum hsupp =>
    W511359.no_pou E M ι φ U hφ hsum hsupp, fun V _ _ ω hskew hbij =>
    ⟨W511359.diff_iff V ω hskew hbij, fun T hT => ?_⟩⟩
  obtain ⟨S, hS, huniq⟩ := W511359.from_cubic V ω hbij T
  have hprops := (W511359.diff_iff V ω hskew hbij S).2 (fun x y z => by
    rw [hS, hS, hS]; exact hT x y z)
  exact ⟨S, ⟨hS, hprops⟩, fun S' hS' => huniq S' hS'.1⟩
