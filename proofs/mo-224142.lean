import OMAStatements.S_mo_224142
import Mathlib
-- Credit: @pankajarm

open Filter Topology Module

namespace OMA.X242w3d

theorem curve_mem {E L : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : L → E → ℝ) (D : L → E →L[ℝ] ℝ) (x : E)
    (hμ : ∀ ξ, HasFDerivAt (μ ξ) (D ξ) x)
    (γ : ℝ → E) (v : E) (h0 : γ 0 = x) (hγ : HasDerivAt γ v 0)
    (hev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ η, μ η (γ t) = μ η x) :
    v ∈ OMA.S_mo_224142.linearFiber D := by
  unfold OMA.S_mo_224142.linearFiber
  rw [Submodule.mem_iInf]
  intro ξ
  rw [LinearMap.mem_ker]
  have h1 : HasDerivAt (fun t => μ ξ (γ t)) (D ξ v) 0 := by
    have := hμ ξ
    rw [← h0] at this
    exact this.comp_hasDerivAt 0 hγ
  have h2 : HasDerivAt (fun t => μ ξ (γ t)) 0 0 := by
    apply (hasDerivAt_const (0:ℝ) (μ ξ x)).congr_of_eventuallyEq
    filter_upwards [hev] with t ht using ht ξ
  exact h1.unique h2

theorem solution' : type_of% @OMA.S_mo_224142.main := by
  intro E L _ _ _ _ _ _ B A μ D x hnd hrefl hμ hD hcurve
  have part1 : ∀ (γ : ℝ → E) (v : E), γ 0 = x → HasDerivAt γ v 0 →
      (∀ᶠ t in 𝓝 (0 : ℝ), ∀ η, μ η (γ t) = μ η x) → v ∈ OMA.S_mo_224142.linearFiber D :=
    fun γ v h0 hγ hev => curve_mem μ D x hμ γ v h0 hγ hev
  have part2 : OMA.S_mo_224142.linearFiber D = B.orthogonal (LinearMap.range A) := by
    ext v
    unfold OMA.S_mo_224142.linearFiber
    rw [Submodule.mem_iInf, LinearMap.BilinForm.mem_orthogonal_iff]
    constructor
    · rintro h n ⟨ξ, rfl⟩
      have := h ξ
      rw [LinearMap.mem_ker] at this
      rw [← hD]; exact this
    · intro h ξ
      rw [LinearMap.mem_ker]
      show D ξ v = 0
      rw [hD]; exact h _ ⟨ξ, rfl⟩
  refine ⟨part1, part2, ?_, ?_, ?_⟩
  · rw [part2]; exact LinearMap.BilinForm.orthogonal_orthogonal hnd hrefl _
  · rintro _ ⟨ξ, rfl⟩
    obtain ⟨γ, h0, hγ, hev⟩ := hcurve ξ
    exact part1 γ _ h0 hγ hev
  · rw [part2, LinearMap.BilinForm.finrank_orthogonal hnd]
    have h1 := LinearMap.finrank_range_add_finrank_ker A
    have h2 := Submodule.finrank_le (LinearMap.range A)
    omega

end OMA.X242w3d

theorem OMA.solution : type_of% @OMA.S_mo_224142.main := OMA.X242w3d.solution'
