import OMAStatements.S_mo_283385
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_283385.main := by
  intro α lam R Φ hα hbc hr
  obtain ⟨r₁, r₂, h1, h2, h12, hR1, hR2⟩ := hr
  have e1 := hbc r₁ h1
  have e2 := hbc r₂ h2
  have e1' : -((r₁ : ℂ)⁻¹) * deriv Φ 0 + α * Φ 0 = 0 := by
    have : R r₁ * (-((r₁ : ℂ)⁻¹) * deriv Φ 0 + α * Φ 0) = 0 := by rw [← e1]; ring
    exact (mul_eq_zero.mp this).resolve_left hR1
  have e2' : -((r₂ : ℂ)⁻¹) * deriv Φ 0 + α * Φ 0 = 0 := by
    have : R r₂ * (-((r₂ : ℂ)⁻¹) * deriv Φ 0 + α * Φ 0) = 0 := by rw [← e2]; ring
    exact (mul_eq_zero.mp this).resolve_left hR2
  have hne : ((r₂ : ℂ)⁻¹ - (r₁ : ℂ)⁻¹) ≠ 0 := by
    rw [sub_ne_zero]
    intro h
    apply h12
    have := inv_injective h
    exact_mod_cast this.symm
  have hD : deriv Φ 0 = 0 := by
    have : ((r₂ : ℂ)⁻¹ - (r₁ : ℂ)⁻¹) * deriv Φ 0 = 0 := by linear_combination e1' - e2'
    exact (mul_eq_zero.mp this).resolve_left hne
  have hP : Φ 0 = 0 := by
    rw [hD, mul_zero, zero_add] at e1'
    exact (mul_eq_zero.mp e1').resolve_left hα
  refine ⟨hP, hD, ?_⟩
  intro hd1 hd2 hode φ
  let L : ℂ × ℂ →L[ℝ] ℂ × ℂ :=
    (ContinuousLinearMap.snd ℝ ℂ ℂ).prod (-(lam • ContinuousLinearMap.fst ℝ ℂ ℂ))
  have hL : ∀ x : ℂ × ℂ, L x = (x.2, -(lam * x.1)) := by
    intro x; simp [L]
  have hf : ∀ t, HasDerivAt (fun t => (Φ t, deriv Φ t)) (L (Φ t, deriv Φ t)) t
      ∧ (Φ t, deriv Φ t) ∈ (Set.univ : Set (ℂ × ℂ)) := by
    intro t
    refine ⟨?_, trivial⟩
    rw [hL]
    have h3 : deriv (deriv Φ) t = -(lam * Φ t) := by linear_combination hode t
    have := (hd1 t).hasDerivAt.prodMk (hd2 t).hasDerivAt
    rw [h3] at this
    exact this
  have hg : ∀ t, HasDerivAt (fun _ : ℝ => ((0 : ℂ), (0 : ℂ))) (L (0, 0)) t
      ∧ ((0 : ℂ), (0 : ℂ)) ∈ (Set.univ : Set (ℂ × ℂ)) := by
    intro t
    refine ⟨?_, trivial⟩
    rw [hL]; simp only [mul_zero, neg_zero]
    exact hasDerivAt_const _ _
  have key := ODE_solution_unique_univ (v := fun _ x => L x) (s := fun _ => Set.univ)
    (t₀ := 0) (fun _ => L.lipschitz.lipschitzOnWith) hf hg (by simp [hP, hD])
  exact congrArg Prod.fst (congrFun key φ)
