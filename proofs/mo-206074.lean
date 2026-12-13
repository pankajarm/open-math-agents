import OMAStatements.S_mo_206074
import Mathlib
-- Credit: @pankajarm

open scoped InnerProductSpace
open MeasureTheory

namespace X214G

lemma projFormula {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V]
    {K : Type*} [Group K] [MeasurableSpace K] [MeasurableMul K] (μ : Measure K)
    [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ]
    (ρ : K → V →L[ℂ] V)
    (hρ_mul : ∀ k₁ k₂ : K, ρ (k₁ * k₂) = (ρ k₁).comp (ρ k₂))
    (hρ_unit : ∀ (k : K) (u w : V), ⟪ρ k u, ρ k w⟫_ℂ = ⟪u, w⟫_ℂ)
    (hρ_int : ∀ v : V, Integrable (fun k => ρ k v) μ)
    (v₀ : V) (hv₀_norm : ‖v₀‖ = 1) (hv₀_fix : ∀ k : K, ρ k v₀ = v₀)
    (h_sph : ∀ v : V, (∀ k : K, ρ k v = v) → v ∈ Submodule.span ℂ ({v₀} : Set V))
    (v : V) : ∫ k, ρ k v ∂μ = ⟪v₀, v⟫_ℂ • v₀ := by
  set w := ∫ k, ρ k v ∂μ with hw
  have hfix : ∀ k' : K, ρ k' w = w := by
    intro k'
    rw [hw, ← (ρ k').integral_comp_comm (hρ_int v)]
    have : (fun k => ρ k' (ρ k v)) = fun k => ρ (k' * k) v := by
      funext k; rw [hρ_mul]; rfl
    rw [this]
    exact integral_mul_left_eq_self (fun k => ρ k v) k'
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (h_sph w hfix)
  have hinner : ⟪v₀, w⟫_ℂ = ⟪v₀, v⟫_ℂ := by
    rw [hw]
    have e := (innerSL ℂ v₀).integral_comp_comm (hρ_int v)
    simp only [innerSL_apply_apply] at e
    rw [← e]
    have : (fun k => ⟪v₀, ρ k v⟫_ℂ) = fun _ => ⟪v₀, v⟫_ℂ := by
      funext k
      rw [← hρ_unit k v₀ v, hv₀_fix]
    rw [this, integral_const]
    simp
  have hv0 : ⟪v₀, v₀⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hv₀_norm]; simp
  rw [← hinner, ← hc, inner_smul_right, hv0, mul_one]

end X214G

open X214G

theorem x214g_part2 :
    (∀ (m : ℕ) (_hm : 2 ≤ m) (lam : Fin m → ℤ)
      (_hdom : ∀ i j : Fin m, i ≤ j → lam j ≤ lam i)
      (_hnn : ∀ i : Fin m, 0 ≤ lam i),
      (∃ mu : Fin (m - 1) → ℤ,
        (∀ i : Fin (m - 1),
          lam ⟨i.1 + 1, by omega⟩ ≤ mu i ∧ mu i ≤ lam ⟨i.1, by omega⟩) ∧
        (∀ i : Fin (m - 1), mu i = 0)) ↔
      (∀ i : Fin m, 1 ≤ i.1 → lam i = 0)) := by
  intro m hm lam _ hnn
  constructor
  · rintro ⟨mu, h1, h2⟩ i hi
    have := (h1 ⟨i.1 - 1, by omega⟩).1
    rw [h2] at this
    have e : (⟨i.1 - 1 + 1, by omega⟩ : Fin m) = i := by ext; simp; omega
    simp only [e] at this
    have := hnn i
    omega
  · intro h
    refine ⟨fun _ => 0, fun i => ⟨?_, hnn _⟩, fun _ => rfl⟩
    rw [h _ (by simp)]

theorem OMA.solution : type_of% @OMA.S_mo_206074.main := by
  refine ⟨?_, x214g_part2⟩
  intro V _ _ _ K _ _ _ μ _ _ ρ hρ_mul hρ_unit hρ_int v₀ hv₀_norm hv₀_fix h_sph A
  let b := stdOrthonormalBasis ℂ V
  have htr : ∀ k, LinearMap.trace ℂ V (A.toLinearMap.comp (ρ k).toLinearMap) =
      ∑ i, ⟪b i, A (ρ k (b i))⟫_ℂ := fun k => by
    rw [LinearMap.trace_eq_sum_inner _ b]; rfl
  simp only [htr]
  rw [integral_finsetSum]
  · have : ∀ i, ∫ k, ⟪b i, A (ρ k (b i))⟫_ℂ ∂μ = ⟪v₀, b i⟫_ℂ * ⟪b i, A v₀⟫_ℂ := by
      intro i
      have e := (((innerSL ℂ (b i)).comp A)).integral_comp_comm (hρ_int (b i))
      simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply] at e
      rw [e, projFormula μ ρ hρ_mul hρ_unit hρ_int v₀ hv₀_norm hv₀_fix h_sph, map_smul,
        inner_smul_right]
    simp only [this]
    exact b.sum_inner_mul_inner v₀ (A v₀)
  · intro i _
    have := (((innerSL ℂ (b i)).comp A)).integrable_comp (hρ_int (b i))
    simpa using this
