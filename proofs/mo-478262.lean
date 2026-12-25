import OMAStatements.S_mo_478262

namespace OMA.S_mo_478262.Sol4

theorem key (K : Type) [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (G : ι → Type) (V : ι → Type)
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    (ρ : ∀ i, G i → V i →ₗ[K] V i)
    (φ : ∀ i, V i →ₗ[K] K)
    (hφ : ∀ i, φ i ≠ 0)
    (hm : ∀ i, ∀ ψ : V i →ₗ[K] K, (∀ g v, ψ (ρ i g v) = ψ v) → ∃ c : K, ψ = c • φ i)
    (Φ : MultilinearMap K V K)
    (hΦ : ∀ i (g : G i) (v : ∀ j, V j), Φ (Function.update v i (ρ i g (v i))) = Φ v) :
    ∃! c : K, ∀ v : ∀ i, V i, Φ v = c * ∏ i, φ i (v i) := by
  have hu : ∀ i, ∃ x : V i, φ i x = 1 := by
    intro i
    obtain ⟨y, hy⟩ : ∃ y, φ i y ≠ 0 := by
      by_contra h
      push Not at h
      exact hφ i (LinearMap.ext h)
    exact ⟨(φ i y)⁻¹ • y, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hy]⟩
  choose u hu using hu
  have step : ∀ (w : ∀ j, V j) (i : ι) (x : V i),
      Φ (Function.update w i x) = φ i x * Φ (Function.update w i (u i)) := by
    intro w i x
    obtain ⟨d, hd⟩ := hm i (Φ.toLinearMap w i) (by
      intro g v
      simp only [MultilinearMap.toLinearMap_apply]
      have := hΦ i g (Function.update w i v)
      simpa [Function.update_idem] using this)
    have h1 : ∀ y, Φ (Function.update w i y) = d * φ i y := by
      intro y
      have := congrArg (fun f => f y) hd
      simpa [MultilinearMap.toLinearMap_apply] using this
    rw [h1, h1, hu, mul_one, mul_comm]
  have main' : ∀ v : ∀ i, V i, ∀ s : Finset ι,
      Φ (s.piecewise v u) = (∏ j ∈ s, φ j (v j)) * Φ u := by
    intro v s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.piecewise_insert, step, Finset.prod_insert hi, mul_assoc, ← ih]
      congr 2
      rw [Function.update_eq_self_iff, Finset.piecewise_eq_of_notMem _ _ _ hi]
  refine ⟨Φ u, fun v => ?_, fun c hc => ?_⟩
  · have := main' v Finset.univ
    rw [Finset.piecewise_univ] at this
    rw [this, mul_comm]
  · have := hc u
    simp [hu] at this
    exact this.symm

end OMA.S_mo_478262.Sol4

open OMA.S_mo_478262.Sol4 in
theorem OMA.solution : type_of% @OMA.S_mo_478262.main := by
  refine ⟨fun K _ n G V _ _ ρ φ hφ hm Φ hΦ => key K G V ρ φ hφ hm Φ hΦ, ?_⟩
  intro K _ n G V _ _ ρ φ hφ hm I P hI hP hP0
  obtain ⟨a, ha, -⟩ := key K G V ρ φ hφ hm I hI
  obtain ⟨b, hb, -⟩ := key K G V ρ φ hφ hm P hP
  obtain ⟨v0, hv0⟩ : ∃ v, P v ≠ 0 := by
    by_contra h
    push Not at h
    exact hP0 (MultilinearMap.ext h)
  have hb0 : b ≠ 0 := by
    intro h
    apply hv0
    rw [hb, h, zero_mul]
  refine ⟨a / b, fun v => ?_, fun l hl => ?_⟩
  · rw [ha, hb]
    field_simp
  · have h1 := hl v0
    rw [ha v0] at h1
    rw [hb v0] at h1 hv0
    have hp : ∏ i, φ i (v0 i) ≠ 0 := right_ne_zero_of_mul hv0
    rw [eq_div_iff hb0]
    have : a = l * b := by
      have := mul_right_cancel₀ hp (h1.trans (mul_assoc l b _).symm)
      exact this
    rw [this]
