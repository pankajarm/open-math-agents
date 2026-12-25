import OMAStatements.S_mo_394787
import Mathlib

open InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_394787.main := by
  have key : ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin n) → ℝ), ContDiff ℝ 2 u → ∀ (k : ℝ) x θ,
      OMA.S_mo_394787.boxTot (fun y φ => u y * Real.cos (k * φ)) x θ =
        Real.cos (k * θ) * (Laplacian.laplacian u x - k ^ 2 * u x) := by
    intro n u hu k x θ
    unfold OMA.S_mo_394787.boxTot
    have h1 : (fun y => u y * Real.cos (k * θ)) = Real.cos (k * θ) • u := by
      funext y; simp [mul_comm]
    have h2 : deriv (fun φ => u x * Real.cos (k * φ)) = fun φ => u x * (-Real.sin (k * φ) * k) := by
      funext φ
      have := (((hasDerivAt_id φ).const_mul k).cos).const_mul (u x)
      simpa using this.deriv
    have h3 : deriv (fun φ => u x * (-Real.sin (k * φ) * k)) θ = u x * (-(Real.cos (k * θ) * k) * k) := by
      have := (((((hasDerivAt_id θ).const_mul k).sin).neg).mul_const k).const_mul (u x)
      simpa using this.deriv
    rw [h1, h2, h3, laplacian_smul _ hu.contDiffAt, smul_eq_mul]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro H _ _ _ G _ ρ S hS x hx hd hv
    have inv : ∀ g w, fderiv ℝ S x (ρ g w) = fderiv ℝ S x w := by
      intro g w
      let L : H →L[ℝ] H := (ρ g).toContinuousLinearEquiv.toContinuousLinearMap
      have hL : L x = x := hx g
      have hd' : DifferentiableAt ℝ S (L x) := by rw [hL]; exact hd
      have h := fderiv_comp x hd' L.differentiableAt
      have e : S ∘ L = S := funext fun y => hS g y
      rw [e, L.fderiv, hL] at h
      exact (DFunLike.congr_fun h w).symm
    set v := (toDual ℝ H).symm (fderiv ℝ S x) with hvd
    have rv : ∀ w, inner ℝ v w = fderiv ℝ S x w := fun w => toDual_symm_apply
    have fix : ∀ g, ρ g v = v := by
      intro g
      apply ext_inner_right ℝ
      intro w
      have : w = ρ g ((ρ g).symm w) := ((ρ g).apply_symm_apply w).symm
      rw [this, (ρ g).inner_map_map, rv, rv, inv]
    have : v = 0 := inner_self_eq_zero.1 ((rv v).trans (hv v fix))
    ext w
    rw [← rv, this]; simp
  · let N : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0
    refine ⟨fun t => ContinuousLinearMap.id ℝ (ℝ × ℝ) + t • N, Prod.snd, 0, by simp, ?_,
      contDiff_snd, ?_, by simp, ?_, ?_⟩
    · intro s t
      apply ContinuousLinearMap.ext
      intro p
      simp [N, Prod.ext_iff]
      ring
    · intro t y; simp [N]
    · intro v h
      have := congrArg Prod.fst (h 1)
      simp [N] at this
      rw [fderiv_snd]; simpa using this
    · rw [fderiv_snd]
      intro h
      have := DFunLike.congr_fun h (0, 1)
      simp at this
  · intro n u hu k m
    constructor
    · intro h x
      have := h x 0
      rw [key n u hu] at this
      simp at this
      linear_combination this
    · intro h x θ
      rw [key n u hu, h]; ring
  · intro n u F
    have : ∀ x θ, OMA.S_mo_394787.boxTot (fun y _ => u y) x θ = Laplacian.laplacian u x := by
      intro x θ
      unfold OMA.S_mo_394787.boxTot
      simp
    simp only [this]
    exact ⟨fun h x => h x 0, fun h x _ => h x⟩
  · intro n u hu k hk h x
    have a := h x 0
    have b := h x (Real.pi / 3 / k)
    have e : k * (Real.pi / 3 / k) = Real.pi / 3 := by field_simp
    rw [key n u hu] at a b
    rw [e, Real.cos_pi_div_three] at b
    simp at a
    have : u x ^ 3 = 0 := by linear_combination (-4/3 : ℝ) * a + (8/3 : ℝ) * b
    exact pow_eq_zero_iff (by norm_num) |>.1 this
