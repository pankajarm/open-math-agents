import OMAStatements.S_mo_162697
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_162697

theorem zero_of_symm {V : Type} [AddCommGroup V] [Module ℝ V] {B : V → V → ℝ}
    (h : IsSymmBilinear B) (y : V) : B 0 y = 0 := by
  have := h.2.1 0 0 y
  simpa using this

theorem prod_symm {V₁ V₂ : Type} [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂]
    [Module ℝ V₂] {B₁ : V₁ → V₁ → ℝ} {B₂ : V₂ → V₂ → ℝ}
    (h₁ : IsSymmBilinear B₁) (h₂ : IsSymmBilinear B₂) :
    IsSymmBilinear (prodBilinear B₁ B₂) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y z; simp only [prodBilinear, Prod.fst_add, Prod.snd_add, h₁.1, h₂.1]; ring
  · intro c x y; simp only [prodBilinear, Prod.smul_fst, Prod.smul_snd, h₁.2.1, h₂.2.1]; ring
  · intro x y; simp only [prodBilinear, h₁.2.2 x.1, h₂.2.2 x.2]

theorem part1 : ∀ (lam R₀ f₀ gNormSq : ℝ) (R_val f_val gradSq : ℝ → ℝ),
      (∀ t, ∃ dR df dg,
        (∀ h, R_val (t + h) - R_val t = dR * h) ∧
        (∀ h, f_val (t + h) - f_val t = df * h) ∧
        (∀ h, gradSq (t + h) - gradSq t = dg * h) ∧
        dR + dg = 2 * lam * df) →
      R_val 0 = R₀ → f_val 0 = f₀ → gradSq 0 = gNormSq →
      ∀ t : ℝ, R_val t + gradSq t - 2 * lam * f_val t = R₀ + gNormSq - 2 * lam * f₀ := by
  intro lam R₀ f₀ gNormSq R_val f_val gradSq H h0 h1 h2 t
  obtain ⟨dR, df, dg, a, b, c, d⟩ := H 0
  have a' := a t; have b' := b t; have c' := c t
  simp only [zero_add] at a' b' c'
  subst h0 h1 h2
  have : dR * t + dg * t = 2 * lam * (df * t) := by rw [← add_mul, d]; ring
  linear_combination a' + c' - 2 * lam * b' + this

theorem euclDot_symm (k : ℕ) : IsSymmBilinear (euclDot k) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y z; simp only [euclDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  · intro c x y; simp only [euclDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  · intro x y; simp only [euclDot, mul_comm]

theorem euclDot_nonneg (k : ℕ) (x : Fin k → ℝ) : 0 ≤ euclDot k x x :=
  Finset.sum_nonneg (fun i _ => mul_self_nonneg (x i))

theorem euclDot_posDef (k : ℕ) : IsPosDef (euclDot k) := by
  intro x hx
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra h; push Not at h; exact hx (funext h)
  have h1 : x i * x i ≤ euclDot k x x :=
    Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg (x j))
      (Finset.mem_univ i)
  have : 0 < x i * x i := mul_self_pos.mpr hi
  linarith

theorem part2 : ∀ (V₁ V₂ : Type) [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
      (lam : ℝ) (g₁ Ric₁ H₁ : V₁ → V₁ → ℝ) (g₂ Ric₂ H₂ : V₂ → V₂ → ℝ),
      IsSymmBilinear g₁ → IsSymmBilinear Ric₁ → IsSymmBilinear H₁ →
      IsSymmBilinear g₂ → IsSymmBilinear Ric₂ → IsSymmBilinear H₂ →
      IsPosDef g₁ → IsPosDef g₂ →
      HasNonnegRicci Ric₁ → HasNonnegRicci Ric₂ →
      IsShrinkingSoliton lam g₁ Ric₁ H₁ → IsShrinkingSoliton lam g₂ Ric₂ H₂ →
      IsSymmBilinear (prodBilinear g₁ g₂) ∧
      IsPosDef (prodBilinear g₁ g₂) ∧
      HasNonnegRicci (prodBilinear Ric₁ Ric₂) ∧
      IsShrinkingSoliton lam (prodBilinear g₁ g₂) (prodBilinear Ric₁ Ric₂) (prodBilinear H₁ H₂) ∧
      ((∃ u : V₁, Ric₁ u u ≠ 0 ∧ Ric₁ u u ≠ lam * g₁ u u) →
        ¬ HasEinsteinProductRicci lam (prodBilinear g₁ g₂) (prodBilinear Ric₁ Ric₂)) := by
  intro V₁ V₂ _ _ _ _ lam g₁ Ric₁ H₁ g₂ Ric₂ H₂ sg1 sR1 sH1 sg2 sR2 sH2 p1 p2 n1 n2 s1 s2
  refine ⟨prod_symm sg1 sg2, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have z1 := zero_of_symm sg1 (0 : V₁)
    have z2 := zero_of_symm sg2 (0 : V₂)
    simp only [prodBilinear]
    by_cases h1 : x.1 = 0
    · have h2 : x.2 ≠ 0 := by
        intro h2; exact hx (Prod.ext h1 h2)
      rw [h1, z1]; have := p2 _ h2; linarith
    · have := p1 _ h1
      by_cases h2 : x.2 = 0
      · rw [h2, z2]; linarith
      · have := p2 _ h2; linarith
  · intro x; simp only [prodBilinear]; have := n1 x.1; have := n2 x.2; linarith
  · refine ⟨s1.1, ?_⟩
    intro x y; simp only [prodBilinear]
    have := s1.2 x.1 y.1; have := s2.2 x.2 y.2; linarith
  · rintro ⟨u, hu1, hu2⟩ hE
    have z1 := zero_of_symm sg2 (0 : V₂)
    have z2 := zero_of_symm sR2 (0 : V₂)
    rcases hE (u, 0) with h | h
    · simp only [prodBilinear, z2, add_zero] at h; exact hu1 h
    · simp only [prodBilinear, z1, z2, add_zero] at h; exact hu2 h

theorem part3 : ∀ (k : ℕ) (lam : ℝ), 0 < lam →
      IsSymmBilinear (euclDot k) ∧
      IsPosDef (euclDot k) ∧
      HasNonnegRicci (fun _ _ : Fin k → ℝ => 0) ∧
      IsShrinkingSoliton lam (euclDot k) (fun _ _ => 0) (fun u v => lam * euclDot k u v) ∧
      (∀ x : Fin k → ℝ,
        0 + euclDot k (lam • x) (lam • x) - 2 * lam * gaussianPotential k lam x = 0) := by
  intro k lam hl
  refine ⟨euclDot_symm k, euclDot_posDef k, fun _ => le_refl _, ⟨hl, fun x y => by ring⟩, ?_⟩
  intro x
  have hs := euclDot_symm k
  rw [hs.2.1, hs.2.2, hs.2.1, hs.2.2]
  simp only [gaussianPotential]; ring

theorem part4 : ∀ (lam : ℝ), 0 < lam →
      let gP := prodBilinear stdR2Dot (euclDot 1)
      let ricP := prodBilinear (nonEinsteinRic lam) (fun _ _ : Fin 1 → ℝ => 0)
      let hessP := prodBilinear (nonEinsteinHess lam) (fun u v : Fin 1 → ℝ => lam * euclDot 1 u v)
      IsPosDef gP ∧
      HasNonnegRicci ricP ∧
      IsShrinkingSoliton lam gP ricP hessP ∧
      (∃ v_flat : (ℝ × ℝ) × (Fin 1 → ℝ), v_flat ≠ 0 ∧ ricP v_flat v_flat = 0) ∧
      (∃ v_pos : (ℝ × ℝ) × (Fin 1 → ℝ),
        0 < ricP v_pos v_pos ∧ ricP v_pos v_pos < lam * gP v_pos v_pos) ∧
      ¬ HasEinsteinProductRicci lam gP ricP := by
  intro lam hl
  simp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [prodBilinear, stdR2Dot]
    have := euclDot_nonneg 1 x.2
    by_cases h1 : x.1 = 0
    · have h2 : x.2 ≠ 0 := fun h2 => hx (Prod.ext h1 h2)
      have := euclDot_posDef 1 _ h2
      rw [h1]; simp; linarith
    · have : 0 < x.1.1 * x.1.1 + x.1.2 * x.1.2 := by
        by_cases ha : x.1.1 = 0
        · have hb : x.1.2 ≠ 0 := fun hb => h1 (Prod.ext ha hb)
          have := mul_self_pos.mpr hb; nlinarith [mul_self_nonneg x.1.1]
        · have := mul_self_pos.mpr ha; nlinarith [mul_self_nonneg x.1.2]
      linarith
  · intro x; simp only [prodBilinear, nonEinsteinRic]
    nlinarith [mul_self_nonneg x.1.1, mul_self_nonneg x.1.2]
  · refine ⟨hl, fun x y => ?_⟩
    simp only [prodBilinear, nonEinsteinRic, nonEinsteinHess, stdR2Dot]; ring
  · refine ⟨((0, 0), fun _ => 1), ?_, ?_⟩
    · intro h
      have := congrFun (congrArg Prod.snd h) 0
      simp at this
    · simp [prodBilinear, nonEinsteinRic]
  · refine ⟨((1, 0), 0), ?_, ?_⟩
    · simp [prodBilinear, nonEinsteinRic]; linarith
    · simp [prodBilinear, nonEinsteinRic, stdR2Dot, euclDot]; linarith
  · intro hE
    rcases hE ((1, 0), 0) with h | h
    · simp [prodBilinear, nonEinsteinRic] at h; linarith
    · simp [prodBilinear, nonEinsteinRic, stdR2Dot, euclDot] at h; linarith

end OMA.S_mo_162697

theorem OMA.solution : type_of% @OMA.S_mo_162697.main :=
  ⟨OMA.S_mo_162697.part1, OMA.S_mo_162697.part2, OMA.S_mo_162697.part3,
    OMA.S_mo_162697.part4⟩
