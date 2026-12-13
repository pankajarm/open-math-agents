import OMAStatements.S_mo_484101
import Mathlib
-- Credit: @pankajarm

namespace X213d

theorem part1 (ξ s : ℝ) (φ : ℝ → ℂ) (hφ : Continuous φ)
    (h : ∀ t : ℝ, s ≤ t → φ t - φ s = -((ξ ^ 2 / 2 : ℝ) : ℂ) * ∫ r in s..t, φ r)
    (t : ℝ) (hst : s ≤ t) :
    φ t = φ s * Complex.exp (-((ξ ^ 2 / 2 * (t - s) : ℝ) : ℂ)) := by
  set c : ℝ := ξ ^ 2 / 2 with hc
  let g : ℝ → ℂ := fun u => φ s + (-(c : ℂ)) * ∫ r in s..u, φ r
  have hg : ∀ u, s ≤ u → φ u = g u := by
    intro u hu
    have := h u hu
    simp only [g]
    rw [← this]; ring
  have hgd : ∀ u, HasDerivAt g (-(c : ℂ) * φ u) u := by
    intro u
    have := (hφ.integral_hasStrictDerivAt s u).hasDerivAt
    exact (this.const_mul (-(c : ℂ))).const_add (φ s)
  let e : ℝ → ℂ := fun u => Complex.exp (((c * (u - s) : ℝ) : ℂ))
  have hed : ∀ u, HasDerivAt e (e u * (c : ℂ)) u := by
    intro u
    have h1 : HasDerivAt (fun u : ℝ => c * (u - s)) c u := by
      simpa using ((hasDerivAt_id u).sub_const s).const_mul c
    exact (h1.ofReal_comp).cexp
  let ψ : ℝ → ℂ := fun u => g u * e u
  have hψd : ∀ u, s ≤ u → HasDerivAt ψ 0 u := by
    intro u hu
    have := (hgd u).mul (hed u)
    have h2 : -(c : ℂ) * φ u * e u + g u * (e u * (c : ℂ)) = 0 := by rw [← hg u hu]; ring
    rw [h2] at this
    exact this
  have hψc : Continuous ψ := by
    have : ∀ u, DifferentiableAt ℝ ψ u := fun u =>
      ((hgd u).differentiableAt).mul (hed u).differentiableAt
    exact continuous_iff_continuousAt.mpr (fun u => (this u).continuousAt)
  have hconst := constant_of_has_deriv_right_zero hψc.continuousOn
    (fun x hx => (hψd x hx.1).hasDerivWithinAt) t ⟨hst, le_rfl⟩
  have hψs : ψ s = φ s := by simp [ψ, g, e]
  have hψt : ψ t = φ t * e t := by simp only [ψ]; rw [hg t hst]
  rw [hψt, hψs] at hconst
  have hne : e t * Complex.exp (-((c * (t - s) : ℝ) : ℂ)) = 1 := by
    simp only [e]; rw [← Complex.exp_add]; simp
  calc φ t = φ t * e t * Complex.exp (-((c * (t - s) : ℝ) : ℂ)) := by
        rw [mul_assoc, hne, mul_one]
    _ = _ := by rw [hconst]

theorem part2 : ∀ (m : ℕ) (times : Fin (m + 1) → ℝ) (ξ : Fin m → ℝ) (Φ : Fin (m + 1) → ℂ),
      Φ 0 = 1 →
      (∀ k : Fin m,
        Φ k.succ = Φ k.castSucc *
          Complex.exp (-((ξ k ^ 2 / 2 * (times k.succ - times k.castSucc) : ℝ) : ℂ))) →
      Φ (Fin.last m) =
        ∏ k : Fin m,
          Complex.exp (-((ξ k ^ 2 / 2 * (times k.succ - times k.castSucc) : ℝ) : ℂ)) := by
  intro m
  induction m with
  | zero =>
    intro times ξ Φ h0 _
    simpa using h0
  | succ m ih =>
    intro times ξ Φ h0 hk
    rw [Fin.prod_univ_castSucc]
    have := ih (times ∘ Fin.castSucc) (ξ ∘ Fin.castSucc) (Φ ∘ Fin.castSucc)
      (by simpa using h0) (fun k => by
        simp only [Function.comp_apply, ← Fin.succ_castSucc]
        exact hk k.castSucc)
    simp only [Function.comp_apply, ← Fin.succ_castSucc] at this
    rw [← this, ← hk (Fin.last m)]
    simp

end X213d

theorem OMA.solution : type_of% @OMA.S_mo_484101.main :=
  ⟨X213d.part1, X213d.part2⟩
