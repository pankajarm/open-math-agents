import OMAStatements.S_arxiv_2309_13663_c2
import Mathlib

open Set

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_13663_c2.main := by
  intro lam p L u u' hl hp hL hu hu' hpos h0 hLz M hM
  have hMpos : 0 ≤ M := by
    have := hM (L / 2) ⟨by linarith, by linarith⟩
    have := hpos (L / 2) ⟨by linarith, by linarith⟩
    linarith
  set K : ℝ := lam / 2 * M ^ p with hK
  let v : ℝ → ℝ := fun x => K * (x * (L - x)) - u x
  let v' : ℝ → ℝ := fun x => K * (L - 2 * x) - u' x
  have hv : ∀ x, HasDerivAt v (v' x) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => x * (L - x)) (1 * (L - x) + x * (0 - 1)) x :=
      (hasDerivAt_id x).mul ((hasDerivAt_const x L).sub (hasDerivAt_id x))
    have := (h1.const_mul K).sub (hu x)
    exact this.congr_deriv (by simp only [v']; ring)
  have hderiv : ∀ x, deriv v x = v' x := fun x => (hv x).deriv
  have hv'd : ∀ x ∈ Ioo 0 L, HasDerivAt v' (-(2 * K) + lam * u x ^ p) x := by
    intro x hx
    have h1 : HasDerivAt (fun x : ℝ => K * (L - 2 * x)) (K * (0 - 2 * 1)) x :=
      ((hasDerivAt_const x L).sub ((hasDerivAt_id x).const_mul 2)).const_mul K
    have := h1.sub (hu' x hx)
    exact this.congr_deriv (by ring)
  have hanti : AntitoneOn v' (Ioo 0 L) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioo 0 L)
    · intro x hx
      exact (hv'd x hx).continuousAt.continuousWithinAt
    · rw [interior_Ioo]
      intro x hx
      exact (hv'd x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ioo]
      intro x hx
      rw [(hv'd x hx).deriv]
      have hux : u x ^ p ≤ M ^ p :=
        Real.rpow_le_rpow (hpos x hx).le (hM x hx) (by linarith)
      rw [hK]
      nlinarith
  have hconc : ConcaveOn ℝ (Icc 0 L) v := by
    apply AntitoneOn.concaveOn_of_deriv (convex_Icc 0 L)
    · intro x _
      exact (hv x).continuousAt.continuousWithinAt
    · intro x _
      exact (hv x).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro a ha b hb hab
      rw [hderiv, hderiv]
      exact hanti ha hb hab
  have hvnn : ∀ x ∈ Icc 0 L, 0 ≤ v x := by
    intro x hx
    have ha : (0 : ℝ) ≤ 1 - x / L := by rw [sub_nonneg, div_le_one hL]; exact hx.2
    have key := hconc.2 (⟨le_refl 0, hL.le⟩ : (0 : ℝ) ∈ Icc 0 L) (⟨hL.le, le_refl L⟩ : L ∈ Icc 0 L)
      ha (div_nonneg hx.1 hL.le) (by ring : (1 - x / L) + x / L = 1)
    have e : (1 - x / L) • (0 : ℝ) + (x / L) • L = x := by
      simp only [smul_eq_mul]; field_simp; ring
    rw [e] at key
    have v0 : v 0 = 0 := by simp [v, h0]
    have vL : v L = 0 := by simp [v, hLz]
    rw [v0, vL] at key
    simpa using key
  refine ⟨?_, ?_⟩
  · intro x hx
    have := hvnn x hx
    simp only [v] at this
    linarith
  · intro x₀ hx₀ hux
    have h1 : u x₀ ≤ K * (x₀ * (L - x₀)) := by
      have := hvnn x₀ (Ioo_subset_Icc_self hx₀)
      simp only [v] at this
      linarith
    have hMp : 0 < M := by rw [← hux]; exact hpos x₀ hx₀
    have h2 : x₀ * (L - x₀) ≤ L ^ 2 / 4 := by nlinarith [sq_nonneg (2 * x₀ - L)]
    have hMp' : M ^ p = M ^ (p - 1) * M := by
      rw [← Real.rpow_add_one hMp.ne']; ring_nf
    have hq : 0 < M ^ (p - 1) := Real.rpow_pos_of_pos hMp _
    rw [hux, hK, hMp'] at h1
    have h3 : M ≤ lam / 2 * (M ^ (p - 1) * M) * (L ^ 2 / 4) := by
      have : 0 ≤ lam / 2 * (M ^ (p - 1) * M) := by positivity
      nlinarith
    have h4 : 1 ≤ lam / 2 * M ^ (p - 1) * (L ^ 2 / 4) := by
      by_contra hc
      push Not at hc
      have : lam / 2 * (M ^ (p - 1) * M) * (L ^ 2 / 4) < M := by
        have := mul_lt_mul_of_pos_right hc hMp
        nlinarith
      linarith
    nlinarith
