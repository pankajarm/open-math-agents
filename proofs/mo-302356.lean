import OMAStatements.S_mo_302356
import Mathlib

open scoped ContDiff in
theorem OMA.solution : type_of% @OMA.S_mo_302356.main := by
  rintro ⟨P, hP⟩
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let f : OMA.S_mo_302356.TestFunction := ⟨b, b.contDiff, b.hasCompactSupport⟩
  have hf0 : f.val 0 = 1 := b.one_of_mem_closedBall (by simp [b])
  have hfnn : ∀ x, 0 ≤ f.val x := fun x => b.nonneg
  set u : ℝ → ℝ := (P (P f)).val with hu_def
  have hu : ContDiff ℝ ∞ u := (P (P f)).property.1
  have hus : HasCompactSupport u := (P (P f)).property.2
  have h1 := contDiff_infty_iff_deriv.mp hu
  have h2 := contDiff_infty_iff_deriv.mp h1.2
  have hud : Differentiable ℝ u := h1.1
  have hu'd : Differentiable ℝ (deriv u) := h2.1
  have hPf : ∀ x, u x - deriv (deriv u) x = f.val x := fun x => hP f x
  let v : ℝ → ℝ := fun x => Real.exp x * (u x - deriv u x)
  have hv : ∀ x, HasDerivAt v (Real.exp x * f.val x) x := by
    intro x
    have h : HasDerivAt v (Real.exp x * (u x - deriv u x) +
        Real.exp x * (deriv u x - deriv (deriv u) x)) x :=
      (Real.hasDerivAt_exp x).mul ((hud x).hasDerivAt.sub (hu'd x).hasDerivAt)
    refine h.congr_deriv ?_
    rw [← hPf x]; ring
  have hvd : Differentiable ℝ v := fun x => (hv x).differentiableAt
  have hmono : Monotone v := by
    apply monotone_of_deriv_nonneg hvd
    intro x; rw [(hv x).deriv]; exact mul_nonneg (Real.exp_pos x).le (hfnn x)
  have hvs : HasCompactSupport v := by
    have : HasCompactSupport (fun x => u x - deriv u x) := hus.sub hus.deriv
    exact this.mul_left (f := Real.exp)
  obtain ⟨R, hR, hRv⟩ := hvs.exists_pos_le_norm
  have hvR : v R = 0 := hRv R (by simp [abs_of_pos hR])
  have hvmR : v (-R) = 0 := hRv (-R) (by simp [abs_of_pos hR])
  have hloc : v =ᶠ[nhds 0] fun _ => (0 : ℝ) := by
    have : Set.Ioo (-R) R ∈ nhds (0 : ℝ) := Ioo_mem_nhds (by linarith) hR
    filter_upwards [this] with x hx
    apply le_antisymm
    · rw [← hvR]; exact hmono hx.2.le
    · rw [← hvmR]; exact hmono hx.1.le
  have hd1 : deriv v 0 = 1 := by rw [(hv 0).deriv, hf0]; simp
  have hd0 : deriv v 0 = 0 := by rw [hloc.deriv_eq]; simp
  rw [hd1] at hd0
  exact one_ne_zero hd0
