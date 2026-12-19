import OMAStatements.S_mo_449400
import Mathlib

-- Credit: @pankajarm

namespace OMA.S_mo_449400.Pf
open InnerProductSpace

theorem key {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (F : E → E) (Y : ℝ → E → E) (hY : ContDiff ℝ 2 (fun p : ℝ × E => Y p.1 p.2))
    (h0 : ∀ x, Y 0 x = x) (hd : ∀ t x, HasDerivAt (fun s => Y s x) (F (Y t x)) t)
    (hg : ∀ t : ℝ, 0 ≤ t → ∃ φ : E → ℝ, ∀ x, HasGradientAt φ (Y t x) x) (x u v : E) :
    inner ℝ (fderiv ℝ F x u) v = inner ℝ u (fderiv ℝ F x v) := by
  set Φ := fun p : ℝ × E => Y p.1 p.2 with hΦdef
  have hΦd : ∀ q, HasFDerivAt Φ (fderiv ℝ Φ q) q :=
    fun q => (hY.differentiable (by norm_num) q).hasFDerivAt
  have hΦ1 : ContDiff ℝ 1 (fderiv ℝ Φ) := hY.fderiv_right (by norm_num)
  have hΦ2 : ∀ q, HasFDerivAt (fderiv ℝ Φ) (fderiv ℝ (fderiv ℝ Φ) q) q :=
    fun q => (hΦ1.differentiable (by norm_num) q).hasFDerivAt
  set P := fderiv ℝ (fderiv ℝ Φ) ((0 : ℝ), x) with hP
  have hsym := second_derivative_symmetric hΦd (hΦ2 ((0 : ℝ), x))
  have hA : ∀ y, F y = fderiv ℝ Φ ((0 : ℝ), y) ((1 : ℝ), (0 : E)) := by
    intro y
    have h1 := hd 0 y
    rw [h0] at h1
    have hl : HasDerivAt (fun s : ℝ => (s, y)) ((1 : ℝ), (0 : E)) 0 :=
      (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 y)
    have h2 := HasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hΦd ((0 : ℝ), y) : HasFDerivAt Φ _ ((fun s : ℝ => (s, y)) 0)) hl
    exact h1.unique h2
  have hFeq : F = fun y => fderiv ℝ Φ ((0 : ℝ), y) ((1 : ℝ), (0 : E)) := funext hA
  have hin : HasFDerivAt (fun y : E => ((0 : ℝ), y)) (ContinuousLinearMap.inr ℝ ℝ E) x :=
    (hasFDerivAt_const 0 x).prodMk (hasFDerivAt_id x)
  have hDF : HasFDerivAt F ((ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : E))).comp
      (P.comp (ContinuousLinearMap.inr ℝ ℝ E))) x := by
    rw [hFeq]
    have hh := hΦ2 ((0 : ℝ), x)
    have := HasFDerivAt.comp (𝕜 := ℝ) (G := ℝ × E →L[ℝ] E) x hh hin
    exact (ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : E))).hasFDerivAt.comp x this
  have hDFapp : ∀ w, fderiv ℝ F x w = P ((0 : ℝ), w) ((1 : ℝ), (0 : E)) := fun w => by
    rw [hDF.fderiv]; rfl
  have hB : ∀ w, HasDerivAt (fun t => fderiv ℝ Φ (t, x) ((0 : ℝ), w))
      (P ((1 : ℝ), (0 : E)) ((0 : ℝ), w)) 0 := by
    intro w
    have hl : HasDerivAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : E)) 0 :=
      (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 x)
    have := HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (F := ℝ × E) (E := ℝ × E →L[ℝ] E) (0 : ℝ)
      (hΦ2 ((0 : ℝ), x)) hl
    exact (ContinuousLinearMap.apply ℝ E ((0 : ℝ), w)).hasFDerivAt.comp_hasDerivAt 0 this
  have hC : ∀ t : ℝ, 0 ≤ t → ∀ u v : E,
      inner ℝ (fderiv ℝ Φ (t, x) ((0 : ℝ), u)) v = inner ℝ u (fderiv ℝ Φ (t, x) ((0 : ℝ), v)) := by
    intro t ht u v
    obtain ⟨φ, hφ⟩ := hg t ht
    have hY1 : ∀ y, HasFDerivAt (Y t)
        ((fderiv ℝ Φ (t, y)).comp (ContinuousLinearMap.inr ℝ ℝ E)) y := fun y =>
      (hΦd (t, y)).comp y ((hasFDerivAt_const t y).prodMk (hasFDerivAt_id y))
    have hf : ∀ y, HasFDerivAt φ (innerSL ℝ (Y t y)) y := by
      intro y
      have := hasGradientAt_iff_hasFDerivAt.mp (hφ y)
      have e : (toDual ℝ E) (Y t y) = innerSL ℝ (Y t y) := by
        ext w; simp [toDual_apply_apply]
      rwa [e] at this
    have hx2 : HasFDerivAt (fun y => innerSL ℝ (Y t y))
        ((innerSL ℝ).comp ((fderiv ℝ Φ (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E))) x :=
      (innerSL ℝ).hasFDerivAt.comp x (hY1 x)
    have := second_derivative_symmetric hf hx2 u v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      innerSL_apply_apply] at this
    rw [this, real_inner_comm]
  have hD : HasDerivAt (fun t => inner ℝ (fderiv ℝ Φ (t, x) ((0 : ℝ), u)) v -
      inner ℝ u (fderiv ℝ Φ (t, x) ((0 : ℝ), v)))
      (inner ℝ (P ((1 : ℝ), (0 : E)) ((0 : ℝ), u)) v -
        inner ℝ u (P ((1 : ℝ), (0 : E)) ((0 : ℝ), v))) 0 := by
    have h1 := (hB u).inner ℝ (hasDerivAt_const (0 : ℝ) v)
    have h2 := (hasDerivAt_const (0 : ℝ) u).inner ℝ (hB v)
    have h3 := h1.sub h2
    simp only [inner_zero_right, inner_zero_left, add_zero, zero_add] at h3
    exact h3
  have hD0 : HasDerivWithinAt (fun t => inner ℝ (fderiv ℝ Φ (t, x) ((0 : ℝ), u)) v -
      inner ℝ u (fderiv ℝ Φ (t, x) ((0 : ℝ), v))) 0 (Set.Ici 0) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Set.Ici 0) (0 : ℝ)).congr
      (fun t ht => sub_eq_zero.2 (hC t ht u v)) (sub_eq_zero.2 (hC 0 le_rfl u v))
  have huniq := (uniqueDiffOn_Ici (0 : ℝ) 0 Set.self_mem_Ici).eq_deriv _ hD.hasDerivWithinAt hD0
  rw [hDFapp, hDFapp, hsym ((0 : ℝ), u), hsym ((0 : ℝ), v)]
  exact sub_eq_zero.1 huniq

end OMA.S_mo_449400.Pf

theorem OMA.solution : type_of% @OMA.S_mo_449400.main :=
  fun _ F Y hY h0 hd hg x u v => OMA.S_mo_449400.Pf.key F Y hY h0 hd hg x u v
