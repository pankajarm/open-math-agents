import OMAStatements.S_mo_354426
import Mathlib

namespace OMA.W272

open Function

theorem crit : OMA.S_mo_354426.StableSectionCriterion := by
  intro G P X _ L R s hL hR hLR hL1 hR1 hs hbij p q
  have hB : ∀ g y, ∃ x, L g (s y) = R g⁻¹ (L g (s x)) := by
    intro g y
    obtain ⟨x, hx⟩ := hs g y
    refine ⟨x, ?_⟩
    rw [← hx, hLR, hR, mul_inv_cancel, hR1]
  have hA : ∀ p, ∃ g y, p = L g (s y) := by
    intro p
    obtain ⟨⟨g, x⟩, hgx⟩ := hbij.2 p
    obtain ⟨y, hy⟩ := hs g⁻¹ x
    refine ⟨g, y, ?_⟩
    rw [← hgx, ← hy, hLR]
  have hC : ∀ k g y, ∃ y', R k (L g (s y)) = L g (s y') := by
    intro k g y
    obtain ⟨y', hy⟩ := hs k y
    exact ⟨y', by rw [← hy, hLR]⟩
  have hD : ∀ g y g' y', L g (s y) = L g' (s y') → g = g' := by
    intro g y g' y' h
    obtain ⟨x, hx⟩ := hB g y
    obtain ⟨x', hx'⟩ := hB g' y'
    have := hbij.1 (a₁ := (g, x)) (a₂ := (g', x')) (by
      show R g⁻¹ (L g (s x)) = R g'⁻¹ (L g' (s x'))
      rw [← hx, ← hx', h])
    exact congrArg Prod.fst this
  obtain ⟨gp, yp, rfl⟩ := hA p
  obtain ⟨gq, yq, rfl⟩ := hA q
  obtain ⟨y1, hy1⟩ := hC (gp * gq⁻¹)⁻¹ gp yp
  obtain ⟨x1, hx1⟩ := hB gp y1
  obtain ⟨x2, hx2⟩ := hB gp yq
  have hq : L (gp * gq⁻¹) (L gq (s yq)) = L gp (s yq) := by
    rw [hL, inv_mul_cancel_right]
  refine ⟨(gp, x1, x2), ⟨gp * gq⁻¹, ?_, ?_⟩, ?_⟩
  · rw [hy1, hx1]
  · rw [hq, hx2]
  · rintro ⟨t1, t21, t22⟩ ⟨h, e1, e2⟩
    have hE : ∀ g x, ∃ y, R g⁻¹ (L g (s x)) = L g (s y) := by
      intro g x
      obtain ⟨y, hy⟩ := hs g⁻¹ x
      exact ⟨y, by rw [← hy, hLR]⟩
    obtain ⟨z1, hz1⟩ := hE t1 t21
    obtain ⟨z2, hz2⟩ := hE t1 t22
    obtain ⟨w1, hw1⟩ := hC h⁻¹ gp yp
    have ht1 : gp = t1 := hD _ _ _ _ (by rw [← hw1, e1, hz1])
    have hh : h * gq = t1 := hD _ _ _ _ (by rw [← hL, e2, hz2])
    have hh' : h = gp * gq⁻¹ := by rw [ht1, ← hh, mul_inv_cancel_right]
    subst hh'
    subst ht1
    have i1 := hbij.1 (a₁ := (gp, t21)) (a₂ := (gp, x1)) (by
      show R gp⁻¹ (L gp (s t21)) = R gp⁻¹ (L gp (s x1))
      rw [← e1, hy1, hx1])
    have i2 := hbij.1 (a₁ := (gp, t22)) (a₂ := (gp, x2)) (by
      show R gp⁻¹ (L gp (s t22)) = R gp⁻¹ (L gp (s x2))
      rw [← e2, hq, hx2])
    simp only [Prod.mk.injEq, true_and] at i1 i2
    rw [i1, i2]

open OMA.S_mo_354426 in
theorem origIso (a b : ℂ) (hab : a + b ≠ 0) : IsAnalyticIso (original a b) := by
  have hf : original a b = fun p : ℂ × ℂ => (p.1 + a * p.2, b * p.2 + -p.1) := by
    funext p; rfl
  rw [hf]
  refine ⟨by fun_prop, fun q => (q.1 - a * ((q.1 + q.2) * (a + b)⁻¹), (q.1 + q.2) * (a + b)⁻¹),
    by fun_prop, ?_, ?_⟩
  · intro p
    refine Prod.ext ?_ ?_
    · simp only
      field_simp
      ring
    · simp only
      field_simp
      ring
  · intro q
    refine Prod.ext ?_ ?_
    · simp only
      field_simp
      ring
    · simp only
      field_simp
      ring

open OMA.S_mo_354426 in
theorem diagIso (a b : ℂ) (hab : a + b ≠ 0) : IsAnalyticIso (diagonal a b) ↔ a ≠ b := by
  have hf : diagonal a b = fun p : ℂ × ℂ × ℂ =>
      (p.1 + a * p.2.1, b * p.2.2 + -p.1, b * p.2.1 + a * p.2.2) := by
    funext p; rfl
  rw [hf]
  constructor
  · rintro ⟨-, inv, -, hl, -⟩ rfl
    have ha : a ≠ 0 := by
      intro h; apply hab; rw [h]; ring
    have := hl.injective (a₁ := (-a, 1, -1)) (a₂ := (0, 0, 0)) (by
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> ring)
    simp only [Prod.mk.injEq] at this
    exact one_ne_zero this.2.1
  · intro hne
    have hd : a ^ 2 - b ^ 2 ≠ 0 := by
      have : a ^ 2 - b ^ 2 = (a - b) * (a + b) := by ring
      rw [this]; exact mul_ne_zero (sub_ne_zero.mpr hne) hab
    set c := (a ^ 2 - b ^ 2)⁻¹ with hc
    have hcd : c * (a ^ 2 - b ^ 2) = 1 := inv_mul_cancel₀ hd
    refine ⟨by fun_prop, fun q =>
      (q.1 - a * ((a * (q.1 + q.2.1) - b * q.2.2) * c),
        (a * (q.1 + q.2.1) - b * q.2.2) * c,
        (a * q.2.2 - b * (q.1 + q.2.1)) * c), by fun_prop, ?_, ?_⟩
    · intro p
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp only
        linear_combination (-(a * p.2.1)) * hcd
      · simp only
        linear_combination (p.2.1) * hcd
      · simp only
        linear_combination (p.2.2) * hcd
    · intro q
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp only
        linear_combination (0:ℂ) * hcd
      · simp only
        linear_combination (q.1 + q.2.1) * hcd
      · simp only
        linear_combination (q.2.2) * hcd

end OMA.W272

open OMA.S_mo_354426 in
theorem OMA.solution : type_of% @OMA.S_mo_354426.main := by
  refine ⟨OMA.W272.crit, ?_, ?_, ?_⟩
  · rintro ⟨u, v, w⟩
    exact ⟨((u, w), (0, v)), by simp [quotientCoordinates]⟩
  · intro p q
    constructor
    · intro h
      simp only [quotientCoordinates, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      refine ⟨q.2.1 - p.2.1, ?_⟩
      refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
      · simp [right, h1]
      · simp only [right]
        linear_combination -h3
      · simp only [left]
        ring
      · simp [left, h2]
    · rintro ⟨g, rfl⟩
      simp only [quotientCoordinates, right, left, Prod.mk.injEq, true_and]
      ring
  · intro a b hab
    exact ⟨OMA.W272.origIso a b hab, OMA.W272.diagIso a b hab⟩
