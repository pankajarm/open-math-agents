import OMAStatements.S_mo_419171
import Mathlib

namespace W239Q

theorem cross {X : Type} [AddCommGroup X] [Module ℝ X] (Z : Set X) (F h : X → ℝ) (p : ℝ)
    (hF : ConvexOn ℝ Z F)
    (Hc : ∀ x ∈ Z, ∀ y ∈ Z, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      a * h x + b * h y = 0 → p ≤ F (a • x + b • y))
    {x y : X} (hx : x ∈ Z) (hy : y ∈ Z) (hxp : 0 < h x) (hyn : h y < 0) :
    (p - F x) / h x ≤ (F y - p) / (-h y) := by
  have hd : 0 < h x - h y := by linarith
  set A := -h y / (h x - h y) with hAdef
  set B := h x / (h x - h y) with hBdef
  have hA : 0 ≤ A := div_nonneg (by linarith) hd.le
  have hB : 0 ≤ B := div_nonneg (by linarith) hd.le
  have hAB : A + B = 1 := by rw [hAdef, hBdef]; field_simp; ring
  have hz : A * h x + B * h y = 0 := by rw [hAdef, hBdef]; field_simp; ring
  have h1 := Hc x hx y hy A B hA hB hAB hz
  have h2 := hF.2 hx hy hA hB hAB
  simp only [smul_eq_mul] at h2
  have eA : A * (h x - h y) = -h y := div_mul_cancel₀ _ hd.ne'
  have eB : B * (h x - h y) = h x := div_mul_cancel₀ _ hd.ne'
  have h3 := mul_le_mul_of_nonneg_right (h1.trans h2) hd.le
  have h4 : (A * F x + B * F y) * (h x - h y) = F x * (A * (h x - h y)) + F y * (B * (h x - h y)) := by
    ring
  rw [h4, eA, eB] at h3
  rw [div_le_div_iff₀ hxp (by linarith)]
  nlinarith

theorem works {X : Type} [AddCommGroup X] [Module ℝ X] (Z : Set X) (F h : X → ℝ) (p l : ℝ)
    (H0 : ∀ x ∈ Z, h x = 0 → p ≤ F x)
    (hS : ∀ x ∈ Z, 0 < h x → (p - F x) / h x ≤ l)
    (hT : ∀ y ∈ Z, h y < 0 → l ≤ (F y - p) / (-h y)) :
    ∀ x ∈ Z, p ≤ F x + l * h x := by
  intro x hx
  rcases lt_trichotomy (h x) 0 with hlt | heq | hgt
  · have := hT x hx hlt
    rw [le_div_iff₀ (by linarith)] at this
    nlinarith
  · rw [heq, mul_zero, add_zero]; exact H0 x hx heq
  · have := hS x hx hgt
    rw [div_le_iff₀ hgt] at this
    nlinarith

theorem ineq_mult {X : Type} [AddCommGroup X] [Module ℝ X] (Z : Set X) (F h : X → ℝ) (p : ℝ)
    (hF : ConvexOn ℝ Z F)
    (Hc : ∀ x ∈ Z, ∀ y ∈ Z, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      a * h x + b * h y = 0 → p ≤ F (a • x + b • y))
    (H0 : ∀ x ∈ Z, h x = 0 → p ≤ F x)
    (Hneg : ∀ y ∈ Z, h y < 0 → p ≤ F y)
    (Hy : ∃ y ∈ Z, h y < 0) :
    ∃ l : ℝ, 0 ≤ l ∧ ∀ x ∈ Z, p ≤ F x + l * h x := by
  obtain ⟨y0, hy0, hy0n⟩ := Hy
  set S := (fun x => (p - F x) / h x) '' {x | x ∈ Z ∧ 0 < h x}
  have bdd : BddAbove S := by
    refine ⟨(F y0 - p) / (-h y0), ?_⟩
    rintro _ ⟨x, ⟨hx, hxp⟩, rfl⟩
    exact cross Z F h p hF Hc hx hy0 hxp hy0n
  refine ⟨max 0 (sSup S), le_max_left _ _, works Z F h p _ H0 ?_ ?_⟩
  · intro x hx hxp
    exact le_max_of_le_right (le_csSup bdd ⟨x, ⟨hx, hxp⟩, rfl⟩)
  · intro y hy hyn
    have t0 : 0 ≤ (F y - p) / (-h y) := div_nonneg (sub_nonneg.2 (Hneg y hy hyn)) (by linarith)
    refine max_le t0 (Real.sSup_le ?_ t0)
    rintro _ ⟨x, ⟨hx, hxp⟩, rfl⟩
    exact cross Z F h p hF Hc hx hy hxp hyn

theorem eq_mult {X : Type} [AddCommGroup X] [Module ℝ X] (Z : Set X) (F h : X → ℝ) (p : ℝ)
    (hF : ConvexOn ℝ Z F)
    (Hc : ∀ x ∈ Z, ∀ y ∈ Z, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      a * h x + b * h y = 0 → p ≤ F (a • x + b • y))
    (H0 : ∀ x ∈ Z, h x = 0 → p ≤ F x)
    (Hx : ∃ x ∈ Z, 0 < h x)
    (Hy : ∃ y ∈ Z, h y < 0) :
    ∃ l : ℝ, ∀ x ∈ Z, p ≤ F x + l * h x := by
  obtain ⟨y0, hy0, hy0n⟩ := Hy
  obtain ⟨x1, hx1, hx1p⟩ := Hx
  set S := (fun x => (p - F x) / h x) '' {x | x ∈ Z ∧ 0 < h x}
  have bdd : BddAbove S := by
    refine ⟨(F y0 - p) / (-h y0), ?_⟩
    rintro _ ⟨x, ⟨hx, hxp⟩, rfl⟩
    exact cross Z F h p hF Hc hx hy0 hxp hy0n
  refine ⟨sSup S, works Z F h p _ H0 ?_ ?_⟩
  · intro x hx hxp
    exact le_csSup bdd ⟨x, ⟨hx, hxp⟩, rfl⟩
  · intro y hy hyn
    refine csSup_le ⟨_, ⟨x1, ⟨hx1, hx1p⟩, rfl⟩⟩ ?_
    rintro _ ⟨x, ⟨hx, hxp⟩, rfl⟩
    exact cross Z F h p hF Hc hx hy hxp hyn

theorem affine_add {X : Type} [AddCommGroup X] [Module ℝ X] (Z : Set X) (F : X → ℝ)
    (φ : X →ₗ[ℝ] ℝ) (e l : ℝ) (hF : ConvexOn ℝ Z F) :
    ConvexOn ℝ Z (fun x => F x + l * (φ x + e)) := by
  refine ⟨hF.1, ?_⟩
  intro x hx y hy a b ha hb hab
  have h1 := hF.2 hx hy ha hb hab
  simp only [smul_eq_mul, map_add, map_smul] at h1 ⊢
  have h2 : l * (a * φ x + b * φ y + e) = a * (l * (φ x + e)) + b * (l * (φ y + e)) := by
    linear_combination (-(l * e)) * hab
  rw [h2]
  nlinarith

end W239Q

open W239Q in
theorem OMA.solution : type_of% @OMA.S_mo_419171.main := by
  intro X _ _ f g a b c d p hf hg hslater hp
  obtain ⟨x0, hg0, ha0, hb0⟩ := hslater
  -- stage 1
  set Z1 : Set X := {x | a x + c ≤ 0 ∧ b x + d = 0} with hZ1def
  have hZ1 : Convex ℝ Z1 := by
    intro x hx y hy α β hα hβ hαβ
    simp only [hZ1def, Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul] at hx hy ⊢
    constructor
    · have e : α * a x + β * a y + c = α * (a x + c) + β * (a y + c) := by
        linear_combination (-c) * hαβ
      rw [e]
      linarith [mul_nonpos_of_nonneg_of_nonpos hα hx.1, mul_nonpos_of_nonneg_of_nonpos hβ hy.1]
    · linear_combination α * hx.2 + β * hy.2 - d * hαβ
  obtain ⟨l, hl, H1⟩ := ineq_mult Z1 f g p (hf.subset (Set.subset_univ _) hZ1)
    (by
      intro x hx y hy α β hα hβ hαβ hz
      have hzZ := hZ1 hx hy hα hβ hαβ
      refine hp _ ?_ hzZ.1 hzZ.2
      have := hg.2 (Set.mem_univ x) (Set.mem_univ y) hα hβ hαβ
      simp only [smul_eq_mul] at this
      linarith)
    (fun x hx h0 => hp x h0.le hx.1 hx.2)
    (fun y hy hn => hp y hn.le hy.1 hy.2)
    ⟨x0, ⟨ha0, hb0⟩, hg0⟩
  -- stage 2
  set Z2 : Set X := {x | b x + d = 0} with hZ2def
  have hZ2 : Convex ℝ Z2 := by
    intro x hx y hy α β hα hβ hαβ
    simp only [hZ2def, Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul] at hx hy ⊢
    linear_combination α * hx + β * hy - d * hαβ
  have hF1 : ConvexOn ℝ Set.univ (fun x => f x + l * g x) := hf.add (hg.smul hl)
  obtain ⟨m, hm, H2⟩ : ∃ m : ℝ, 0 ≤ m ∧ ∀ x ∈ Z2, p ≤ (f x + l * g x) + m * (a x + c) := by
    by_cases hex : ∃ y ∈ Z2, a y + c < 0
    · exact ineq_mult Z2 (fun x => f x + l * g x) (fun x => a x + c) p
        (hF1.subset (Set.subset_univ _) hZ2)
        (by
          intro x hx y hy α β hα hβ hαβ hz
          have hzZ := hZ2 hx hy hα hβ hαβ
          apply H1
          refine ⟨?_, hzZ⟩
          simp only [map_add, map_smul, smul_eq_mul]
          linear_combination hz - c * hαβ)
        (fun x hx h0 => H1 x ⟨h0.le, hx⟩)
        (fun y hy hn => H1 y ⟨hn.le, hy⟩)
        hex
    · push Not at hex
      refine ⟨0, le_refl _, ?_⟩
      intro x hx
      rw [zero_mul, add_zero]
      apply H1
      refine ⟨?_, hx⟩
      have hmem : (2 : ℝ) • x0 - x ∈ Z2 := by
        simp only [hZ2def, Set.mem_ofPred_eq, map_sub, map_smul, smul_eq_mul] at hx ⊢
        linear_combination 2 * hb0 - hx
      have := hex _ hmem
      simp only [map_sub, map_smul, smul_eq_mul] at this
      linarith
  -- stage 3
  have hF2 : ConvexOn ℝ Set.univ (fun x => (f x + l * g x) + m * (a x + c)) :=
    affine_add _ _ a c m hF1
  by_cases hb : b = 0
  · refine ⟨l, m, 0, hl, hm, ?_⟩
    intro x
    have hd : d = 0 := by simpa [hb] using hb0
    have := H2 x (by simp [hZ2def, hb, hd])
    linarith
  · obtain ⟨x1, hx1⟩ : ∃ x1, b x1 ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hb (LinearMap.ext hcon)
    have e1 : b (x0 + x1) + d = b x1 := by rw [map_add]; linarith
    have e2 : b (x0 - x1) + d = - b x1 := by rw [map_sub]; linarith
    obtain ⟨v, H3⟩ := eq_mult Set.univ (fun x => (f x + l * g x) + m * (a x + c))
      (fun x => b x + d) p hF2
      (by
        intro x _ y _ α β hα hβ hαβ hz
        apply H2
        simp only [hZ2def, Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul]
        linear_combination hz - d * hαβ)
      (fun x _ h0 => H2 x h0)
      (by
        rcases lt_or_gt_of_ne hx1 with h | h
        · exact ⟨x0 - x1, Set.mem_univ _, by simp only [e2]; linarith⟩
        · exact ⟨x0 + x1, Set.mem_univ _, by simp only [e1]; linarith⟩)
      (by
        rcases lt_or_gt_of_ne hx1 with h | h
        · exact ⟨x0 + x1, Set.mem_univ _, by simp only [e1]; linarith⟩
        · exact ⟨x0 - x1, Set.mem_univ _, by simp only [e2]; linarith⟩)
    exact ⟨l, m, v, hl, hm, fun x => H3 x (Set.mem_univ x)⟩
