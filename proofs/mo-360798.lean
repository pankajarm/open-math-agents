import OMAStatements.S_mo_360798
import Mathlib
-- Credit: @pankajarm
open OMA.S_mo_360798
namespace OMA.S_mo_360798.Pf

theorem inter_eq (d : Rat) (u v : DivClass) :
    inter d u v = d * u.1 * v.1 + 2 * u.1 * v.2 + 2 * u.2 * v.1 := rfl

theorem inCone_iff (s : Rat) (D : DivClass) :
    InCone classF (ray s) D ↔ 0 ≤ D.1 ∧ s * D.1 ≤ D.2 := by
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    simp only [classAdd, classScale, classF, ray]
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    refine ⟨D.2 - s * D.1, D.1, by linarith, h1, ?_⟩
    obtain ⟨x, y⟩ := D
    simp only [classAdd, classScale, classF, ray, Prod.mk.injEq]
    constructor <;> ring

theorem inStrict_iff (s : Rat) (D : DivClass) :
    InStrictCone classF (ray s) D ↔ 0 < D.1 ∧ s * D.1 < D.2 := by
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    simp only [classAdd, classScale, classF, ray]
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    refine ⟨D.2 - s * D.1, D.1, by linarith, h1, ?_⟩
    obtain ⟨x, y⟩ := D
    simp only [classAdd, classScale, classF, ray, Prod.mk.injEq]
    constructor <;> ring

theorem F_in (s : Rat) : InCone classF (ray s) classF := by
  rw [inCone_iff]; simp [classF]

theorem ray_in (s : Rat) : InCone classF (ray s) (ray s) := by
  rw [inCone_iff]; simp [ray]

theorem dual_iff (d μ : Rat) (D : DivClass) :
    DualCone d (InCone classF (ray μ)) D ↔ 0 ≤ D.1 ∧ dualSlope d μ * D.1 ≤ D.2 := by
  constructor
  · intro H
    have h1 := H _ (F_in μ)
    have h2 := H _ (ray_in μ)
    simp only [inter_eq, classF, ray, dualSlope] at h1 h2 ⊢
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩ E hE
    rw [inCone_iff] at hE
    obtain ⟨e1, e2⟩ := hE
    simp only [inter_eq, dualSlope] at h2 ⊢
    have := mul_nonneg h1 (sub_nonneg.2 e2)
    have := mul_nonneg e1 (sub_nonneg.2 h2)
    nlinarith

theorem strict_iff (d μ : Rat) (D : DivClass) :
    StrictDualCone d (InCone classF (ray μ)) D ↔ 0 < D.1 ∧ dualSlope d μ * D.1 < D.2 := by
  constructor
  · intro H
    have h1 := H _ (F_in μ) (by simp [classF])
    have h2 := H _ (ray_in μ) (by simp [ray])
    simp only [inter_eq, classF, ray, dualSlope] at h1 h2 ⊢
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩ E hE hne
    rw [inCone_iff] at hE
    obtain ⟨e1, e2⟩ := hE
    simp only [inter_eq, dualSlope] at h2 ⊢
    rcases lt_or_eq_of_le e1 with e1' | e1'
    · have := mul_nonneg h1.le (sub_nonneg.2 e2)
      have := mul_pos e1' (sub_pos.2 h2)
      nlinarith
    · have he2 : E.2 ≠ 0 := by
        intro h0
        apply hne
        obtain ⟨a, b⟩ := E
        simp only at e1' h0
        rw [← e1', h0]
      rw [← e1'] at e2 ⊢
      have : 0 < E.2 := lt_of_le_of_ne (by linarith) (Ne.symm he2)
      nlinarith

theorem pos_iff (d : Rat) (D : DivClass) :
    PosCone d D ↔ 0 ≤ D.1 ∧ -(d / 4) * D.1 ≤ D.2 := by
  unfold PosCone selfInter
  simp only [inter_eq, classF, ray]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨by linarith, ?_⟩
    rcases lt_or_eq_of_le (show 0 ≤ D.1 by linarith) with hx | hx
    · by_contra hc
      push Not at hc
      have : D.1 * (d * D.1 + 4 * D.2) < 0 := mul_neg_of_pos_of_neg hx (by linarith)
      nlinarith
    · rw [← hx] at h2 ⊢
      linarith
  · rintro ⟨h1, h2⟩
    refine ⟨by linarith, by linarith, ?_⟩
    have := mul_nonneg h1 (show 0 ≤ d * D.1 + 4 * D.2 by linarith)
    nlinarith

theorem dual_congr (d : Rat) (K K' : DivClass → Prop) (h : ∀ D, K D ↔ K' D) (D : DivClass) :
    DualCone d K D ↔ DualCone d K' D := by
  have : K = K' := funext fun D => propext (h D)
  rw [this]

theorem strict_congr (d : Rat) (K K' : DivClass → Prop) (h : ∀ D, K D ↔ K' D) (D : DivClass) :
    StrictDualCone d K D ↔ StrictDualCone d K' D := by
  have : K = K' := funext fun D => propext (h D)
  rw [this]

theorem inCone_scale (c s : Rat) (hc : 0 < c) (D : DivClass) :
    InCone classF (classScale c (ray s)) D ↔ InCone classF (ray s) D := by
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    refine ⟨a, b * c, ha, by positivity, ?_⟩
    simp only [classAdd, classScale, classF, ray, Prod.mk.injEq]
    constructor <;> ring
  · rintro ⟨a, b, ha, hb, rfl⟩
    refine ⟨a, b / c, ha, by positivity, ?_⟩
    simp only [classAdd, classScale, classF, ray, Prod.mk.injEq]
    constructor <;> field_simp

theorem part1 : ∀ d μ : Rat,
      inter d (ray (dualSlope d μ)) (ray μ) = 0 ∧
      (∀ D : DivClass,
        DualCone d (InCone classF (ray μ)) D ↔
          InCone classF (ray (dualSlope d μ)) D) ∧
      (∀ D : DivClass,
        StrictDualCone d (InCone classF (ray μ)) D ↔
          InStrictCone classF (ray (dualSlope d μ)) D) := by
  intro d μ
  refine ⟨?_, fun D => ?_, fun D => ?_⟩
  · simp only [inter_eq, ray, dualSlope]; ring
  · rw [dual_iff, inCone_iff]
  · rw [strict_iff, inStrict_iff]

theorem part2 : ∀ d : Rat,
      (∀ E₁ E₂ : DivClass,
        0 < inter d E₁ classF → 0 < inter d E₂ classF →
        selfInter d E₁ < 0 → selfInter d E₂ < 0 →
        inter d E₁ E₂ < 0) ∧
      (∀ E₀ : DivClass,
        0 < inter d E₀ classF → selfInter d E₀ < 0 →
        let μ₀ := E₀.2 / E₀.1
        μ₀ < -(d / 4) ∧
        -(d / 4) < dualSlope d μ₀ ∧
        0 < selfInter d (ray (dualSlope d μ₀)) ∧
        (∀ E : DivClass,
          0 < inter d E classF → 0 ≤ inter d E E₀ →
          InCone classF (ray (dualSlope d μ₀)) E ∧
          InCone classF (ray μ₀) E)) := by
  intro d
  refine ⟨?_, ?_⟩
  · rintro ⟨x1, y1⟩ ⟨x2, y2⟩ h1 h2 h3 h4
    simp only [selfInter, inter_eq, classF] at h1 h2 h3 h4 ⊢
    have hx1 : 0 < x1 := by linarith
    have hx2 : 0 < x2 := by linarith
    have a1 : d * x1 + 4 * y1 < 0 := by
      by_contra hc; push Not at hc; nlinarith [mul_nonneg hx1.le hc]
    have a2 : d * x2 + 4 * y2 < 0 := by
      by_contra hc; push Not at hc; nlinarith [mul_nonneg hx2.le hc]
    nlinarith [mul_pos hx1 hx2, mul_neg_of_pos_of_neg hx2 a1, mul_neg_of_pos_of_neg hx1 a2]
  · rintro ⟨x0, y0⟩ h1 h2
    intro μ₀
    simp only [selfInter, inter_eq, classF] at h1 h2
    have hx0 : 0 < x0 := by linarith
    have a0 : d * x0 + 4 * y0 < 0 := by
      by_contra hc; push Not at hc; nlinarith [mul_nonneg hx0.le hc]
    have hμ : μ₀ = y0 / x0 := rfl
    have hμ' : y0 = μ₀ * x0 := by rw [hμ]; field_simp
    have k1 : μ₀ < -(d / 4) := by
      rw [hμ'] at a0; nlinarith
    have k2 : -(d / 4) < dualSlope d μ₀ := by unfold dualSlope; linarith
    refine ⟨k1, k2, ?_, ?_⟩
    · simp only [selfInter, inter_eq, ray, dualSlope]; linarith
    · rintro ⟨x, y⟩ h3 h4
      simp only [inter_eq, classF] at h3 h4
      have hx : 0 < x := by linarith
      rw [hμ'] at h4
      have h5 : 0 ≤ d * x + 2 * x * μ₀ + 2 * y := by
        by_contra hc; push Not at hc; nlinarith [mul_neg_of_pos_of_neg hx0 hc]
      have c1 : InCone classF (ray (dualSlope d μ₀)) (x, y) := by
        rw [inCone_iff]; simp only [dualSlope]; constructor <;> linarith
      refine ⟨c1, ?_⟩
      rw [inCone_iff] at c1 ⊢
      refine ⟨c1.1, ?_⟩
      simp only at c1 ⊢
      nlinarith [c1.2]

theorem pos_eq (d : Rat) (D : DivClass) : PosCone d D ↔ InCone classF (ray (-(d / 4))) D := by
  rw [pos_iff, inCone_iff]

theorem part3 : ∀ d : Rat,
      (∀ D : DivClass, PosCone d D ↔ InCone classF (ray (-(d / 4))) D) ∧
      (∀ D : DivClass, DualCone d (PosCone d) D ↔ PosCone d D) ∧
      (∀ F' : DivClass,
        0 < inter d F' classF → selfInter d F' = 0 →
        F' = classScale F'.1 (ray (-(d / 4))) ∧
        (∀ D : DivClass, InCone classF F' D ↔ PosCone d D) ∧
        (∀ D : DivClass, DualCone d (InCone classF F') D ↔ PosCone d D)) := by
  intro d
  have sd : ∀ D, DualCone d (PosCone d) D ↔ PosCone d D := by
    intro D
    rw [dual_congr d _ _ (pos_eq d) D, dual_iff, pos_iff]
    simp only [dualSlope]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
  refine ⟨pos_eq d, sd, ?_⟩
  rintro ⟨x, y⟩ h1 h2
  simp only [selfInter, inter_eq, classF] at h1 h2
  have hx : 0 < x := by linarith
  have hy : y = -(d / 4) * x := by
    have : x * (d * x + 4 * y) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  have e : (x, y) = classScale (x, y).1 (ray (-(d / 4))) := by
    simp only [classScale, ray, Prod.mk.injEq]
    exact ⟨by ring, by rw [hy]; ring⟩
  have c : ∀ D, InCone classF (x, y) D ↔ PosCone d D := by
    intro D
    rw [e, inCone_scale _ _ hx, pos_eq]
  refine ⟨e, c, fun D => ?_⟩
  rw [dual_congr d _ _ c D, sd]

theorem part4 : ∀ d μ : Rat,
      ((∀ E : DivClass, InCone classF (ray μ) E → 0 ≤ selfInter d E) ↔
        -(d / 4) ≤ μ) ∧
      (-(d / 4) ≤ μ →
        (∀ D : DivClass, InCone classF (ray μ) D → PosCone d D) ∧
        (∀ D : DivClass, PosCone d D → DualCone d (InCone classF (ray μ)) D)) := by
  intro d μ
  refine ⟨⟨fun H => ?_, fun H E hE => ?_⟩, fun H => ⟨fun D hD => ?_, fun D hD => ?_⟩⟩
  · have := H _ (ray_in μ)
    simp only [selfInter, inter_eq, ray] at this
    linarith
  · rw [inCone_iff] at hE
    obtain ⟨h1, h2⟩ := hE
    simp only [selfInter, inter_eq]
    have := mul_nonneg h1 (sub_nonneg.2 h2)
    have := mul_nonneg (mul_nonneg h1 h1) (show 0 ≤ d + 4 * μ by linarith)
    nlinarith
  · rw [inCone_iff] at hD
    rw [pos_iff]
    refine ⟨hD.1, ?_⟩
    nlinarith [mul_le_mul_of_nonneg_right H hD.1]
  · rw [pos_iff] at hD
    rw [dual_iff]
    refine ⟨hD.1, ?_⟩
    simp only [dualSlope]
    have : -(d / 2) - μ ≤ -(d / 4) := by linarith
    nlinarith [mul_le_mul_of_nonneg_right this hD.1]

theorem part5 : ∀ d μ : Rat,
      (DualCone d (InCone classF (ray μ)) classAntiK ↔ -(d / 2) ≤ μ) ∧
      (StrictDualCone d (InCone classF (ray μ)) classAntiK ↔ -(d / 2) < μ) ∧
      (d ≤ 0 → μ ≤ -(d / 4) →
        ¬ StrictDualCone d (InCone classF (ray μ)) classAntiK) := by
  intro d μ
  have a : StrictDualCone d (InCone classF (ray μ)) classAntiK ↔ -(d / 2) < μ := by
    rw [strict_iff]; simp only [classAntiK, dualSlope]
    constructor
    · rintro ⟨_, h⟩; linarith
    · intro h; exact ⟨one_pos, by linarith⟩
  refine ⟨?_, a, fun h1 h2 h3 => ?_⟩
  · rw [dual_iff]; simp only [classAntiK, dualSlope]
    constructor
    · rintro ⟨_, h⟩; linarith
    · intro h; exact ⟨zero_le_one, by linarith⟩
  · have := a.1 h3
    linarith

theorem hz_eq (e : Nat) : hirzebruchSection e = classScale (1 / 2) (ray (-2 - (e : Rat))) := by
  simp only [hirzebruchSection, classScale, ray, Prod.mk.injEq]
  constructor <;> ring

theorem part6a : ∀ e : Nat,
        let C₀ := hirzebruchSection e
        inter 8 C₀ classF = 1 ∧
        selfInter 8 C₀ = -(e : Rat) ∧
        inter 8 C₀ classAntiK = 2 - (e : Rat) ∧
        (∀ D : DivClass,
          DualCone 8 (InCone classF C₀) D ↔
            InCone classF (classAdd C₀ (classScale (e : Rat) classF)) D) ∧
        (DualCone 8 (InCone classF C₀) classAntiK ↔ e ≤ 2) ∧
        (StrictDualCone 8 (InCone classF C₀) classAntiK ↔ e ≤ 1) := by
  intro e C₀
  have hC : ∀ D, InCone classF C₀ D ↔ InCone classF (ray (-2 - (e : Rat))) D := by
    intro D
    show InCone classF (hirzebruchSection e) D ↔ _
    rw [hz_eq, inCone_scale _ _ (by norm_num)]
  have h2 : classAdd C₀ (classScale (e : Rat) classF) =
      classScale (1 / 2) (ray (dualSlope 8 (-2 - (e : Rat)))) := by
    simp only [C₀, hirzebruchSection, classAdd, classScale, classF, ray, dualSlope,
      Prod.mk.injEq]
    constructor <;> ring
  refine ⟨?_, ?_, ?_, fun D => ?_, ?_, ?_⟩
  · simp only [C₀, hirzebruchSection, inter_eq, classF]; norm_num
  · simp only [C₀, hirzebruchSection, selfInter, inter_eq]; ring
  · simp only [C₀, hirzebruchSection, inter_eq, classAntiK]; ring
  · rw [dual_congr _ _ _ hC, h2, inCone_scale _ _ (by norm_num), dual_iff, inCone_iff]
  · rw [dual_congr _ _ _ hC, dual_iff]
    simp only [classAntiK, dualSlope]
    constructor
    · rintro ⟨_, h⟩
      have : (e : Rat) ≤ 2 := by linarith
      exact_mod_cast this
    · intro h
      have : (e : Rat) ≤ 2 := by exact_mod_cast h
      exact ⟨zero_le_one, by linarith⟩
  · rw [strict_congr _ _ _ hC, strict_iff]
    simp only [classAntiK, dualSlope]
    constructor
    · rintro ⟨_, h⟩
      have : (e : Rat) < 2 := by linarith
      have : e < 2 := by exact_mod_cast this
      omega
    · intro h
      have : (e : Rat) ≤ 1 := by exact_mod_cast h
      exact ⟨one_pos, by linarith⟩

theorem part6b : ∀ p : Rat × DivClass,
        (p = (4, (1, -1)) ∨ p = (2, (2, -1)) ∨ p = (1, (4, -1))) →
        selfInter p.1 p.2 = 0 ∧
        inter p.1 p.2 classAntiK = 2 ∧
        0 < inter p.1 p.2 classF ∧
        (∀ D : DivClass,
          DualCone p.1 (InCone classF p.2) D ↔ InCone classF p.2 D) ∧
        StrictDualCone p.1 (InCone classF p.2) classAntiK := by
  have gen : ∀ (d : Rat) (F' : DivClass), 0 < d → 0 < inter d F' classF →
      selfInter d F' = 0 → inter d F' classAntiK = 2 →
      selfInter d F' = 0 ∧
        inter d F' classAntiK = 2 ∧
        0 < inter d F' classF ∧
        (∀ D : DivClass,
          DualCone d (InCone classF F') D ↔ InCone classF F' D) ∧
        StrictDualCone d (InCone classF F') classAntiK := by
    intro d F' hd h1 h2 h3
    obtain ⟨e, c, dd⟩ := (part3 d).2.2 F' h1 h2
    refine ⟨h2, h3, h1, fun D => by rw [dd, c], ?_⟩
    have hx : 0 < F'.1 := by simp only [inter_eq, classF] at h1; linarith
    have : ∀ D, InCone classF F' D ↔ InCone classF (ray (-(d / 4))) D := by
      intro D
      conv_lhs => rw [e]
      rw [inCone_scale _ _ hx]
    rw [strict_congr _ _ _ this, strict_iff]
    simp only [classAntiK, dualSlope]
    exact ⟨one_pos, by linarith⟩
  rintro p (rfl | rfl | rfl) <;>
    exact gen _ _ (by norm_num) (by simp only [inter_eq, classF]; norm_num)
      (by simp only [selfInter, inter_eq]; norm_num)
      (by simp only [inter_eq, classAntiK]; norm_num)

end OMA.S_mo_360798.Pf

theorem OMA.solution : type_of% @OMA.S_mo_360798.main :=
  ⟨OMA.S_mo_360798.Pf.part1, OMA.S_mo_360798.Pf.part2, OMA.S_mo_360798.Pf.part3,
    OMA.S_mo_360798.Pf.part4, OMA.S_mo_360798.Pf.part5,
    OMA.S_mo_360798.Pf.part6a, OMA.S_mo_360798.Pf.part6b⟩
