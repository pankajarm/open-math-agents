import OMAStatements.S_mo_385734
import Mathlib
-- Credit: @pankajarm

theorem OMA.S_mo_385734.not_integral_aux : ¬ OMA.S_mo_385734.integralAt (3, 1) := by
  rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩, h, hb⟩
  have hN : OMA.S_mo_385734.num (3, 1) = (532224, 375040) := by decide
  have hD : OMA.S_mo_385734.den (3, 1) = (114, 80) := by decide
  rw [hN, hD] at h
  simp only [OMA.S_mo_385734.mul, Prod.mk.injEq] at h
  simp only at hb
  omega

theorem OMA.S_mo_385734.integral_bar_aux : OMA.S_mo_385734.integralAt (3, -1) := by
  refine ⟨OMA.S_mo_385734.num (3, -1), OMA.S_mo_385734.den (3, -1), ?_, ?_⟩
  · simp only [OMA.S_mo_385734.mul, Prod.mk.injEq]
    constructor <;> ring
  · decide

theorem OMA.solution : type_of% @OMA.S_mo_385734.main := by
  intro Curve overQ genus maps leg isog weak compact X₁ h1 h2 h3 h4 h5 h6
  have hv : OMA.S_mo_385734.valid (3, 1) := by
    unfold OMA.S_mo_385734.valid; decide
  have hvb : OMA.S_mo_385734.valid (OMA.S_mo_385734.bar (3, 1)) := by
    unfold OMA.S_mo_385734.valid OMA.S_mo_385734.bar; decide
  obtain ⟨X, hX, hmap, hg⟩ := h1 (3, 1) hv hvb
    ⟨some (3, 1), by decide, by decide⟩ ⟨some (3, -1), by decide, by decide⟩
    [none, some (0, 0), some (1, 0), some (3, 1), some (3, -1)] (by decide)
    (by
      intro x
      simp only [OMA.S_mo_385734.branch, OMA.S_mo_385734.bar, List.mem_cons,
        List.not_mem_nil, or_false]
      tauto)
  refine ⟨X, hX, by simp at hg; omega, ?_⟩
  rintro G ⟨n, hn, hG⟩ hw
  have hc : maps (compact G) X := h3 G X ⟨n, hn, hG⟩ (by simp at hg; omega) hw
  have hx1 : maps (X₁ (n ^ 2)) (compact G) := by
    refine h4 G n (n ^ 2) ⟨n, hn, hG⟩ hn (by positivity) ?_
    rintro A ⟨a, b, c, d, rfl⟩
    refine ⟨(1 + n ^ 2 * a, n * b, n * c, 1 + n ^ 2 * d), hG _ ⟨n * a, b, c, n * d, ?_⟩, ?_⟩
    · simp only [Prod.mk.injEq]
      refine ⟨by ring, trivial, trivial, by ring⟩
    · simp only [OMA.S_mo_385734.diagLeft, OMA.S_mo_385734.diagRight, Prod.mk.injEq]
      refine ⟨trivial, trivial, by ring, trivial⟩
  have hm : maps (X₁ (n ^ 2)) (leg (3, 1)) := h2 _ _ _ (h2 _ _ _ hx1 hc) hmap
  have hi := h5 (n ^ 2) (3, 1) (by positivity) hv hm
  have := (h6 (3, 1) (OMA.S_mo_385734.bar (3, 1)) hv hvb hi).mpr
    OMA.S_mo_385734.integral_bar_aux
  exact OMA.S_mo_385734.not_integral_aux this
