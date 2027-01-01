import OMAStatements.S_mo_171803_c2
import Mathlib

namespace W4fMo171803

open OMA.S_mo_171803_c2

/-- Two open cones with apex up meet exactly for small offsets. -/
theorem meet {h : ℝ} (hh : 0 < h) (u : EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    (∃ p ∈ cone h, p - (u, c) ∈ cone h) ↔ |c| < h ∧ ‖u‖ < 2 - |c| / h := by
  constructor
  · rintro ⟨⟨q, z⟩, ⟨h1, h2, h3⟩, h4, h5, h6⟩
    simp only [Prod.fst_sub, Prod.snd_sub] at h1 h2 h3 h4 h5 h6
    refine ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, ?_⟩
    have h7 : ‖u‖ ≤ ‖q‖ + ‖q - u‖ := by
      have := norm_sub_le q (q - u)
      rwa [sub_sub_cancel] at this
    have h8 : |c| / h ≤ z / h + (z - c) / h := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hh.le
    linarith
  · rintro ⟨h1, h2⟩
    have h3 : 0 < h * (2 - ‖u‖) - |c| := by
      have : |c| / h < 2 - ‖u‖ := by linarith
      rw [div_lt_iff₀ hh] at this
      linarith
    obtain ⟨e, he0, he1, he2⟩ : ∃ e : ℝ, 0 < e ∧ e < h - |c| ∧ 2 * e < h * (2 - ‖u‖) - |c| :=
      ⟨min ((h - |c|) / 2) ((h * (2 - ‖u‖) - |c|) / 4), lt_min (by linarith) (by linarith),
        (min_le_left _ _).trans_lt (by linarith), by
          have := min_le_right ((h - |c|) / 2) ((h * (2 - ‖u‖) - |c|) / 4)
          linarith⟩
    obtain ⟨z, hz1, hz2, hz3, hz4, hz5⟩ : ∃ z : ℝ, 0 < z ∧ z < h ∧ 0 < z - c ∧ z - c < h ∧
        z + (z - c) = |c| + 2 * e := by
      rcases le_total 0 c with hc | hc
      · rw [abs_of_nonneg hc] at *
        exact ⟨c + e, by linarith, by linarith, by linarith, by linarith, by ring⟩
      · rw [abs_of_nonpos hc] at *
        exact ⟨e, by linarith, by linarith, by linarith, by linarith, by ring⟩
    have r1 : 0 < 1 - z / h := by rw [sub_pos, div_lt_one hh]; exact hz2
    have r2 : 0 < 1 - (z - c) / h := by rw [sub_pos, div_lt_one hh]; exact hz4
    have hs : ‖u‖ < (1 - z / h) + (1 - (z - c) / h) := by
      have : z / h + (z - c) / h < 2 - ‖u‖ := by
        rw [← add_div, hz5, div_lt_iff₀ hh]; linarith
      linarith
    set r := 1 - z / h
    set r' := 1 - (z - c) / h
    have hr : 0 < r + r' := by linarith
    refine ⟨((r / (r + r')) • u, z), ⟨hz1, hz2, ?_⟩, hz3, hz4, ?_⟩
    · change ‖(r / (r + r')) • u‖ < r
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_lt_iff₀ hr]
      exact mul_lt_mul_of_pos_left hs r1
    · change ‖(r / (r + r')) • u - u‖ < r'
      have : (r / (r + r')) • u - u = -((r' / (r + r')) • u) := by
        rw [← sub_eq_zero, sub_neg_eq_add, sub_add_eq_add_sub, ← add_smul, ← add_div,
          div_self hr.ne', one_smul, sub_self]
      rw [this, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
        div_lt_iff₀ hr]
      exact mul_lt_mul_of_pos_left hs r2

theorem same {h : ℝ} (hh : 0 < h) (v w : Space) : Disjoint (up h v) (up h w) ↔
    h ≤ |w.2 - v.2| ∨ 2 - |w.2 - v.2| / h ≤ ‖w.1 - v.1‖ := by
  rw [← not_iff_not, Set.not_disjoint_iff, not_or, not_le, not_le, ← meet hh (w.1 - v.1)]
  constructor
  · rintro ⟨x, h1, h2⟩
    refine ⟨x - v, h1, ?_⟩
    have : x - v - (w.1 - v.1, w.2 - v.2) = x - w := by
      change x - v - (w - v) = x - w; abel
    rw [this]; exact h2
  · rintro ⟨p, h1, h2⟩
    refine ⟨p + v, by change p + v - v ∈ cone h; rwa [add_sub_cancel_right], ?_⟩
    change p + v - w ∈ cone h
    have : p + v - w = p - (w.1 - v.1, w.2 - v.2) := by
      change p + v - w = p - (w - v); abel
    rw [this]; exact h2

theorem same_down {h : ℝ} (hh : 0 < h) (v w : Space) : Disjoint (down h v) (down h w) ↔
    h ≤ |w.2 - v.2| ∨ 2 - |w.2 - v.2| / h ≤ ‖w.1 - v.1‖ := by
  have e : Disjoint (down h v) (down h w) ↔ Disjoint (up h (-v)) (up h (-w)) := by
    rw [← not_iff_not, Set.not_disjoint_iff, Set.not_disjoint_iff]
    have k : ∀ x y : Space, -x - -y = y - x := fun x y => by abel
    constructor
    · rintro ⟨x, h1, h2⟩
      exact ⟨-x, by change -x - -v ∈ cone h; rw [k]; exact h1, by change -x - -w ∈ cone h; rw [k]; exact h2⟩
    · rintro ⟨x, h1, h2⟩
      refine ⟨-x, ?_, ?_⟩
      · change v - -x ∈ cone h; rw [← k, neg_neg]; exact h1
      · change w - -x ∈ cone h; rw [← k, neg_neg]; exact h2
  rw [e, same hh]
  have e1 : |(-w).2 - (-v).2| = |w.2 - v.2| := by
    rw [← abs_neg]; congr 1; simp; ring
  have e2 : ‖(-w).1 - (-v).1‖ = ‖w.1 - v.1‖ := by
    rw [← norm_neg]; congr 1; simp; abel
  rw [e1, e2]

theorem opp {h : ℝ} (hh : 0 < h) (v w : Space) : Disjoint (up h v) (down h w) ↔
    w.2 - v.2 ≤ 0 ∨ 2 * h ≤ w.2 - v.2 ∨ 2 - (w.2 - v.2) / h ≤ ‖w.1 - v.1‖ := by
  rw [← not_iff_not, Set.not_disjoint_iff, not_or, not_or, not_le, not_le, not_le]
  constructor
  · rintro ⟨x, ⟨h1, h2, h3⟩, h4, h5, h6⟩
    simp only [Prod.fst_sub, Prod.snd_sub] at h1 h2 h3 h4 h5 h6
    refine ⟨by linarith, by linarith, ?_⟩
    have h7 : ‖w.1 - v.1‖ ≤ ‖w.1 - x.1‖ + ‖x.1 - v.1‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    have h8 : (w.2 - v.2) / h = (x.2 - v.2) / h + (w.2 - x.2) / h := by rw [← add_div]; ring
    linarith
  · rintro ⟨h1, h2, h3⟩
    have hn : ‖(1 / 2 : ℝ) • (w.1 - v.1)‖ < 1 - (w.2 - v.2) / 2 / h := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      have : (w.2 - v.2) / 2 / h = (w.2 - v.2) / h / 2 := by ring
      linarith
    refine ⟨(v.1 + (1 / 2 : ℝ) • (w.1 - v.1), v.2 + (w.2 - v.2) / 2), ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
      simp only [Prod.fst_sub, Prod.snd_sub]
    · linarith
    · linarith
    · rw [add_sub_cancel_left, add_sub_cancel_left]; exact hn
    · linarith
    · linarith
    · have e1 : w.1 - (v.1 + (1 / 2 : ℝ) • (w.1 - v.1)) = (1 / 2 : ℝ) • (w.1 - v.1) := by module
      have e2 : w.2 - (v.2 + (w.2 - v.2) / 2) = (w.2 - v.2) / 2 := by ring
      rw [e1, e2]; exact hn

end W4fMo171803

open W4fMo171803 OMA.S_mo_171803_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_171803_c2.main := by
  intro h hh
  refine ⟨same hh, same_down hh, opp hh, fun A B => ?_⟩
  have e1 : ∀ a a' : EuclideanSpace ℝ (Fin 2),
      Disjoint (up h (a, 0)) (up h (a', 0)) ↔ 2 ≤ dist a a' := by
    intro a a'
    rw [same hh, dist_comm, dist_eq_norm]
    simp [hh.not_ge]
  have e2 : ∀ a a' : EuclideanSpace ℝ (Fin 2),
      Disjoint (down h (a, h)) (down h (a', h)) ↔ 2 ≤ dist a a' := by
    intro a a'
    rw [same_down hh, dist_comm, dist_eq_norm]
    simp [hh.not_ge]
  have e3 : ∀ a b : EuclideanSpace ℝ (Fin 2),
      Disjoint (up h (a, 0)) (down h (b, h)) ↔ 1 ≤ dist a b := by
    intro a b
    rw [opp hh, dist_comm, dist_eq_norm]
    simp only [sub_zero, div_self hh.ne']
    constructor
    · rintro (h1 | h1 | h1) <;> linarith
    · intro h1; right; right; linarith
  simp_rw [e1, e2, e3]
