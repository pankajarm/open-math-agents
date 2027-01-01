import OMAStatements.S_arxiv_2607_28614_c2
import Mathlib

open OMA.S_arxiv_2607_28614_c2

namespace L3KE.TMERW

theorem spec_eq (p t s : ℝ) :
    spectrum ℝ (driftMatrix p t s) = {(2 * p - 1) * t / (t + s) - 1, -1} := by
  ext x
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  simp only [driftMatrix, Algebra.algebraMap_eq_smul_one, Matrix.det_fin_two, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one, smul_eq_mul]
  simp only [if_true, show ¬ ((0 : Fin 2) = 1) from by decide, show ¬ ((1 : Fin 2) = 0) from by decide,
    if_false, mul_one, mul_zero, sub_zero, zero_mul]
  constructor
  · intro h
    have h' : (x - ((2 * p - 1) * t / (t + s) - 1)) * (x + 1) = 0 := by
      rw [← h]; ring
    rcases mul_eq_zero.mp h' with h1 | h1
    · left; linarith
    · right; linarith
  · rintro (h | h) <;> subst h <;> ring


theorem key (p t s : ℝ) (ht : 1 ≤ t) (hs : 1 ≤ s) :
    (2 * p - 1) * t / (t + s) - 1 + 1 / 2 = (2 * t / (t + s)) * (p - (3 / 4 + s / (4 * t))) := by
  have h1 : t + s ≠ 0 := by linarith
  have h2 : t ≠ 0 := by linarith
  field_simp
  ring

theorem coef_pos (t s : ℝ) (ht : 1 ≤ t) (hs : 1 ≤ s) : 0 < 2 * t / (t + s) := by
  apply div_pos <;> linarith

theorem lt_iff (p t s : ℝ) (ht : 1 ≤ t) (hs : 1 ≤ s) :
    (2 * p - 1) * t / (t + s) - 1 < -1 / 2 ↔ p < 3 / 4 + s / (4 * t) := by
  have hk := key p t s ht hs
  have hc := coef_pos t s ht hs
  constructor
  · intro h
    by_contra h'
    have : 0 ≤ (2 * t / (t + s)) * (p - (3 / 4 + s / (4 * t))) :=
      mul_nonneg hc.le (by linarith)
    linarith
  · intro h
    have : (2 * t / (t + s)) * (p - (3 / 4 + s / (4 * t))) < 0 :=
      mul_neg_of_pos_of_neg hc (by linarith)
    linarith

theorem eq_iff (p t s : ℝ) (ht : 1 ≤ t) (hs : 1 ≤ s) :
    (2 * p - 1) * t / (t + s) - 1 = -1 / 2 ↔ p = 3 / 4 + s / (4 * t) := by
  have hk := key p t s ht hs
  have hc := coef_pos t s ht hs
  constructor
  · intro h
    have : (2 * t / (t + s)) * (p - (3 / 4 + s / (4 * t))) = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h1
    · linarith
    · linarith
  · intro h
    have : (2 * t / (t + s)) * (p - (3 / 4 + s / (4 * t))) = 0 := by rw [h]; ring
    linarith

theorem gt_iff (p t s : ℝ) (ht : 1 ≤ t) (hs : 1 ≤ s) :
    -1 / 2 < (2 * p - 1) * t / (t + s) - 1 ↔ 3 / 4 + s / (4 * t) < p := by
  have h1 := lt_iff p t s ht hs
  have h2 := eq_iff p t s ht hs
  constructor
  · intro h
    by_contra h'
    rcases lt_or_eq_of_le (not_lt.mp h') with h3 | h3
    · linarith [h1.mpr h3]
    · linarith [h2.mpr h3]
  · intro h
    by_contra h'
    rcases lt_or_eq_of_le (not_lt.mp h') with h3 | h3
    · linarith [h1.mp h3]
    · linarith [h2.mp h3]

theorem super_iff (q t s : ℝ) (ht : 1 ≤ t) (hs : 1 ≤ s) :
    (∃ x ∈ spectrum ℝ (driftMatrix q t s), -1 / 2 < x) ↔ 3 / 4 + s / (4 * t) < q := by
  rw [spec_eq]
  constructor
  · rintro ⟨x, hx, hlt⟩
    rcases hx with hx | hx
    · rw [hx] at hlt
      exact (gt_iff q t s ht hs).mp hlt
    · rw [Set.mem_singleton_iff] at hx
      rw [hx] at hlt
      norm_num at hlt
  · intro h
    exact ⟨_, Set.mem_insert _ _, (gt_iff q t s ht hs).mpr h⟩

end L3KE.TMERW

open L3KE.TMERW in
theorem OMA.solution : type_of% @OMA.S_arxiv_2607_28614_c2.main := by
  intro p t s _ ht hs
  have hsp := spec_eq p t s
  refine ⟨hsp, ?_, ?_, super_iff p t s ht hs, ?_⟩
  · rw [hsp]
    constructor
    · intro h
      exact (lt_iff p t s ht hs).mp (h _ (Set.mem_insert _ _))
    · intro h x hx
      rcases hx with hx | hx
      · rw [hx]; exact (lt_iff p t s ht hs).mpr h
      · rw [Set.mem_singleton_iff] at hx
        rw [hx]; norm_num
  · rw [hsp]
    constructor
    · rintro ⟨_, hmem⟩
      rcases hmem with hx | hx
      · exact (eq_iff p t s ht hs).mp hx.symm
      · rw [Set.mem_singleton_iff] at hx
        norm_num at hx
    · intro h
      have he := (eq_iff p t s ht hs).mpr h
      refine ⟨?_, ?_⟩
      · intro x hx
        rcases hx with hx | hx
        · rw [hx, he]
        · rw [Set.mem_singleton_iff] at hx
          rw [hx]; norm_num
      · rw [← he]
        exact Set.mem_insert _ _
  · constructor
    · rintro ⟨q, hq, hx⟩
      have h1 := (super_iff q t s ht hs).mp hx
      have h2 : s / (4 * t) < 1 / 4 := by linarith [hq.2]
      have h3 : 0 < 4 * t := by linarith
      rw [div_lt_iff₀ h3] at h2
      linarith
    · intro h
      refine ⟨1, ⟨by norm_num, le_rfl⟩, (super_iff 1 t s ht hs).mpr ?_⟩
      have h3 : 0 < 4 * t := by linarith
      have : s / (4 * t) < 1 / 4 := by
        rw [div_lt_iff₀ h3]
        linarith
      linarith
