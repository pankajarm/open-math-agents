import OMAStatements.S_wp_lebesgue_s_universal_covering_problem_c2
import Mathlib

namespace V5Leb
open OMA.S_wp_lebesgue_s_universal_covering_problem_c2 MeasureTheory Metric

private lemma ediam_disk : ediam (closedBall (0 : Plane) (1/2)) = 1 := by
  have hb : Bornology.IsBounded (closedBall (0 : Plane) (1/2)) := isBounded_closedBall
  have h1 : diam (closedBall (0 : Plane) (1/2)) = 1 := by
    rw [diam_closedBall_eq (0 : Plane) (by norm_num : (0 : ℝ) ≤ 1/2)]; norm_num
  have h2 : ediam (closedBall (0 : Plane) (1/2)) ≠ ⊤ := by
    rw [Ne, ediam_eq_top_iff_unbounded, not_not]; exact hb
  have h3 : diam (closedBall (0 : Plane) (1/2)) = (ediam (closedBall (0 : Plane) (1/2))).toReal := rfl
  rw [h3] at h1
  rw [← ENNReal.ofReal_toReal h2, h1, ENNReal.ofReal_one]

private lemma lower (U : Set Plane) (hU : IsUniversalCover U) :
    ENNReal.ofReal (Real.pi / 4) ≤ volume U := by
  obtain ⟨e, he⟩ := hU.2 _ ediam_disk
  rw [e.image_closedBall] at he
  refine le_trans ?_ (measure_mono he)
  rw [EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow (by norm_num),
    ← ENNReal.ofReal_mul (by positivity)]
  apply le_of_eq
  congr 1
  ring

private lemma coord_le (A : Set Plane) (hA : ediam A = 1) (p q : Plane) (hp : p ∈ A) (hq : q ∈ A)
    (i : Fin 2) : p i - q i ≤ 1 := by
  have h1 : edist (p i) (q i) ≤ 1 :=
    (PiLp.edist_apply_le p q i).trans (hA ▸ Metric.edist_le_ediam_of_mem hp hq)
  rw [edist_dist, ENNReal.ofReal_le_one, Real.dist_eq] at h1
  linarith [le_abs_self (p i - q i)]

private lemma cover (A : Set Plane) (hA : ediam A = 1) : ∃ e : Plane ≃ᵢ Plane, e '' A ⊆ unitSquare := by
  have hne : A.Nonempty := by
    rcases A.eq_empty_or_nonempty with rfl | h
    · simp at hA
    · exact h
  obtain ⟨a, ha⟩ := hne
  have hbdd : ∀ i : Fin 2, BddBelow ((fun p : Plane => p i) '' A) := by
    intro i
    refine ⟨a i - 1, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    have := coord_le A hA a p ha hp i
    simp only
    linarith
  let m : Fin 2 → ℝ := fun i => sInf ((fun p : Plane => p i) '' A)
  let v : Plane := WithLp.toLp 2 m
  refine ⟨IsometryEquiv.addRight (-v), ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  intro i
  have hv : (IsometryEquiv.addRight (-v) p) i = p i - m i := by
    change (p + -v) i = p i - m i
    simp [v, sub_eq_add_neg]
  rw [hv]
  constructor
  · have : m i ≤ p i := csInf_le (hbdd i) ⟨p, hp, rfl⟩
    linarith
  · have : p i - 1 ≤ m i := by
      apply le_csInf (Set.Nonempty.image _ ⟨p, hp⟩)
      rintro _ ⟨q, hq, rfl⟩
      have := coord_le A hA p q hp hq i
      linarith
    linarith

private lemma convex_sq : Convex ℝ unitSquare := by
  have : unitSquare = ⋂ i : Fin 2, (fun p : Plane => p i) ⁻¹' Set.Icc 0 1 := by
    ext p; simp [unitSquare]
  rw [this]
  refine convex_iInter fun i => ?_
  exact (convex_Icc (0 : ℝ) 1).linear_preimage
    ((EuclideanSpace.proj i : Plane →L[ℝ] ℝ) : Plane →ₗ[ℝ] ℝ)

private lemma vol_sq : volume unitSquare = 1 := by
  have : unitSquare = (WithLp.ofLp : Plane → Fin 2 → ℝ) ⁻¹' Set.Icc 0 1 := by
    ext p; simp [unitSquare, Pi.le_def, forall_and]
  rw [this, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage measurableSet_Icc.nullMeasurableSet,
    Real.volume_Icc_pi]
  simp

end V5Leb

theorem OMA.solution : type_of% @OMA.S_wp_lebesgue_s_universal_covering_problem_c2.main :=
  ⟨V5Leb.lower, ⟨V5Leb.convex_sq, V5Leb.cover⟩, V5Leb.vol_sq⟩
