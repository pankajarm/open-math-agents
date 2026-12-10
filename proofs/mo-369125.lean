import OMAStatements.S_mo_369125
import Mathlib

open Filter in
theorem OMA.solution : type_of% @OMA.S_mo_369125.main := by
  intro m x hx a ha
  obtain ⟨i0, hi0⟩ := hx
  have hm : (0 : ℝ) < m := by
    have : 0 < m := Fin.pos i0
    exact_mod_cast this
  set S := ∑ i, (1 - a * x i ^ 2) ^ 2 with hS
  set r := S / m with hr
  have hF : OMA.S_mo_369125.expectedF m x a = fun n => r ^ n := by
    funext n
    unfold OMA.S_mo_369125.expectedF
    rw [hr, div_pow]
    congr 1
    have : ∀ t : Fin n → Fin m, (∏ j, (1 - a * x (t j) ^ 2)) ^ 2 = ∏ j, (1 - a * x (t j) ^ 2) ^ 2 :=
      fun t => (Finset.prod_pow _ _ _).symm
    simp_rw [this]
    rw [← Fintype.prod_sum (fun (_ : Fin n) (i : Fin m) => (1 - a * x i ^ 2) ^ 2)]
    simp [hS]
  have hr0 : 0 ≤ r := div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) hm.le
  have S2 : S = m - 2 * a * (∑ i, x i ^ 2) + a ^ 2 * ∑ i, x i ^ 4 := by
    rw [hS, Finset.mul_sum, Finset.mul_sum]
    have : (m : ℝ) = ∑ _i : Fin m, (1 : ℝ) := by simp
    rw [this, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    congr 1; funext i; ring
  have h4 : 0 < ∑ i, x i ^ 4 := by
    apply lt_of_lt_of_le _ (Finset.single_le_sum (f := fun i => x i ^ 4)
      (fun i _ => by positivity) (Finset.mem_univ i0))
    positivity
  have conv : (∃ L : ℝ, Tendsto (OMA.S_mo_369125.expectedF m x a) atTop (nhds L)) ↔ r ≤ 1 := by
    rw [hF]
    constructor
    · rintro ⟨L, hL⟩
      by_contra h
      push Not at h
      exact not_tendsto_atTop_of_tendsto_nhds hL (tendsto_pow_atTop_atTop_of_one_lt h)
    · intro h
      rcases h.lt_or_eq with h | h
      · exact ⟨0, tendsto_pow_atTop_nhds_zero_of_lt_one hr0 h⟩
      · exact ⟨1, by simp [h]⟩
  rw [conv]
  unfold OMA.S_mo_369125.moment
  have e : 2 * ((∑ i, x i ^ 2) / m) / ((∑ i, x i ^ 4) / m) = 2 * (∑ i, x i ^ 2) / ∑ i, x i ^ 4 := by
    field_simp
  rw [e, le_div_iff₀ h4, hr, div_le_one hm, S2]
  constructor
  · intro h
    have : a * (a * ∑ i, x i ^ 4 - 2 * ∑ i, x i ^ 2) ≤ 0 := by nlinarith
    have h2 : a * ∑ i, x i ^ 4 - 2 * ∑ i, x i ^ 2 ≤ 0 := by
      by_contra hc
      push Not at hc
      have := mul_pos ha hc
      linarith
    linarith
  · intro h
    nlinarith
