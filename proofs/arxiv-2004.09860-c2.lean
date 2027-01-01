import OMAStatements.S_arxiv_2004_09860_c2
import Mathlib

/-! Proof: test each flow equation with its own phase pressure and the mechanical equation with the displacement increment,
add, and sum over the time steps. -/

namespace TwoPhase
open OMA.S_arxiv_2004_09860_c2
open scoped NNReal RealInnerProductSpace

lemma energy_step {S : ℝ → ℝ} (hm : Monotone S) (hl : ∃ L, LipschitzWith L S) (a b : ℝ) :
    energy S b - energy S a ≤ b * (S b - S a) := by
  obtain ⟨L, hL⟩ := hl
  have hac : ∀ x y, AbsolutelyContinuousOnInterval S x y := fun x y =>
    (hL.lipschitzOnWith (s := Set.uIcc x y)).absolutelyContinuousOnInterval
  have hi : ∀ x y, IntervalIntegrable (deriv S) MeasureTheory.volume x y := fun x y => (hac x y).intervalIntegrable_deriv
  have hi' : ∀ x y, IntervalIntegrable (fun z => z * deriv S z) MeasureTheory.volume x y := fun x y =>
    (hi x y).continuousOn_mul continuousOn_id
  have h1 : energy S b - energy S a = ∫ z in a..b, z * deriv S z :=
    intervalIntegral.integral_interval_sub_left (hi' 0 b) (hi' 0 a)
  have h2 : b * (S b - S a) = ∫ z in a..b, b * deriv S z := by
    rw [intervalIntegral.integral_const_mul, (hac a b).integral_deriv_eq_sub]
  have hd : ∀ z, 0 ≤ deriv S z := fun z => hm.deriv_nonneg
  rw [h1, h2]
  rcases le_total a b with h | h
  · refine intervalIntegral.integral_mono_on h (hi' a b) ((hi a b).const_mul b) fun z hz => ?_
    exact mul_le_mul_of_nonneg_right hz.2 (hd z)
  · rw [intervalIntegral.integral_symm b a, intervalIntegral.integral_symm b a, neg_le_neg_iff]
    refine intervalIntegral.integral_mono_on h ((hi b a).const_mul b) (hi' b a) fun z hz => ?_
    exact mul_le_mul_of_nonneg_right hz.1 (hd z)

lemma energy_nonneg {S : ℝ → ℝ} (hm : Monotone S) (hl : ∃ L, LipschitzWith L S) (a : ℝ) : 0 ≤ energy S a := by
  have h := energy_step hm hl a 0
  have h0 : energy S 0 = 0 := by simp [energy]
  rw [h0, zero_mul] at h
  linarith

/-- the accumulation term in one cell, multiplied by the time step -/
lemma cell {S : ℝ → ℝ} (hm : Monotone S) (hl : ∃ L, LipschitzWith L S) (q q' : Fin 2 → ℝ) {φ φ' : ℝ} (hφ : 0 ≤ φ) :
    φ' * energy S (q' 0 - q' 1) - φ * energy S (q 0 - q 1) + (φ' - φ) * eqPressure S q' ≤
      ∑ α, (φ' * satAt S α q' - φ * satAt S α q) * q' α := by
  have h := mul_le_mul_of_nonneg_left (energy_step hm hl (q 0 - q 1) (q' 0 - q' 1)) hφ
  simp only [Fin.sum_univ_two, satAt, sat, eqPressure, if_true, one_ne_zero, if_false]
  nlinarith

section
variable {dim : ℕ} {I C F V : Type} [Fintype C] [Fintype F] [AddCommGroup V] [Module ℝ V]

lemma elastic_nonneg (D : Disc dim I C F V) (P : Data dim C) (v : V) : 0 ≤ elastic D P v v := by
  refine Finset.sum_nonneg fun c _ => mul_nonneg (D.vol_nonneg c) (add_nonneg ?_ ?_)
  · exact mul_nonneg (mul_nonneg (by norm_num) P.μ_nonneg)
      (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _)
  · rw [mul_assoc]; exact mul_nonneg P.lam_nonneg (mul_self_nonneg _)

lemma elastic_comm (D : Disc dim I C F V) (P : Data dim C) (u v : V) : elastic D P u v = elastic D P v u := by
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1
  have : ∑ i, ∑ j, D.strain u c i j * D.strain v c i j = ∑ i, ∑ j, D.strain v c i j * D.strain u c i j :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [this]; ring

lemma elastic_sub_right (D : Disc dim I C F V) (P : Data dim C) (u v w : V) :
    elastic D P u (v - w) = elastic D P u v - elastic D P u w := by
  simp only [elastic, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  have : ∑ i, ∑ j, D.strain u c i j * D.strain (v - w) c i j =
      ∑ i, ∑ j, D.strain u c i j * D.strain v c i j - ∑ i, ∑ j, D.strain u c i j * D.strain w c i j := by
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [map_sub, Pi.sub_apply, Matrix.sub_apply]; ring
  rw [this]
  simp only [map_sub, Pi.sub_apply, Matrix.trace_sub]; ring

lemma elastic_step (D : Disc dim I C F V) (P : Data dim C) (u v : V) :
    1 / 2 * elastic D P u u - 1 / 2 * elastic D P v v ≤ elastic D P u (u - v) := by
  have h := elastic_nonneg D P (u - v)
  rw [elastic_sub_right, elastic_comm D P (u - v) u, elastic_comm D P (u - v) v, elastic_sub_right,
    elastic_sub_right, elastic_comm D P v u] at h
  rw [elastic_sub_right]
  linarith

/-- summing a weighted cellwise accumulation term over the phases -/
lemma swap {X : Type} [Fintype X] (w : X → ℝ) (G : X → Fin 2 → ℝ) {d : ℝ} (hd : d ≠ 0) (q : X → Fin 2 → ℝ) :
    d * ∑ α, ∑ x, w x * (G x α / d * q x α) = ∑ x, w x * ∑ α, G x α * q x α := by
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  field_simp

lemma step (D : Disc dim I C F V) (P : Data dim C) {N : ℕ} {δ : ℕ → ℝ} {hC : ℕ → Fin 2 → C → ℝ}
    {hF : ℕ → Fin 2 → F → ℝ} {p : ℕ → Fin 2 → I → ℝ} {u : ℕ → V} {φ : ℕ → C → ℝ}
    (hs : Solution D P N δ hC hF p u φ) {n : ℕ} (hn : n < N) (hδ : 0 < δ n) (hφ : ∀ c, 0 ≤ φ n c)
    (hd : ∀ f, 0 ≤ aperture D (u n) f) :
    total D P (p (n + 1)) (u (n + 1)) (φ (n + 1)) - total D P (p n) (u n) (φ n) +
      δ n * ∑ α, darcy D P (u (n + 1)) (p (n + 1)) α (p (n + 1) α) ≤
      D.load (u (n + 1)) - D.load (u n) + δ n * ∑ α, source D (hC n) (hF n) α (p (n + 1) α) := by
  have hflow := congrArg (fun r => δ n * r)
    (Finset.sum_congr (rfl : (Finset.univ : Finset (Fin 2)) = Finset.univ)
      fun α _ => hs.flow n hn α (p (n + 1) α))
  simp only [Finset.sum_add_distrib, mul_add] at hflow
  have e1 := swap D.vol (fun c α => φ (n + 1) c * satAt P.SC α (pC D (p (n + 1)) c) - φ n c * satAt P.SC α (pC D (p n) c))
    hδ.ne' (fun c α => p (n + 1) α (D.recC c))
  have e2 := swap D.area (fun f α => aperture D (u (n + 1)) f * satAt P.SF α (pF D (p (n + 1)) f) -
    aperture D (u n) f * satAt P.SF α (pF D (p n) f)) hδ.ne' (fun f α => p (n + 1) α (D.recF f))
  rw [e1, e2] at hflow
  have hmech := hs.mechanics n hn (u (n + 1) - u n)
  have hel := elastic_step D P (u (n + 1)) (u n)
  have b1 : ∑ c, D.vol c * (φ (n + 1) c * energy P.SC (pC D (p (n + 1)) c 0 - pC D (p (n + 1)) c 1)) -
      ∑ c, D.vol c * (φ n c * energy P.SC (pC D (p n) c 0 - pC D (p n) c 1)) +
      (∑ c, D.vol c * (1 / (2 * P.M) * eqPressure P.SC (pC D (p (n + 1)) c) ^ 2) -
        ∑ c, D.vol c * (1 / (2 * P.M) * eqPressure P.SC (pC D (p n) c) ^ 2)) +
      ∑ c, D.vol c * (P.b * eqPressure P.SC (pC D (p (n + 1)) c) * (D.strain (u (n + 1) - u n) c).trace) ≤
      ∑ c, D.vol c * ∑ α, (φ (n + 1) c * satAt P.SC α (pC D (p (n + 1)) c) - φ n c * satAt P.SC α (pC D (p n) c)) *
        p (n + 1) α (D.recC c) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun c _ => ?_
    have h1 := cell P.monoC P.lipC (pC D (p n) c) (pC D (p (n + 1)) c) (φ' := φ (n + 1) c) (hφ c)
    rw [hs.porosity n hn c] at h1
    have h2 : 1 / (2 * P.M) * eqPressure P.SC (pC D (p (n + 1)) c) ^ 2 - 1 / (2 * P.M) * eqPressure P.SC (pC D (p n) c) ^ 2 ≤
        1 / P.M * (eqPressure P.SC (pC D (p (n + 1)) c) - eqPressure P.SC (pC D (p n) c)) *
          eqPressure P.SC (pC D (p (n + 1)) c) := by
      have h3 : 0 ≤ 1 / (2 * P.M) * (eqPressure P.SC (pC D (p (n + 1)) c) - eqPressure P.SC (pC D (p n) c)) ^ 2 :=
        mul_nonneg (by have := P.M_pos; positivity) (sq_nonneg _)
      have h4 : 1 / P.M = 2 * (1 / (2 * P.M)) := by have := P.M_pos; field_simp
      rw [h4]; linarith
    have h5 := mul_le_mul_of_nonneg_left (le_trans (by linarith :
      (φ (n + 1) c * energy P.SC (pC D (p (n + 1)) c 0 - pC D (p (n + 1)) c 1) -
        φ n c * energy P.SC (pC D (p n) c 0 - pC D (p n) c 1)) +
        (1 / (2 * P.M) * eqPressure P.SC (pC D (p (n + 1)) c) ^ 2 - 1 / (2 * P.M) * eqPressure P.SC (pC D (p n) c) ^ 2) +
        P.b * eqPressure P.SC (pC D (p (n + 1)) c) * (D.strain (u (n + 1) - u n) c).trace ≤ _) h1) (D.vol_nonneg c)
    refine le_trans (le_of_eq ?_) h5
    ring
  have b2 : ∑ f, D.area f * (aperture D (u (n + 1)) f * energy P.SF (pF D (p (n + 1)) f 0 - pF D (p (n + 1)) f 1)) -
      ∑ f, D.area f * (aperture D (u n) f * energy P.SF (pF D (p n) f 0 - pF D (p n) f 1)) -
      ∑ f, D.area f * (eqPressure P.SF (pF D (p (n + 1)) f) * D.jump (u (n + 1) - u n) f) ≤
      ∑ f, D.area f * ∑ α, (aperture D (u (n + 1)) f * satAt P.SF α (pF D (p (n + 1)) f) -
        aperture D (u n) f * satAt P.SF α (pF D (p n) f)) * p (n + 1) α (D.recF f) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun f _ => ?_
    have h1 := mul_le_mul_of_nonneg_left
      (cell P.monoF P.lipF (pF D (p n) f) (pF D (p (n + 1)) f) (φ' := aperture D (u (n + 1)) f) (hd f)) (D.area_nonneg f)
    refine le_trans (le_of_eq ?_) h1
    have h2 : D.jump (u (n + 1) - u n) f = -(aperture D (u (n + 1)) f - aperture D (u n) f) := by
      simp only [aperture, map_sub, Pi.sub_apply]; ring
    rw [h2]; ring
  rw [map_sub D.load] at hmech
  simp only [total]
  linarith

lemma total_nonneg (D : Disc dim I C F V) (P : Data dim C) {p : Fin 2 → I → ℝ} {u : V} {φ : C → ℝ}
    (hφ : ∀ c, 0 ≤ φ c) (hd : ∀ f, 0 ≤ aperture D u f) : 0 ≤ total D P p u φ := by
  have h1 : 0 ≤ ∑ c, D.vol c * (φ c * energy P.SC (pC D p c 0 - pC D p c 1)) :=
    Finset.sum_nonneg fun c _ => mul_nonneg (D.vol_nonneg c) (mul_nonneg (hφ c) (energy_nonneg P.monoC P.lipC _))
  have h2 : 0 ≤ ∑ f, D.area f * (aperture D u f * energy P.SF (pF D p f 0 - pF D p f 1)) :=
    Finset.sum_nonneg fun f _ => mul_nonneg (D.area_nonneg f) (mul_nonneg (hd f) (energy_nonneg P.monoF P.lipF _))
  have h3 : 0 ≤ ∑ c, D.vol c * (1 / (2 * P.M) * eqPressure P.SC (pC D p c) ^ 2) :=
    Finset.sum_nonneg fun c _ => mul_nonneg (D.vol_nonneg c) (by have := P.M_pos; positivity)
  have h4 := elastic_nonneg D P u
  simp only [total]
  linarith

end
end TwoPhase

open TwoPhase OMA.S_arxiv_2004_09860_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2004_09860_c2.main := by
  intro dim I C F V _ _ _ _ D P N δ hC hF p u φ hδ hs hpos
  refine ⟨?_, fun q => ⟨energy_nonneg P.monoC P.lipC q, energy_nonneg P.monoF P.lipF q⟩, elastic_nonneg D P,
    total_nonneg D P (hpos N le_rfl).1 (hpos N le_rfl).2, ?_⟩
  · have key : ∀ m ≤ N, total D P (p m) (u m) (φ m) +
        ∑ n ∈ Finset.range m, δ n * ∑ α, darcy D P (u (n + 1)) (p (n + 1)) α (p (n + 1) α) ≤
        total D P (p 0) (u 0) (φ 0) + D.load (u m - u 0) +
          ∑ n ∈ Finset.range m, δ n * ∑ α, source D (hC n) (hF n) α (p (n + 1) α) := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have h1 := ih (by omega)
        have h2 := step D P hs (show m < N by omega) (hδ m (by omega)) (hpos m (by omega)).1 (hpos m (by omega)).2
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        rw [map_sub] at h1 ⊢
        linarith
    exact key N le_rfl
  · intro hmob hK n hn α
    refine add_nonneg (Finset.sum_nonneg fun c _ => mul_nonneg (D.vol_nonneg c) (mul_nonneg (hmob α _).1 (hK c _)))
      (Finset.sum_nonneg fun f _ => mul_nonneg (D.area_nonneg f) (mul_nonneg (mul_nonneg (hmob α _).2 ?_) ?_))
    · have := (hpos (n + 1) hn).2 f
      positivity
    · exact real_inner_self_nonneg
