import OMAStatements.S_mo_345058
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_345058.X

open MeasureTheory

theorem flux_nonneg_eq (p t : ℝ) (hp : 2 ≤ p) (ht : 0 ≤ t) : flux p t = t ^ (p - 1) := by
  unfold flux
  rw [abs_of_nonneg ht]
  rcases ht.lt_or_eq with h | h
  · rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add_one h.ne']
  · subst h
    rw [mul_zero, Real.zero_rpow (by linarith)]

theorem flux_neg (p t : ℝ) : flux p (-t) = - flux p t := by
  unfold flux
  rw [abs_neg]; ring

theorem flux_lt (p a b : ℝ) (hp : 2 ≤ p) (h : b < a) : flux p b < flux p a := by
  rcases le_or_gt 0 b with hb | hb
  · rw [flux_nonneg_eq p a hp (by linarith), flux_nonneg_eq p b hp hb]
    exact Real.rpow_lt_rpow hb h (by linarith)
  · rcases le_or_gt a 0 with ha | ha
    · have e1 := flux_neg p (-a)
      have e2 := flux_neg p (-b)
      rw [neg_neg] at e1 e2
      rw [e1, e2, flux_nonneg_eq p (-a) hp (by linarith), flux_nonneg_eq p (-b) hp (by linarith)]
      have := Real.rpow_lt_rpow (by linarith : (0:ℝ) ≤ -a) (by linarith : -a < -b)
        (by linarith : (0:ℝ) < p - 1)
      linarith
    · have e2 := flux_neg p (-b)
      rw [neg_neg] at e2
      rw [e2, flux_nonneg_eq p (-b) hp (by linarith), flux_nonneg_eq p a hp (by linarith)]
      have h1 := Real.rpow_pos_of_pos ha (p - 1)
      have h2 := Real.rpow_pos_of_pos (by linarith : (0:ℝ) < -b) (p - 1)
      linarith

theorem part1 (p a b : ℝ) (hp : 2 ≤ p) (hab : a ≠ b) : 0 < (flux p a - flux p b) * (a - b) := by
  rcases hab.lt_or_gt with h | h
  · have := flux_lt p b a hp h
    exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  · have := flux_lt p a b hp h
    exact mul_pos (by linarith) (by linarith)

theorem term_nonneg (p a b : ℝ) (hp : 2 ≤ p) : 0 ≤ (flux p a - flux p b) * (a - b) := by
  by_cases h : a = b
  · subst h; simp
  · exact (part1 p a b hp h).le

theorem term_zero (p a b : ℝ) (hp : 2 ≤ p) (h0 : (flux p a - flux p b) * (a - b) = 0) : a = b := by
  by_contra h
  have := part1 p a b hp h
  linarith

theorem part2 (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
      (n : ℕ) (p : Fin n → ℝ) (q : ℝ)
      (u v f : Ω → ℝ) (Du Dv : Fin n → Ω → ℝ)
      (hp : ∀ i, 2 ≤ p i) (hq : 2 ≤ q)
      (hA : Integrable (fun x =>
        (∑ i : Fin n, flux (p i) (Du i x) * (Du i x - Dv i x)) +
          flux q (u x) * (u x - v x)) μ)
      (hB : Integrable (fun x =>
        (∑ i : Fin n, flux (p i) (Dv i x) * (Du i x - Dv i x)) +
          flux q (v x) * (u x - v x)) μ)
      (eA : (∫ x, ((∑ i : Fin n, flux (p i) (Du i x) * (Du i x - Dv i x)) +
        flux q (u x) * (u x - v x)) ∂μ) = ∫ x, f x * (u x - v x) ∂μ)
      (eB : (∫ x, ((∑ i : Fin n, flux (p i) (Dv i x) * (Du i x - Dv i x)) +
        flux q (v x) * (u x - v x)) ∂μ) = ∫ x, f x * (u x - v x) ∂μ) :
      (u =ᵐ[μ] v) ∧ ∀ i : Fin n, Du i =ᵐ[μ] Dv i := by
  set Δ : Ω → ℝ := fun x => (∑ i : Fin n, (flux (p i) (Du i x) - flux (p i) (Dv i x)) *
    (Du i x - Dv i x)) + (flux q (u x) - flux q (v x)) * (u x - v x) with hΔ
  have hΔe : Δ = fun x => ((∑ i : Fin n, flux (p i) (Du i x) * (Du i x - Dv i x)) +
          flux q (u x) * (u x - v x)) - ((∑ i : Fin n, flux (p i) (Dv i x) * (Du i x - Dv i x)) +
          flux q (v x) * (u x - v x)) := by
    funext x
    simp only [hΔ, sub_mul, Finset.sum_sub_distrib]
    ring
  have hint : Integrable Δ μ := by rw [hΔe]; exact hA.sub hB
  have hz : ∫ x, Δ x ∂μ = 0 := by
    rw [hΔe, integral_sub hA hB, eA, eB, sub_self]
  have hnn : ∀ x, 0 ≤ Δ x := fun x =>
    add_nonneg (Finset.sum_nonneg fun i _ => term_nonneg _ _ _ (hp i)) (term_nonneg _ _ _ hq)
  have hae : Δ =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x => hnn x) hint).mp hz
  have key : ∀ x, Δ x = 0 → u x = v x ∧ ∀ i, Du i x = Dv i x := by
    intro x hx
    have hs := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => term_nonneg (p i) (Du i x) (Dv i x) (hp i))
    have ht := term_nonneg q (u x) (v x) hq
    obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg hs ht).mp hx
    refine ⟨term_zero _ _ _ hq h2, fun i => term_zero _ _ _ (hp i) ?_⟩
    exact (Finset.sum_eq_zero_iff_of_nonneg
      (fun i (_ : i ∈ Finset.univ) => term_nonneg (p i) (Du i x) (Dv i x) (hp i))).mp h1 i
      (Finset.mem_univ i)
  refine ⟨?_, fun i => ?_⟩
  · filter_upwards [hae] with x hx
    exact (key x hx).1
  · filter_upwards [hae] with x hx
    exact (key x hx).2 i

end OMA.S_mo_345058.X

theorem OMA.solution : type_of% @OMA.S_mo_345058.main :=
  ⟨OMA.S_mo_345058.X.part1, fun Ω _ μ n p q u v f Du Dv hp hq hA hB eA eB =>
    OMA.S_mo_345058.X.part2 Ω μ n p q u v f Du Dv hp hq hA hB eA eB⟩
