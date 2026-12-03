import OMAStatements.S_arxiv_2310_15359
import Mathlib

open OMA.S_arxiv_2310_15359 in
theorem OMA.W286.hd (ν : ℝ) (hν : 0 < ν) (x : ℝ) :
    HasDerivAt (smoothAbs ν) (smoothSlope ν x) x := by
  have hpos : 0 < x ^ 2 + ν ^ 2 := by positivity
  have := ((hasDerivAt_pow 2 x).add_const (ν ^ 2)).sqrt hpos.ne'
  have h : smoothSlope ν x = (2:ℕ) * x ^ (2 - 1) / (2 * Real.sqrt (x ^ 2 + ν ^ 2)) := by
    have : 0 < Real.sqrt (x ^ 2 + ν ^ 2) := Real.sqrt_pos.mpr hpos
    simp only [smoothSlope, smoothAbs]
    field_simp
    norm_num
    ring
  rw [h]
  exact this

open OMA.S_arxiv_2310_15359 in
theorem OMA.W286.sumLemma (n k : ℕ) (hk : k ≤ n) (s : ℕ → ℝ) :
    (∑ j ∈ Finset.range n, s j * ((if j + 1 = k then (1:ℝ) else 0) - (if j = k then 1 else 0))) =
      (if 0 < k then s (k - 1) else 0) - (if k < n then s k else 0) := by
  simp only [mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_range]
  congr 1
  rcases k with _ | k
  · simp
  · simp only [Nat.add_right_cancel_iff, Finset.sum_ite_eq', Finset.mem_range]
    simp only [Nat.succ_pos, if_true, Nat.add_sub_cancel]
    rw [if_pos (by omega)]

open OMA.S_arxiv_2310_15359 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2310_15359.main := by
  intro R _ _ n ν hν u r₀ k hk
  let e : R → ℕ → ℝ := fun r m => if r = r₀ ∧ m = k then 1 else 0
  have hfun : (fun t ↦ totalVariation n ν (fun r j ↦ u r j + if r = r₀ ∧ j = k then t else 0)) =
      fun t ↦ ∑ r, ∑ j ∈ Finset.range n,
        smoothAbs ν ((u r (j + 1) - u r j) + (e r (j + 1) - e r j) * t) := by
    funext t
    unfold totalVariation
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1
    simp only [e]
    split_ifs <;> ring
  rw [hfun]
  have hterm : ∀ r j, HasDerivAt
      (fun t ↦ smoothAbs ν ((u r (j + 1) - u r j) + (e r (j + 1) - e r j) * t))
      (smoothSlope ν (u r (j + 1) - u r j) * (e r (j + 1) - e r j)) 0 := by
    intro r j
    have h2 : HasDerivAt (fun t : ℝ ↦ (u r (j + 1) - u r j) + (e r (j + 1) - e r j) * t)
        (e r (j + 1) - e r j) 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).const_mul (e r (j + 1) - e r j)).const_add
        (u r (j + 1) - u r j)
    have h3 := (OMA.W286.hd ν hν ((u r (j + 1) - u r j) + (e r (j + 1) - e r j) * 0)).comp
      (0:ℝ) h2
    rw [mul_zero, add_zero] at h3
    exact h3
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun r _ =>
    HasDerivAt.fun_sum (u := Finset.range n) (fun j _ => hterm r j))
  refine hsum.congr_deriv ?_
  · rw [Finset.sum_eq_single r₀]
    · simp only [e, true_and]
      refine (OMA.W286.sumLemma n k hk (fun j => smoothSlope ν (u r₀ (j + 1) - u r₀ j))).trans ?_
      rcases k with _ | k <;> simp
    · intro r _ hr
      simp [e, hr]
    · simp
