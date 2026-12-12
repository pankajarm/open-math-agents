import OMAStatements.S_mo_304136
import Mathlib

-- Credit: @pankajarm
namespace OMA.W3P

open OMA.S_mo_304136

lemma deriv0 {n : ℕ} (a : Fin n → Fin n → ℝ) (s : Fin n → Bool) :
    HasFDerivAt (𝕜 := ℝ) (landscape a s) 0 0 := by
  have h : ∀ i j, HasFDerivAt (fun x : Fin n → ℝ =>
      (if i = j then (if s i then (1:ℝ) else -1) else a i j) * x i * x j)
      (0 : (Fin n → ℝ) →L[ℝ] ℝ) 0 := by
    intro i j
    have := ((hasFDerivAt_apply (𝕜 := ℝ) i (0 : Fin n → ℝ)).const_mul
      (if i = j then (if s i then (1:ℝ) else -1) else a i j)).mul
      (hasFDerivAt_apply (𝕜 := ℝ) j (0 : Fin n → ℝ))
    exact this.congr_fderiv (by simp)
  have h2 : HasFDerivAt (landscape a s)
      (∑ i : Fin n, ∑ j : Fin n, (0 : (Fin n → ℝ) →L[ℝ] ℝ)) 0 := by
    unfold landscape
    exact HasFDerivAt.fun_sum (fun i _ => HasFDerivAt.fun_sum (fun j _ => h i j))
  simpa using h2

lemma single_val {n : ℕ} (a : Fin n → Fin n → ℝ) (s : Fin n → Bool) (i : Fin n)
    (hi : s i = false) (t : ℝ) : landscape a s (Pi.single i t) = -t ^ 2 := by
  unfold landscape
  rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
  · simp [hi]; ring
  · intro j _ hj; simp [hj]
  · simp
  · intro j _ hj; simp [hj]
  · simp

lemma min_true {n : ℕ} (a : Fin n → Fin n → ℝ) (s : Fin n → Bool)
    (h : IsLocalMin (landscape a s) 0) : s = fun _ => true := by
  funext i
  by_contra hne
  have hi : s i = false := by simpa using hne
  have hc : Continuous (fun t : ℝ => (Pi.single i t : Fin n → ℝ)) := by
    exact continuous_pi (fun j => by
      by_cases hj : j = i
      · subst hj; simp only [Pi.single_eq_same]; exact continuous_id'
      · simpa [hj] using continuous_const)
  have ht : Filter.Tendsto (fun t : ℝ => (Pi.single i t : Fin n → ℝ)) (nhds 0) (nhds 0) := by
    simpa using hc.tendsto 0
  have hev := ht.eventually h
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hP⟩ := hev
  have := hP (y := ε / 2) (by rw [Real.dist_eq]; rw [abs_of_pos (by linarith)]; linarith)
  simp only [single_val a s i hi] at this
  have h0 : landscape a s 0 = 0 := by simp [landscape]
  rw [h0] at this
  nlinarith

theorem sol : type_of% @OMA.S_mo_304136.main := by
  intro n a
  refine ⟨fun s => deriv0 _ _, ?_, by simp⟩
  rw [Set.ncard_le_one]
  intro x hx y hy
  rw [min_true _ _ hx, min_true _ _ hy]

end OMA.W3P

theorem OMA.solution : type_of% @OMA.S_mo_304136.main := OMA.W3P.sol
