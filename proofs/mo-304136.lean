import OMAStatements.S_mo_304136
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_304136.main := by
  intro n a
  refine ⟨?_, ?_, by simp⟩
  · intro s
    have : ∀ i j : Fin n, ∀ c : ℝ, HasFDerivAt (fun x : Fin n → ℝ => c * x i * x j)
        (0 : (Fin n → ℝ) →L[ℝ] ℝ) 0 := by
      intro i j c
      have h := ((hasFDerivAt_apply (𝕜 := ℝ) i (0 : Fin n → ℝ)).const_mul c).mul
        (hasFDerivAt_apply (𝕜 := ℝ) j (0 : Fin n → ℝ))
      simp at h
      exact h
    have H := HasFDerivAt.fun_sum (u := Finset.univ) (fun i (_ : i ∈ Finset.univ) =>
      HasFDerivAt.fun_sum (u := Finset.univ) (fun j (_ : j ∈ Finset.univ) =>
        this i j (if i = j then (if s i then 1 else -1) else a s i j)))
    simp only [Finset.sum_const_zero] at H
    exact H
  · have key : ∀ s : Fin n → Bool, IsLocalMin (OMA.S_mo_304136.landscape (a s) s) 0 →
        s = fun _ => true := by
      intro s hs
      funext i
      by_contra hi
      have hi' : s i = false := by simpa using hi
      have hc : Filter.Tendsto (fun t : ℝ => (Pi.single i t : Fin n → ℝ)) (nhds 0) (nhds 0) := by
        have h : Continuous (fun t : ℝ => (Pi.single i t : Fin n → ℝ)) := continuous_single (A := fun _ : Fin n => ℝ) i
        simpa using h.tendsto 0
      have hv : ∀ t : ℝ, OMA.S_mo_304136.landscape (a s) s (Pi.single i t) = -(t * t) := by
        intro t
        unfold OMA.S_mo_304136.landscape
        rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
        · simp [hi']
        · intro j _ hj; simp [hj]
        · simp
        · intro j _ hj; simp [hj]
        · simp
      have h0 : OMA.S_mo_304136.landscape (a s) s 0 = 0 := by
        simp [OMA.S_mo_304136.landscape]
      have h2 := hc.eventually hs
      simp only [hv, h0] at h2
      obtain ⟨e, he, h3⟩ := Metric.eventually_nhds_iff.1 h2
      have h4 := h3 (y := e / 2) (by
        rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith)
      nlinarith [mul_pos (half_pos he) (half_pos he)]
    rw [Set.ncard_le_one]
    intro x hx y hy
    rw [key x hx, key y hy]
