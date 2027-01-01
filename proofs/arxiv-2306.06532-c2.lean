import OMAStatements.S_arxiv_2306_06532_c2
import Mathlib

namespace W21_2306_06532

lemma hasDerivAt_sin_line (a b c d : ℝ) :
    HasDerivAt (fun s : ℝ => Real.sin ((a + s * b) - (c + s * d)))
      (Real.cos (a - c) * (b - d)) 0 := by
  have h : HasDerivAt (fun s : ℝ => (a + s * b) - (c + s * d)) (b - d) 0 := by
    have h1 := ((hasDerivAt_id (0:ℝ)).mul_const b).const_add a
    have h2 := ((hasDerivAt_id (0:ℝ)).mul_const d).const_add c
    have h3 := h1.fun_sub h2
    simp only [id, one_mul] at h3
    exact h3
  have := h.sin
  simpa using this

end W21_2306_06532

open OMA.S_arxiv_2306_06532_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2306_06532_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro ι _ K ω θ v i
    unfold kuramotoField lin
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have : HasDerivAt (fun s : ℝ => ∑ j : ι, K i j * Real.sin ((θ j + s * v j) - (θ i + s * v i)))
        (∑ j : ι, K i j * (Real.cos (θ j - θ i) * (v j - v i))) 0 :=
      HasDerivAt.fun_sum fun j _ => (W21_2306_06532.hasDerivAt_sin_line _ _ _ _).const_mul _
    simpa [mul_assoc] using this.const_add ω
  · intro M N _ _ A C ω ψ u li
    unfold multiplexField linMultiplex
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : HasDerivAt
        (fun s : ℝ => ∑ j : N, A li.2 j * Real.sin ((ψ (li.1, j) + s * u (li.1, j)) - (ψ li + s * u li)))
        (∑ j : N, A li.2 j * (Real.cos (ψ (li.1, j) - ψ li) * (u (li.1, j) - u li))) 0 :=
      HasDerivAt.fun_sum fun j _ => (W21_2306_06532.hasDerivAt_sin_line _ _ _ _).const_mul _
    have h2 : HasDerivAt
        (fun s : ℝ => ∑ k : M, C li.1 k * Real.sin ((ψ (k, li.2) + s * u (k, li.2)) - (ψ li + s * u li)))
        (∑ k : M, C li.1 k * (Real.cos (ψ (k, li.2) - ψ li) * (u (k, li.2) - u li))) 0 :=
      HasDerivAt.fun_sum fun k _ => (W21_2306_06532.hasDerivAt_sin_line _ _ _ _).const_mul _
    have h := (h1.const_add ω).fun_add h2
    simp only [mul_assoc] at h ⊢
    exact h
  · intro M N _ _ A C θ v φ w lam μ hv hw
    funext li
    obtain ⟨l, i⟩ := li
    have ev := congrFun hv i
    have ew := congrFun hw l
    simp only [lin, Pi.smul_apply, smul_eq_mul] at ev ew
    simp only [linMultiplex, Pi.smul_apply, smul_eq_mul]
    have e1 : ∀ j, (θ j + φ l) - (θ i + φ l) = θ j - θ i := fun j => by ring
    have e2 : ∀ k, (θ i + φ k) - (θ i + φ l) = φ k - φ l := fun k => by ring
    simp only [e1, e2]
    have s1 : ∑ j : N, A i j * Real.cos (θ j - θ i) * (w l * v j - w l * v i)
        = w l * ∑ j : N, A i j * Real.cos (θ j - θ i) * (v j - v i) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    have s2 : ∑ k : M, C l k * Real.cos (φ k - φ l) * (w k * v i - w l * v i)
        = v i * ∑ k : M, C l k * Real.cos (φ k - φ l) * (w k - w l) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [s1, s2, ev, ew]; ring
