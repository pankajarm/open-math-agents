import OMAStatements.S_mo_319911
import Mathlib

-- Credit: @pankajarm

open Filter Topology

theorem OMA.sq_summable_of_summable_norm (c : ℤ → ℂ) (h : Summable (fun n : ℤ => ‖c n‖)) :
    Summable (fun n : ℤ => ‖c n‖ ^ 2) := by
  apply Summable.of_norm_bounded_eventually h
  have ht := h.tendsto_cofinite_zero
  have hev : ∀ᶠ n in cofinite, ‖c n‖ ≤ 1 :=
    (ht.eventually (Iic_mem_nhds (by norm_num : (0:ℝ) < 1)))
  filter_upwards [hev] with n hn
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), sq]
  exact mul_le_of_le_one_right (norm_nonneg _) hn

theorem OMA.fourier_unif_aux (T : ℝ) [Fact (0 < T)] (f : C(AddCircle T, ℂ))
    (h : Summable (fun n : ℤ => ‖fourierCoeff f n‖)) :
    Summable (fun n : ℤ => ‖fourierCoeff f n‖ ^ 2) ∧
      TendstoUniformly
        (fun s : Finset ℤ => fun x : AddCircle T => ∑ n ∈ s, fourierCoeff f n • fourier n x)
        f Filter.atTop := by
  refine ⟨OMA.sq_summable_of_summable_norm _ h, ?_⟩
  have hs : HasSum (fun i => fourierCoeff f i • fourier i) f :=
    hasSum_fourier_series_of_summable (Summable.of_norm h)
  have ht : TendstoUniformly
      (fun s : Finset ℤ => fun a => (∑ i ∈ s, fourierCoeff f i • fourier i) a) f atTop :=
    ContinuousMap.tendsto_iff_tendstoUniformly.mp hs
  have heq : (fun s : Finset ℤ => fun a => (∑ i ∈ s, fourierCoeff f i • fourier i) a) =
      (fun s : Finset ℤ => fun x : AddCircle T => ∑ n ∈ s, fourierCoeff f n • fourier n x) := by
    funext s x
    simp [ContinuousMap.coe_sum, Finset.sum_apply]
  rw [← heq]
  exact ht

theorem OMA.solution : type_of% @OMA.S_mo_319911.main :=
  fun T _ f h => OMA.fourier_unif_aux T f h
