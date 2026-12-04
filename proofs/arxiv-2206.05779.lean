import OMAStatements.S_arxiv_2206_05779
import Mathlib

namespace OMA.W256.Orc

open OMA.S_arxiv_2206_05779 in
theorem error_pos (n : ℕ) : 0 < error n := by
  unfold error; positivity

open OMA.S_arxiv_2206_05779 in
theorem exists_oracle {k : ℕ} (x : Fin k → ℝ) : ∃ o, IsOracle x o := by
  refine ⟨fun j i => (⌊x i * 2 ^ j⌋, j), fun j => ?_⟩
  rw [dist_pi_lt_iff (error_pos j)]
  intro i
  simp only [value, dyadValue, error]
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  have hf1 := Int.floor_le (x i * 2 ^ j)
  have hf2 := Int.lt_floor_add_one (x i * 2 ^ j)
  set F : ℝ := (⌊x i * 2 ^ j⌋ : ℝ)
  have e : F / 2 ^ j - x i = -((x i * 2 ^ j - F) / 2 ^ j) := by field_simp; ring
  have h3 : (x i * 2 ^ j - F) / 2 ^ j < 1 / 2 ^ j := div_lt_div_of_pos_right (by linarith) h2
  have h4 : 0 ≤ (x i * 2 ^ j - F) / 2 ^ j := div_nonneg (by linarith) h2.le
  rw [Real.dist_eq, e, abs_neg, abs_of_nonneg h4, one_div_pow]
  exact h3

end OMA.W256.Orc

open OMA.S_arxiv_2206_05779 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2206_05779.main := by
  intro k S f run hfinite hcorrect
  rw [continuous_iff_continuousAt]
  intro x0
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 : ℝ) / 2 < 1)
  have hn' : 2 * error n < ε := by unfold error; linarith
  obtain ⟨o0, ho0⟩ := OMA.W256.Orc.exists_oracle x0.val
  obtain ⟨q, hq, hqd⟩ := hcorrect x0 o0 ho0 n
  obtain ⟨N, hN⟩ := hfinite n o0 q hq
  have ev : ∀ᶠ y in nhds x0.val, ∀ j ∈ Finset.range N, dist (value (o0 j)) y < error j :=
    (Filter.eventually_all_finset _).2 (fun j _ =>
      ((continuous_const.dist continuous_id).tendsto x0.val).eventually_lt_const (ho0 j))
  have ev' := (continuous_subtype_val.tendsto x0).eventually ev
  filter_upwards [ev'] with x hx
  obtain ⟨ox, hox⟩ := OMA.W256.Orc.exists_oracle x.val
  let other : ℕ → Fin k → Dyad := fun j => if j < N then o0 j else ox j
  have hother : IsOracle x.val other := by
    intro j
    by_cases hj : j < N
    · simp only [other, if_pos hj]
      exact hx j (Finset.mem_range.2 hj)
    · simp only [other, if_neg hj]
      exact hox j
  have h1 := hN other (fun j hj => if_pos hj)
  obtain ⟨q', hq', hqd'⟩ := hcorrect x other hother n
  rw [h1, Option.some_inj] at hq'
  subst hq'
  calc dist (f x) (f x0) ≤ dist (f x) (value q) + dist (value q) (f x0) := dist_triangle _ _ _
    _ < error n + error n := by rw [dist_comm] at hqd'; exact add_lt_add hqd' hqd
    _ < ε := by linarith
