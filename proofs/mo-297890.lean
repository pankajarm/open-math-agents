import OMAStatements.S_mo_297890
import Mathlib
-- Credit: @pankajarm

open Filter Topology

namespace OMA.S_mo_297890

lemma cost_top_of (ε a : ℝ) (h : 1 + ε < |a|) : cost ε a = ⊤ := by
  unfold cost path; rw [if_neg]; simp only [mul_one]; linarith

lemma cost_fin_of (ε a : ℝ) (h : |a| ≤ 1 + ε) : cost ε a = ((a^2 : ℝ) : WithTop ℝ) := by
  unfold cost path; rw [if_pos]; simpa using h

lemma eventually_top (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0)) (a : ℝ) (ha : 1 < |a|)
    (u : ℕ → ℝ) (hu : Tendsto u atTop (𝓝 a)) : ∀ᶠ n in atTop, cost (e n) (u n) = ⊤ := by
  have h1 : Tendsto (fun n => |u n| - (1 + e n)) atTop (𝓝 (|a| - (1 + 0))) :=
    (hu.abs).sub (tendsto_const_nhds.add he)
  have h2 : ∀ᶠ n in atTop, 0 < |u n| - (1 + e n) :=
    h1.eventually (lt_mem_nhds (by linarith))
  filter_upwards [h2] with n hn
  exact cost_top_of _ _ (by linarith)

theorem solution_aux : type_of% @main := by
  refine ⟨fun a t => ?_, ?_⟩
  · unfold path; simpa using (hasDerivAt_id t).const_mul a
  intro e hpos he a
  by_cases ha : |a| ≤ 1
  · have hc0 : cost 0 a = ((a^2 : ℝ) : WithTop ℝ) := cost_fin_of 0 a (by simpa using ha)
    refine ⟨fun u hu c hc => ?_, ⟨fun _ => a, tendsto_const_nhds, ?_⟩⟩
    · rw [hc0] at hc
      have hc' : c < a^2 := WithTop.coe_lt_coe.mp hc
      have h1 : Tendsto (fun n => (u n)^2) atTop (𝓝 (a^2)) := hu.pow 2
      filter_upwards [h1.eventually (lt_mem_nhds hc')] with n hn
      by_cases hn2 : |u n| ≤ 1 + e n
      · rw [cost_fin_of _ _ hn2]; exact WithTop.coe_lt_coe.mpr hn
      · rw [cost_top_of _ _ (lt_of_not_ge hn2)]; exact WithTop.coe_lt_top c
    · refine Eventually.of_forall fun n => ?_
      rw [hc0, cost_fin_of _ _ (by linarith [hpos n])]
  · have ha' : 1 < |a| := lt_of_not_ge ha
    have hc0 : cost 0 a = ⊤ := cost_top_of 0 a (by simpa using ha')
    refine ⟨fun u hu c _ => ?_, ⟨fun _ => a, tendsto_const_nhds, ?_⟩⟩
    · filter_upwards [eventually_top e he a ha' u hu] with n hn
      rw [hn]; exact WithTop.coe_lt_top c
    · filter_upwards [eventually_top e he a ha' _ tendsto_const_nhds] with n hn
      rw [hn, hc0]

end OMA.S_mo_297890

theorem OMA.solution : type_of% @OMA.S_mo_297890.main := OMA.S_mo_297890.solution_aux
