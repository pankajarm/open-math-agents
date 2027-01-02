import OMAStatements.S_mo_270154_c2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open OMA.S_mo_270154_c2 Filter Topology Finset

private lemma sumBound (a d e : ℕ → ℝ) (A M : ℝ) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (ha : ∀ n, 0 ≤ a n ∧ a n ≤ A)
    (hd : ∀ n : ℕ, (n : ℝ) + 2 ≤ d n) (he : ∀ n : ℕ, (n : ℝ) + 2 ≤ e n)
    (h : ∀ n, |d n - e n| ≤ M) (N : ℕ) :
    topSum a d N ≤ topSum a e N + A*M := by
  let w (n : ℕ) := A*M / ((n : ℝ) + 1)
  have hdiff (n : ℕ) :
      a n / d n - a n / e n ≤ w n - w (n+1) := by
    have hd' : 0 < d n := lt_of_lt_of_le (by positivity) (hd n)
    have he' : 0 < e n := lt_of_lt_of_le (by positivity) (he n)
    calc
      _ = a n * (e n - d n) / (d n * e n) := by field_simp <;> ring
      _ ≤ A*M / (d n * e n) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact (mul_le_mul_of_nonneg_left
          (show e n - d n ≤ M by linarith [(abs_le.mp (h n)).1]) (ha n).1).trans
          (mul_le_mul_of_nonneg_right (ha n).2 hM)
      _ ≤ A*M / (((n : ℝ)+1)*(n+2)) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact mul_le_mul (by linarith [hd n]) (he n) (by positivity) hd'.le
      _ = _ := by unfold w; push_cast; field_simp <;> ring
  have hsum (s : Finset ℕ) : ∑ n ∈ s, (a n / d n - a n / e n) ≤ A*M := by
    obtain ⟨m, hm⟩ := s.exists_nat_subset_range
    calc
      _ ≤ ∑ n ∈ s, (w n - w (n+1)) := sum_le_sum fun n _ => hdiff n
      _ ≤ ∑ n ∈ range m, (w n - w (n+1)) := by
        apply sum_le_sum_of_subset_of_nonneg hm
        intro n _ _
        apply sub_nonneg.mpr
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by simp)
      _ = w 0 - w m := sum_range_sub' w m
      _ ≤ A*M := (sub_le_self _ (show 0 ≤ w m by unfold w; positivity)).trans (by simp [w])
  have hb : BddAbove {v | ∃ s : Finset ℕ, s.card ≤ N ∧ v = ∑ n ∈ s, a n / e n} := by
    refine ⟨(N : ℝ)*A, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    calc
      _ ≤ ∑ _n ∈ s, A :=
        sum_le_sum fun n _ => (div_le_self (ha n).1 (by linarith [he n, Nat.cast_nonneg (α := ℝ) n])).trans (ha n).2
      _ = (s.card : ℝ)*A := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hA
  apply csSup_le
  · exact ⟨0, ∅, by simp⟩
  · rintro _ ⟨s, hs, rfl⟩
    have hs' := hsum s
    rw [sum_sub_distrib] at hs'
    have htop : ∑ n ∈ s, a n / e n ≤ topSum a e N := le_csSup hb ⟨s, hs, rfl⟩
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_270154_c2.main := by
  intro a d e A M hA hM ha hd he h
  have hbound (N : ℕ) : |topSum a d N - topSum a e N| ≤ A*M := by
    have hp := sumBound a d e A M hA hM ha hd he h N
    have hm := sumBound a e d A M hA hM ha he hd
      (fun n => by rw [abs_sub_comm]; exact h n) N
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have ht : Tendsto (means a d - means a e) atTop (𝓝 0) := by
    have hg : Tendsto (fun N : ℕ => Real.log ((N : ℝ) + 1)) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one)
        tendsto_natCast_atTop_atTop)
    have hq := tendsto_bdd_div_atTop_nhds_zero
      (Eventually.of_forall fun n => (abs_le.mp (hbound n)).1)
      (Eventually.of_forall fun n => (abs_le.mp (hbound n)).2) hg
    simpa only [Pi.sub_def, means, div_sub_div_same] using hq
  refine ⟨hbound, ht, ?_⟩
  intro F hF
  exact sub_eq_zero.mp ((map_sub F _ _).symm.trans (hF _ ht))
