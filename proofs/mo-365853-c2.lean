import OMAStatements.S_mo_365853_c2
import Mathlib

namespace MO365853C2

open MeasureTheory OMA.S_mo_365853_c2

lemma lo_nonneg {r : ℕ} (w : Fin r → ℝ) (hw : ∀ j, 0 ≤ w j) (j : Fin r) : 0 ≤ lo w j :=
  Finset.sum_nonneg (fun k _ => hw k)

lemma lo_step {r : ℕ} (w : Fin r → ℝ) (hw : ∀ j, 0 ≤ w j) (j j' : Fin r) (h : j < j') :
    lo w j + w j ≤ lo w j' := by
  unfold lo
  have hsub : insert j (Finset.univ.filter (· < j)) ⊆ Finset.univ.filter (· < j') := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    rcases hk with rfl | hk
    · exact h
    · exact lt_trans hk h
  have hnot : j ∉ Finset.univ.filter (· < j) := by simp
  calc (∑ k ∈ Finset.univ.filter (· < j), w k) + w j
      = ∑ k ∈ insert j (Finset.univ.filter (· < j)), w k := by
        rw [Finset.sum_insert hnot, add_comm]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hw k)

lemma lo_top {r : ℕ} (w : Fin r → ℝ) (hw : ∀ j, 0 ≤ w j) (j : Fin r) :
    lo w j + w j ≤ ∑ k, w k := by
  unfold lo
  have hnot : j ∉ Finset.univ.filter (· < j) := by simp
  calc (∑ k ∈ Finset.univ.filter (· < j), w k) + w j
      = ∑ k ∈ insert j (Finset.univ.filter (· < j)), w k := by
        rw [Finset.sum_insert hnot, add_comm]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => hw k)

lemma sub {r : ℕ} (w : Fin r → ℝ) (M : ℝ) (hw : ∀ j, 0 ≤ w j) (hM : ∑ j, w j ≤ M) (j : Fin r) :
    A w j ⊆ Set.Ico 0 M := by
  intro u hu
  simp only [A, Set.mem_Ico] at hu ⊢
  have := lo_nonneg w hw j
  have := lo_top w hw j
  constructor <;> linarith [hu.1, hu.2]

lemma disj {r : ℕ} (w : Fin r → ℝ) (hw : ∀ j, 0 ≤ w j) (j j' : Fin r) (h : j ≠ j') :
    Disjoint (A w j) (A w j') := by
  rw [Set.disjoint_left]
  intro u hu hu'
  simp only [A, Set.mem_Ico] at hu hu'
  rcases lt_or_gt_of_ne h with hlt | hlt
  · have := lo_step w hw j j' hlt; linarith [hu.2, hu'.1]
  · have := lo_step w hw j' j hlt; linarith [hu'.2, hu.1]

lemma vol {r : ℕ} (w : Fin r → ℝ) (j : Fin r) : volume (A w j) = ENNReal.ofReal (w j) := by
  simp [A, Real.volume_Ico]

lemma integral_eq {r : ℕ} (w : Fin r → ℝ) (M : ℝ) (hw : ∀ j, 0 ≤ w j) (hM : ∑ j, w j ≤ M)
    (g : Fin r → ℝ) :
    ∫ u in Set.Ico 0 M, (∑ j, (A w j).indicator (fun _ => g j) u) = ∑ j, w j * g j := by
  have hfin : IsFiniteMeasure (volume.restrict (Set.Ico (0 : ℝ) M)) :=
    isFiniteMeasure_restrict.mpr measure_Ico_lt_top.ne
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [integral_indicator (show MeasurableSet (A w j) from measurableSet_Ico), Measure.restrict_restrict (show MeasurableSet (A w j) from measurableSet_Ico),
      Set.inter_eq_left.mpr (sub w M hw hM j), setIntegral_const, smul_eq_mul]
    simp [Measure.real, vol, ENNReal.toReal_ofReal (hw j)]
  · intro j _
    exact (integrable_const (g j)).indicator (show MeasurableSet (A w j) from measurableSet_Ico)

end MO365853C2

theorem OMA.solution : type_of% @OMA.S_mo_365853_c2.main := by
  intro r w M hw hM
  exact ⟨MO365853C2.sub w M hw hM, MO365853C2.disj w hw, MO365853C2.vol w,
    MO365853C2.integral_eq w M hw hM⟩
