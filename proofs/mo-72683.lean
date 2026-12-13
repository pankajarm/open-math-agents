import OMAStatements.S_mo_72683
import Mathlib
-- Credit: @pankajarm

namespace X198w6B

open OMA.S_mo_72683

theorem tele_down {n : ℕ} (X₀ : ℝ) (Δ : Fin n → ℝ) (f : ℝ → ℝ) (s : Finset (Fin n))
    (hs : ∀ i ∈ s, ∀ j, j < i → j ∈ s) :
    f (X₀ + ∑ i ∈ s, Δ i) - f X₀ =
      ∑ i ∈ s, (f (X₀ + (∑ j ∈ Finset.univ.filter (fun j => j < i), Δ j) + Δ i) -
        f (X₀ + ∑ j ∈ Finset.univ.filter (fun j => j < i), Δ j)) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have hsd : ∀ i ∈ s, ∀ j, j < i → j ∈ s := by
      intro i hi j hj
      have := hs i (Finset.mem_insert_of_mem hi) j hj
      rcases Finset.mem_insert.1 this with h | h
      · subst h; exact absurd (hj.trans (ha i hi)) (lt_irrefl _)
      · exact h
    have hnot : a ∉ s := fun h => lt_irrefl _ (ha a h)
    have hfilt : Finset.univ.filter (fun j => j < a) = s := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hj
        rcases Finset.mem_insert.1 (hs a (Finset.mem_insert_self a s) j hj) with h | h
        · subst h; exact absurd hj (lt_irrefl _)
        · exact h
      · exact ha j
    rw [Finset.sum_insert hnot, Finset.sum_insert hnot, ← ih hsd, hfilt]
    have : X₀ + (Δ a + ∑ x ∈ s, Δ x) = X₀ + ∑ x ∈ s, Δ x + Δ a := by ring
    rw [this]; ring

theorem left_eq {n : ℕ} (X₀ : ℝ) (t Δ : Fin n → ℝ) (ht : StrictMono t) (i : Fin n) :
    jumpPathLeft X₀ t Δ (t i) = X₀ + ∑ j ∈ Finset.univ.filter (fun j => j < i), Δ j := by
  unfold jumpPathLeft
  congr 2
  ext j
  simp [ht.lt_iff_lt]

theorem tele {n : ℕ} (X₀ : ℝ) (t Δ : Fin n → ℝ) (ht : StrictMono t) (f : ℝ → ℝ) (T : ℝ) :
    f (jumpPath X₀ t Δ T) - f X₀ =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => t i ≤ T),
        (f (jumpPathLeft X₀ t Δ (t i) + Δ i) - f (jumpPathLeft X₀ t Δ (t i))) := by
  unfold jumpPath
  rw [tele_down X₀ Δ f _ ?_]
  · apply Finset.sum_congr rfl
    intro i _
    rw [left_eq X₀ t Δ ht i]
  · intro i hi j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact (ht hj).le.trans hi

end X198w6B

open OMA.S_mo_72683 in
theorem OMA.solution : type_of% @OMA.S_mo_72683.main := by
  intro n X₀ t Δ ht
  have h2 : ∀ (f f' : ℝ → ℝ) (T : ℝ),
        f (jumpPath X₀ t Δ T) - f X₀ =
          (∑ i ∈ Finset.univ.filter (fun i : Fin n => t i ≤ T),
            f' (jumpPathLeft X₀ t Δ (t i)) * Δ i) +
          jumpMeasureInt t Δ T
            (fun s x => f (jumpPathLeft X₀ t Δ s + x) - f (jumpPathLeft X₀ t Δ s) -
              x * f' (jumpPathLeft X₀ t Δ s)) := by
    intro f f' T
    rw [X198w6B.tele X₀ t Δ ht f T]
    unfold jumpMeasureInt
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  refine ⟨?_, h2, fun T => ⟨?_, ?_⟩⟩
  · intro k
    unfold jumpPath jumpPathLeft
    rw [add_assoc]
    congr 1
    rw [Finset.sum_filter, Finset.sum_filter]
    have : ∀ i : Fin n, (if t i ≤ t k then Δ i else 0) =
        (if t i < t k then Δ i else 0) + (if i = k then Δ i else 0) := by
      intro i
      by_cases hik : i = k
      · subst hik; simp
      · have : t i ≠ t k := fun h => hik (ht.injective h)
        rcases lt_or_gt_of_ne this with h | h
        · simp [h, h.le, hik]
        · simp [h.not_ge, h.not_gt, hik]
    rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  · rw [X198w6B.tele X₀ t Δ ht Real.exp T]
    unfold jumpMeasureInt
    apply Finset.sum_congr rfl
    intro i _
    simp only []; rw [Real.exp_add]; ring
  · rw [h2 Real.exp Real.exp T]
    congr 1
    unfold jumpMeasureInt
    apply Finset.sum_congr rfl
    intro i _
    simp only []; rw [Real.exp_add]; ring
