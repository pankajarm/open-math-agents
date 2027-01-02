import OMAStatements.S_mo_397000_c2
import Mathlib

namespace W397000

open MeasureTheory Metric OMA.S_mo_397000_c2

variable {X : Type} [MetricSpace X]

/-- A finite `ε`-separated set. -/
def Sep (ε : ℝ) (S : Finset X) : Prop := ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ε ≤ dist a b

/-- The `ε/2`-balls around an `ε`-separated set are disjoint, so their number is bounded. -/
lemma card_mul_le [MeasurableSpace X] [BorelSpace X] (μ : Measure X) {ε m : ℝ}
    (hm : ∀ x : X, ENNReal.ofReal m ≤ μ (ball x (ε / 2))) {S : Finset X} (hS : Sep ε S) :
    (S.card : ENNReal) * ENNReal.ofReal m ≤ μ Set.univ := by
  calc (S.card : ENNReal) * ENNReal.ofReal m = ∑ _s ∈ S, ENNReal.ofReal m := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ s ∈ S, μ (ball s (ε / 2)) := Finset.sum_le_sum fun s _ => hm s
    _ = μ (⋃ s ∈ S, ball s (ε / 2)) := by
          rw [measure_biUnion_finset]
          · intro a ha b hb hab
            exact ball_disjoint_ball (by linarith [hS a ha b hb hab])
          · intro s _
            exact measurableSet_ball
    _ ≤ μ Set.univ := measure_mono (Set.subset_univ _)

/-- If separated sets have bounded size, some separated set is an `ε`-net. -/
lemma exists_net (ε : ℝ) (hε : 0 < ε) (B : ℕ) (hB : ∀ S : Finset X, Sep ε S → S.card ≤ B) :
    ∃ S : Finset X, Sep ε S ∧ ∀ y : X, ∃ s ∈ S, dist y s < ε := by
  classical
  by_contra h
  push_neg at h
  have key : ∀ n : ℕ, ∃ S : Finset X, Sep ε S ∧ S.card = n := by
    intro n
    induction n with
    | zero => exact ⟨∅, fun a ha => by simp at ha, rfl⟩
    | succ n ih =>
      obtain ⟨S, hS, hc⟩ := ih
      obtain ⟨y, hy⟩ := h S hS
      have hyS : y ∉ S := by
        intro hyS
        have := hy y hyS
        rw [dist_self] at this
        linarith
      refine ⟨insert y S, ?_, by rw [Finset.card_insert_of_notMem hyS, hc]⟩
      intro a ha b hb hab
      rw [Finset.mem_insert] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact absurd rfl hab
      · exact hy b hb
      · rw [dist_comm]
        exact hy a ha
      · exact hS a ha b hb hab
  obtain ⟨S, hS, hc⟩ := key (B + 1)
  have := hB S hS
  omega

/-- An `ε`-net with `k` points bounds the covering number by `k`. -/
lemma cover_le (ε : ℝ) [Nonempty X] (S : Finset X) (hS : ∀ y : X, ∃ s ∈ S, dist y s < ε) :
    openCoveringNumber X ε ≤ S.card := by
  have hpos : 0 < S.card := by
    obtain ⟨s, hs, _⟩ := hS (Classical.arbitrary X)
    exact Finset.card_pos.mpr ⟨s, hs⟩
  unfold openCoveringNumber
  refine (iInf_le _ S.card).trans ((iInf_le _ hpos).trans (iInf_le _ ?_))
  refine ⟨fun i => (S.equivFin.symm i : X), fun y => ?_⟩
  obtain ⟨s, hs, hd⟩ := hS y
  exact ⟨S.equivFin ⟨s, hs⟩, by simp [mem_ball, hd]⟩

lemma part1 [Nonempty X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) (ε : ℝ)
    (hε : 0 < ε) (m : ℝ) (hm0 : 0 < m) (hm : ∀ x : X, ENNReal.ofReal m ≤ μ (ball x (ε / 2))) :
    openCoveringNumber X ε ≤ μ Set.univ / ENNReal.ofReal m := by
  by_cases htop : μ Set.univ = ⊤
  · rw [htop, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]
    exact le_top
  have hm' : ENNReal.ofReal m ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact hm0
  have hdiv : ∀ S : Finset X, Sep ε S → (S.card : ENNReal) ≤ μ Set.univ / ENNReal.ofReal m :=
    fun S hS => (ENNReal.le_div_iff_mul_le (Or.inl hm') (Or.inl ENNReal.ofReal_ne_top)).mpr
      (card_mul_le μ hm hS)
  have hfin : μ Set.univ / ENNReal.ofReal m ≠ ⊤ := ENNReal.div_ne_top htop hm'
  obtain ⟨S, hS, hnet⟩ := exists_net ε hε ⌊(μ Set.univ / ENNReal.ofReal m).toReal⌋₊ (by
    intro S hS
    apply Nat.le_floor
    have := ENNReal.toReal_mono hfin (hdiv S hS)
    simpa using this)
  exact (cover_le ε S hnet).trans (hdiv S hS)

lemma part2 [MeasurableSpace X] [BorelSpace X] (μ : Measure X) (ε : ℝ) (M : ENNReal)
    (hM : ∀ x : X, μ (ball x ε) ≤ M) : μ Set.univ / M ≤ openCoveringNumber X ε := by
  unfold openCoveringNumber
  refine le_iInf fun n => le_iInf fun _ => le_iInf fun hx => ?_
  obtain ⟨x, hx⟩ := hx
  apply ENNReal.div_le_of_le_mul
  calc μ Set.univ ≤ μ (⋃ i, ball (x i) ε) := measure_mono (fun y _ => by
          obtain ⟨i, hi⟩ := hx y
          exact Set.mem_iUnion.mpr ⟨i, hi⟩)
    _ ≤ ∑ i, μ (ball (x i) ε) := measure_iUnion_fintype_le μ _
    _ ≤ ∑ _i : Fin n, M := Finset.sum_le_sum fun i _ => hM (x i)
    _ = n * M := by simp

lemma inv_eq₁ (r c ε : ℝ) (hc : 0 < c) (hε : 0 < ε) :
    (c * (ε / 2) ^ r)⁻¹ = 2 ^ r / c * ε ^ (-r) := by
  have h1 : 0 < ε ^ r := Real.rpow_pos_of_pos hε r
  have h2 : 0 < (2 : ℝ) ^ r := Real.rpow_pos_of_pos two_pos r
  rw [Real.div_rpow hε.le zero_le_two, Real.rpow_neg hε.le]
  field_simp

lemma inv_eq₂ (r c ε : ℝ) (hε : 0 < ε) : (c * ε ^ r)⁻¹ = ε ^ (-r) / c := by
  rw [Real.rpow_neg hε.le, mul_inv, div_eq_mul_inv, mul_comm]

end W397000

open MeasureTheory Metric in
theorem OMA.solution : type_of% @OMA.S_mo_397000_c2.main := by
  refine ⟨fun X _ _ _ _ μ ε hε => ⟨fun m hm0 hm => W397000.part1 μ ε hε m hm0 hm,
    fun M hM => W397000.part2 μ ε M hM⟩, ?_⟩
  intro X _ _ _ _ r c₁ c₂ hc₁ hc₂ hA ε hε hε1
  have he1 : 0 < c₁ * (ε / 2) ^ r := mul_pos hc₁ (Real.rpow_pos_of_pos (by linarith) r)
  have he2 : 0 < c₂ * ε ^ r := mul_pos hc₂ (Real.rpow_pos_of_pos hε r)
  constructor
  · have h := W397000.part2 (μH[r] : Measure X) ε (ENNReal.ofReal (c₂ * ε ^ r))
      (fun x => (hA x ε hε hε1).2)
    rwa [div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos he2, W397000.inv_eq₂ r c₂ ε hε] at h
  · have h := W397000.part1 (μH[r] : Measure X) ε hε (c₁ * (ε / 2) ^ r) he1
      (fun x => (hA x (ε / 2) (by linarith) (by linarith)).1)
    rwa [div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos he1, W397000.inv_eq₁ r c₁ ε hc₁ hε] at h
