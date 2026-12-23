import OMAStatements.S_mo_209849
import Mathlib
-- Credit: @pankajarm

namespace OMA.P_mo_209849

open MeasureTheory OMA.S_mo_209849

/-- Integrals against the uniform law on a finite type are averages. -/
lemma unif_integral {Ω : Type} [Fintype Ω] [Nonempty Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (f : Ω → ℝ) :
    ∫ x, f x ∂(PMF.uniformOfFintype Ω).toMeasure = (∑ x, f x) / Fintype.card Ω := by
  rw [PMF.integral_eq_sum]
  simp [PMF.uniformOfFintype_apply, Finset.mul_sum, div_eq_inv_mul]

/-- The coordinates of the counterexample: coordinate `i` is `L` or `-L` on the two
atoms above `i` and zero elsewhere. -/
def coord (n : ℕ) (L : ℝ) (i : Fin (n + 1)) (ω : Fin (n + 1) × Bool) : ℝ :=
  if ω.1 = i then (if ω.2 then L else -L) else 0

lemma coord_le (n : ℕ) (L : ℝ) (hL : 0 ≤ L) (i : Fin (n + 1)) (ω : Fin (n + 1) × Bool) :
    coord n L i ω ≤ L := by
  unfold coord; split_ifs <;> linarith

lemma coord_false_le (n : ℕ) (L : ℝ) (hL : 0 ≤ L) (i j : Fin (n + 1)) :
    coord n L i (j, false) ≤ 0 := by
  unfold coord; split_ifs <;> simp_all

lemma max_true (n : ℕ) (L : ℝ) (hL : 0 ≤ L) (j : Fin (n + 1)) :
    familyMax (coord n L) (j, true) = L := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ (fun i _ => coord_le n L hL i _)
  · refine le_trans ?_ (Finset.le_sup' (fun i => coord n L i (j, true)) (Finset.mem_univ j))
    simp [coord]

lemma max_false (n : ℕ) (hn : 1 ≤ n) (L : ℝ) (hL : 0 ≤ L) (j : Fin (n + 1)) :
    familyMax (coord n L) (j, false) = 0 := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ (fun i _ => coord_false_le n L hL i j)
  · let k : Fin (n + 1) := ⟨if j.val = 0 then 1 else 0, by split_ifs <;> omega⟩
    have hk : j ≠ k := by
      intro h
      have := congrArg Fin.val h
      simp only [k] at this
      split_ifs at this <;> omega
    refine le_trans ?_ (Finset.le_sup' (fun i => coord n L i (j, false)) (Finset.mem_univ k))
    simp [coord, hk]

lemma construction (p : ℝ) (hp : 0 < p) (K : ℝ) (hK : 0 < K) (t : ℝ) (ht : 0 ≤ t) :
    ∃ (n : ℕ) (Ω : Type) (m : MeasurableSpace Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (X : Fin (n + 1) → Ω → ℝ),
      (∀ i, MomentBounded p K μ (X i)) ∧ μ (deviationEvent μ X t) = 1 := by
  set L : ℝ := 2 * t + 2 with hLdef
  have hL : 0 < L := by linarith
  set n : ℕ := ⌈L ^ p / K⌉₊ + 1 with hndef
  have hn1 : 1 ≤ n := by omega
  have hnK : L ^ p / K ≤ (n : ℝ) + 1 := by
    have := Nat.le_ceil (L ^ p / K)
    rw [hndef]; push_cast; linarith
  have hcard : (Fintype.card (Fin (n + 1) × Bool) : ℝ) = 2 * ((n : ℝ) + 1) := by
    simp [Fintype.card_prod]; ring
  refine ⟨n, Fin (n + 1) × Bool, inferInstance,
    (PMF.uniformOfFintype (Fin (n + 1) × Bool)).toMeasure, inferInstance, coord n L, ?_, ?_⟩
  · intro i
    have hmeas : Measurable (coord n L i) := measurable_of_countable _
    refine ⟨hmeas, ?_, ?_, ?_⟩
    · refine MemLp.of_bound hmeas.aestronglyMeasurable L (ae_of_all _ (fun ω => ?_))
      rw [Real.norm_eq_abs]
      unfold coord; split_ifs <;> simp [abs_of_pos hL, hL.le]
    · rw [unif_integral, Fintype.sum_prod_type]
      simp [coord]
    · rw [unif_integral, Fintype.sum_prod_type, hcard]
      have hsum : ∀ j : Fin (n + 1), ∑ b : Bool, |coord n L i (j, b)| ^ p =
          if j = i then 2 * L ^ p else 0 := by
        intro j
        by_cases h : j = i
        · simp [coord, h, abs_of_pos hL]; ring
        · simp [coord, h, Real.zero_rpow hp.ne']
      simp_rw [hsum]
      rw [Finset.sum_ite_eq' Finset.univ i (fun _ => 2 * L ^ p)]
      simp only [Finset.mem_univ, if_true]
      have hpos : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
      rw [div_le_iff₀ hpos]
      rw [div_le_iff₀ hK] at hnK
      nlinarith
  · have hE : ∫ x, familyMax (coord n L) x
        ∂(PMF.uniformOfFintype (Fin (n + 1) × Bool)).toMeasure = L / 2 := by
      rw [unif_integral, Fintype.sum_prod_type, hcard]
      simp only [Fintype.sum_bool, max_true n L hL.le, max_false n hn1 L hL.le]
      simp
      field_simp
    have hset : deviationEvent (PMF.uniformOfFintype (Fin (n + 1) × Bool)).toMeasure
        (coord n L) t = Set.univ := by
      ext ⟨j, b⟩
      simp only [deviationEvent, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      rw [hE]
      cases b
      · rw [max_false n hn1 L hL.le, abs_of_nonpos (by linarith)]; linarith
      · rw [max_true n L hL.le, abs_of_nonneg (by linarith)]; linarith
    rw [hset, measure_univ]

theorem sol : type_of% @OMA.S_mo_209849.main := by
  refine ⟨construction, ?_⟩
  intro p hp K hK C α hα h
  set t : ℝ := (|C| + 1) ^ α⁻¹ with htdef
  have hC1 : 0 < |C| + 1 := by positivity
  have ht : 0 < t := Real.rpow_pos_of_pos hC1 _
  have htα : t ^ (-α) = (|C| + 1)⁻¹ := by
    rw [Real.rpow_neg ht.le, htdef, Real.rpow_inv_rpow hC1.le hα.ne']
  obtain ⟨n, Ω, m, μ, hμ, X, hX, hev⟩ := construction p hp K hK t ht.le
  have key := h n Ω m μ hμ X hX t ht
  rw [hev, ENNReal.toReal_one] at key
  have h1 : (1 : ℝ) ≤ C * t ^ (-α) := le_trans key (min_le_left _ _)
  rw [htα, ← div_eq_mul_inv, le_div_iff₀ hC1] at h1
  have := le_abs_self C
  linarith

end OMA.P_mo_209849

theorem OMA.solution : type_of% @OMA.S_mo_209849.main := OMA.P_mo_209849.sol
