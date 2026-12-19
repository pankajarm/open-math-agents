import OMAStatements.S_mo_209849
import Mathlib
-- Credit: @pankajarm

open MeasureTheory ProbabilityTheory

lemma unif_integral (N : ℕ) [NeZero N] (f : Fin N → ℝ) :
    ∫ x, f x ∂(PMF.uniformOfFintype (Fin N)).toMeasure = (∑ x, f x) / N := by
  rw [PMF.integral_eq_sum]
  simp [PMF.uniformOfFintype_apply, Finset.mul_sum, div_eq_inv_mul]

lemma sum_lt_ite (n : ℕ) (L : ℝ) :
    ∑ x : Fin (2 * n), (if (x : ℕ) < n then L else 0) = n * L := by
  rw [Fin.sum_univ_eq_sum_range (fun k => if k < n then L else 0), two_mul,
    Finset.sum_range_add]
  have h1 : ∑ x ∈ Finset.range n, (if x < n then L else 0) = ∑ x ∈ Finset.range n, L :=
    Finset.sum_congr rfl (fun x hx => by simp [Finset.mem_range.mp hx])
  have h2 : ∑ x ∈ Finset.range n, (if n + x < n then L else 0) = 0 :=
    Finset.sum_eq_zero (fun x _ => by simp)
  rw [h1, h2]; simp

lemma sum_eq_ite (n : ℕ) (i : Fin n) (c : ℝ) :
    ∑ x : Fin (2 * n), (if (x : ℕ) = (i : ℕ) then c else 0) = c := by
  rw [Fin.sum_univ_eq_sum_range (fun k => if k = (i : ℕ) then c else 0)]
  rw [Finset.sum_ite_eq']
  have : (i : ℕ) ∈ Finset.range (2 * n) := by simp; omega
  simp [this]

theorem sol_209849 : ∀ t : ℝ, 0 ≤ t →
    ∃ (n : ℕ) (_ : NeZero n) (Ω : Type) (m : MeasurableSpace Ω)
      (μ : Measure Ω) (_ : IsProbabilityMeasure μ) (X : Fin n → Ω → ℝ),
      (∀ i, Measurable (X i) ∧ MemLp (X i) 2 μ ∧ variance (X i) μ ≤ 1) ∧
      (let M := fun ω => Finset.univ.sup' Finset.univ_nonempty (fun i => X i ω)
       μ {ω | t < |M ω - ∫ x, M x ∂μ|} = 1) := by
  intro t ht
  set L : ℝ := 2 * t + 2 with hL
  have hL0 : 0 ≤ L := by linarith
  set n : ℕ := ⌈L ^ 2⌉₊ + 1 with hn
  have hnpos : 0 < n := by omega
  have : NeZero n := ⟨by omega⟩
  have : NeZero (2 * n) := ⟨by omega⟩
  have hLn : L ^ 2 ≤ n := by
    have := Nat.le_ceil (L ^ 2)
    rw [hn]; push_cast; linarith
  refine ⟨n, inferInstance, Fin (2 * n), inferInstance,
    (PMF.uniformOfFintype (Fin (2 * n))).toMeasure, inferInstance,
    fun i ω => if (ω : ℕ) = (i : ℕ) then L else 0, ?_, ?_⟩
  · intro i
    refine ⟨measurable_of_finite _, MemLp.of_discrete, ?_⟩
    refine le_trans (variance_le_expectation_sq (measurable_of_finite _).aestronglyMeasurable) ?_
    simp only [Pi.pow_apply]
    rw [unif_integral]
    have : ∀ x : Fin (2 * n), (if (x : ℕ) = (i : ℕ) then L else 0) ^ 2 =
        (if (x : ℕ) = (i : ℕ) then L ^ 2 else 0) := fun x => by split_ifs <;> simp
    simp_rw [this]
    rw [sum_eq_ite, div_le_one (by positivity)]
    push_cast; linarith
  · intro M
    have hM : ∀ ω : Fin (2 * n), M ω = if (ω : ℕ) < n then L else 0 := by
      intro ω
      apply le_antisymm
      · apply Finset.sup'_le
        intro i _
        have hi := i.isLt
        split_ifs with h1 <;> dsimp only <;> split_ifs with h2 <;> first | exact le_rfl | exact hL0 | omega
      · split_ifs with h
        · exact le_trans (by simp) (Finset.le_sup' (fun i : Fin n => if (ω : ℕ) = (i : ℕ) then L else 0)
            (Finset.mem_univ (⟨ω, h⟩ : Fin n)))
        · refine le_trans ?_ (Finset.le_sup' (fun i : Fin n => if (ω : ℕ) = (i : ℕ) then L else 0)
            (Finset.mem_univ (⟨0, hnpos⟩ : Fin n)))
          split_ifs <;> simp [hL0]
    have hE : ∫ x, M x ∂(PMF.uniformOfFintype (Fin (2 * n))).toMeasure = L / 2 := by
      rw [unif_integral]
      simp_rw [hM]
      rw [sum_lt_ite]
      have : (n : ℝ) ≠ 0 := by exact_mod_cast hnpos.ne'
      push_cast; field_simp
    have : {ω | t < |M ω - ∫ x, M x ∂(PMF.uniformOfFintype (Fin (2 * n))).toMeasure|} = Set.univ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      rw [hE, hM]
      split_ifs
      · rw [abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonpos (by linarith)]; linarith
    rw [this, measure_univ]

theorem OMA.solution : type_of% @OMA.S_mo_209849.main := sol_209849
