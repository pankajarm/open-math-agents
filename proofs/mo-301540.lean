import OMAStatements.S_mo_301540
import Mathlib

open MeasureTheory ProbabilityTheory

lemma P304_one (ν : Measure ℝ) [IsProbabilityMeasure ν] (n : ℕ) (i : Fin n) (g : ℝ → ℝ)
    (hg : Integrable g ν) :
    Integrable (fun x : Fin n → ℝ => g (x i)) (Measure.pi fun _ => ν) ∧
    ∫ x, g (x i) ∂(Measure.pi fun _ : Fin n => ν) = ∫ t, g t ∂ν := by
  classical
  let G : Fin n → ℝ → ℝ := fun k => if k = i then g else fun _ => 1
  have hG : ∀ x : Fin n → ℝ, ∏ k, G k (x k) = g (x i) := by
    intro x
    rw [Finset.prod_eq_single i]
    · simp [G]
    · intro b _ hb; simp [G, hb]
    · simp
  have hint : ∀ k, Integrable (G k) ν := by
    intro k; by_cases hk : k = i
    · simp [G, hk, hg]
    · simp [G, hk]
  constructor
  · have := Integrable.fintype_prod (μ := fun _ => ν) hint
    simpa [hG] using this
  · have := integral_fintype_prod_eq_prod (μ := fun _ => ν) G
    simp only [hG] at this
    rw [this, Finset.prod_eq_single i]
    · simp [G]
    · intro b _ hb; simp [G, hb]
    · simp

lemma P304_two (ν : Measure ℝ) [IsProbabilityMeasure ν] (n : ℕ) (i j : Fin n) (hij : i ≠ j)
    (g h : ℝ → ℝ) (hg : Integrable g ν) (hh : Integrable h ν) :
    Integrable (fun x : Fin n → ℝ => g (x i) * h (x j)) (Measure.pi fun _ => ν) ∧
    ∫ x, g (x i) * h (x j) ∂(Measure.pi fun _ : Fin n => ν) = (∫ t, g t ∂ν) * ∫ t, h t ∂ν := by
  classical
  let G : Fin n → ℝ → ℝ := fun k => if k = i then g else if k = j then h else fun _ => 1
  have hji : j ≠ i := fun e => hij e.symm
  have hG : ∀ x : Fin n → ℝ, ∏ k, G k (x k) = g (x i) * h (x j) := by
    intro x
    rw [Finset.prod_eq_mul i j hij]
    · simp [G, hji]
    · intro c _ hc; simp [G, hc.1, hc.2]
    · simp
    · simp
  have hint : ∀ k, Integrable (G k) ν := by
    intro k; by_cases hk : k = i
    · simp [G, hk, hg]
    · by_cases hk2 : k = j
      · subst hk2; simp [G, hji, hh]
      · simp [G, hk, hk2]
  constructor
  · have := Integrable.fintype_prod (μ := fun _ => ν) hint
    simpa [hG] using this
  · have := integral_fintype_prod_eq_prod (μ := fun _ => ν) G
    simp only [hG] at this
    rw [this, Finset.prod_eq_mul i j hij]
    · simp [G, hji]
    · intro c _ hc; simp [G, hc.1, hc.2]
    · simp
    · simp

theorem OMA.solution : type_of% @OMA.S_mo_301540.main := by
  intro ν _ f hf
  have hf1 : Integrable f ν := hf.integrable (by norm_num)
  have hf2 : Integrable (fun t => f t ^ 2) ν := hf.integrable_sq
  set m1 := ∫ t, f t ∂ν with hm1
  set m2 := ∫ t, f t ^ 2 ∂ν with hm2
  -- inner integrals
  have I1 : ∀ n : ℕ, ∫ x, (∑ i, f (x i)) / (n + 1) ∂(Measure.pi fun _ : Fin n => ν)
      = n / (n + 1) * m1 := by
    intro n
    rw [integral_div, integral_finsetSum]
    · simp only [fun i => (P304_one ν n i f hf1).2, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
    · intro i _; exact (P304_one ν n i f hf1).1
  have I2 : ∀ n : ℕ, ∫ x, ((∑ i, f (x i)) / (n + 1)) ^ 2 ∂(Measure.pi fun _ : Fin n => ν)
      = n * (n * m1 ^ 2 + m2 - m1 ^ 2) / (n + 1) ^ 2 := by
    intro n
    have hpair : ∀ i j : Fin n,
        Integrable (fun x : Fin n → ℝ => f (x i) * f (x j)) (Measure.pi fun _ => ν) ∧
        ∫ x, f (x i) * f (x j) ∂(Measure.pi fun _ : Fin n => ν)
          = m1 ^ 2 + if i = j then m2 - m1 ^ 2 else 0 := by
      intro i j
      by_cases hij : i = j
      · subst hij
        have := P304_one ν n i (fun t => f t ^ 2) hf2
        simp only [← sq]
        refine ⟨this.1, ?_⟩
        rw [this.2, hm2]; simp
      · have := P304_two ν n i j hij f f hf1 hf1
        refine ⟨this.1, ?_⟩
        rw [this.2]; simp [hij]; ring
    have hexp : ∀ x : Fin n → ℝ, ((∑ i, f (x i)) / (n + 1)) ^ 2
        = (∑ i, ∑ j, f (x i) * f (x j)) / (n + 1) ^ 2 := by
      intro x; rw [div_pow, sq, Finset.sum_mul_sum]
    simp_rw [hexp]
    rw [integral_div, integral_finsetSum]
    · have : ∀ i : Fin n, ∫ x, ∑ j, f (x i) * f (x j) ∂(Measure.pi fun _ : Fin n => ν)
          = n * m1 ^ 2 + (m2 - m1 ^ 2) := by
        intro i
        rw [integral_finsetSum]
        · simp only [fun j => (hpair i j).2, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ,
            if_true]
        · intro j _; exact (hpair i j).1
      simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    · intro i _
      exact integrable_finsetSum _ (fun j _ => (hpair i j).1)
  simp_rw [I1, I2]
  -- series
  have hE : HasSum (fun n : ℕ => 1 / (n.factorial : ℝ)) (Real.exp 1) := by
    have := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (1 : ℝ)
    rw [← Real.exp_eq_exp_ℝ] at this
    simpa using this
  have hE1 : HasSum (fun n : ℕ => 1 / ((n + 1).factorial : ℝ)) (Real.exp 1 - 1) := by
    have := (hasSum_nat_add_iff' 1).mpr hE
    simpa using this
  set c := ∑' k : ℕ, 1 / (((k : ℝ) + 1) * ((k + 1).factorial : ℝ)) with hc
  have hC : HasSum (fun k : ℕ => 1 / (((k : ℝ) + 1) * ((k + 1).factorial : ℝ))) c := by
    apply Summable.hasSum
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hE1.summable
    apply one_div_le_one_div_of_le (by positivity)
    have : (1 : ℝ) ≤ k + 1 := by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
    nlinarith [(by positivity : (0 : ℝ) < ((k + 1).factorial : ℝ))]
  have hfac : ∀ n : ℕ, ((n + 1).factorial : ℝ) = (n + 1) * n.factorial := by
    intro n; rw [Nat.factorial_succ]; push_cast; ring
  constructor
  · have H := ((hE.sub hE1).mul_left (Real.exp (-1) * m1))
    have : Real.exp (-1) * m1 * (Real.exp 1 - (Real.exp 1 - 1)) = Real.exp (-1) * m1 := by ring
    rw [this] at H
    refine HasSum.tsum_eq (H.congr_fun fun n => ?_)
    rw [hfac]
    have : (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  · have H := ((hE1.sub hC).mul_left (Real.exp (-1) * m2)).add
      ((((hE.sub (hE1.mul_left 3)).add (hC.mul_left 2))).mul_left (Real.exp (-1) * m1 ^ 2))
    refine (HasSum.tsum_eq (a := Real.exp (-1) * m2 * (Real.exp 1 - 1 - c)
        + Real.exp (-1) * m1 ^ 2 * (Real.exp 1 - 3 * (Real.exp 1 - 1) + 2 * c)) ?_).trans ?_
    · refine H.congr_fun fun n => ?_
      rw [hfac]
      have : (n.factorial : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    · ring
