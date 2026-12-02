import OMAStatements.S_mo_124161
import Mathlib

open Polynomial MeasureTheory

noncomputable def OMA.qq (m s : ℝ) (k : ℕ) : ℝ[X] :=
  (Chebyshev.T ℝ (k : ℤ)).comp (C s⁻¹ * (X - C m))

lemma OMA.lin_natDegree (m s : ℝ) (hs : s ≠ 0) : (C s⁻¹ * (X - C m)).natDegree = 1 := by
  rw [natDegree_C_mul (inv_ne_zero hs), natDegree_X_sub_C]

lemma OMA.qq_natDegree (m s : ℝ) (hs : s ≠ 0) (k : ℕ) : (OMA.qq m s k).natDegree = k := by
  unfold OMA.qq
  rw [natDegree_comp, OMA.lin_natDegree m s hs, Chebyshev.natDegree_T]
  simp

lemma OMA.qq_lead (m s : ℝ) (hs : s ≠ 0) (k : ℕ) :
    (OMA.qq m s k).coeff k = 2 ^ (k - 1) * (s⁻¹) ^ k := by
  have h1 := OMA.qq_natDegree m s hs k
  have : (OMA.qq m s k).coeff k = (OMA.qq m s k).leadingCoeff := by
    rw [leadingCoeff, h1]
  rw [this]
  unfold OMA.qq
  rw [leadingCoeff_comp (by rw [OMA.lin_natDegree m s hs]; norm_num), Chebyshev.leadingCoeff_T,
    Chebyshev.natDegree_T]
  simp [leadingCoeff_mul]

lemma OMA.qq_bound (m s : ℝ) (hs : 0 < s) (k : ℕ) (t : ℝ) (ht : |t - m| ≤ s) :
    |(OMA.qq m s k).eval t| ≤ 1 := by
  unfold OMA.qq
  rw [eval_comp]
  apply Chebyshev.abs_eval_T_real_le_one
  simp only [eval_mul, eval_C, eval_sub, eval_X]
  rw [abs_mul, abs_inv, abs_of_pos hs]
  rw [inv_mul_le_iff₀ hs]; linarith

lemma OMA.exists_N (ρ θ : ℝ) (hρ : 1 < ρ) (hθ : 0 < θ) :
    ∃ N : ℕ, 1 ≤ N ∧ (2 * N / θ) ^ 2 < ρ ^ (N - 1) := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 2 hρ
  have hc : 0 < θ ^ 2 / (4 * ρ) := by positivity
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds hc))
  refine ⟨N0 + 1, by omega, ?_⟩
  have h := hN0 (N0 + 1) (by omega)
  have hρ0 : 0 < ρ := by linarith
  have hp : 0 < ρ ^ (N0 + 1) := by positivity
  rw [div_lt_div_iff₀ hp (by positivity)] at h
  simp only [Nat.add_sub_cancel]
  rw [pow_succ ρ N0] at h
  rw [div_pow, div_lt_iff₀ (by positivity)]
  push_cast at h ⊢
  by_contra hcon
  push Not at hcon
  nlinarith [mul_le_mul_of_nonneg_left hcon hρ0.le]

lemma OMA.lattice_step (N : ℕ) (M : Matrix (Fin N) (Fin N) ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hdet : 1 < |M.det| * δ ^ N) :
    ∃ c : Fin N → ℤ, c ≠ 0 ∧ ∃ a : Fin N → ℝ, (∀ k, |a k| ≤ δ) ∧
      ∀ j, (c j : ℝ) = ∑ k, M j k * a k := by
  set B : Set (Fin N → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-δ) δ)
  set S := (Matrix.toLin' M) '' B
  have fund := ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ (Fin N)) volume
  have hsymm : ∀ x ∈ S, -x ∈ S := by
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨-a, ?_, by simp [Matrix.mulVec_neg]⟩
    intro k _
    have := ha k (Set.mem_univ _)
    simp only [Set.mem_Icc, Pi.neg_apply] at this ⊢
    constructor <;> linarith [this.1, this.2]
  have hconv : Convex ℝ S := (convex_pi (fun _ _ => convex_Icc _ _)).linear_image _
  have hvol : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin N))) *
      2 ^ Module.finrank ℝ (Fin N → ℝ) < volume S := by
    rw [ZSpan.fundamentalDomain_pi_basisFun, volume_pi_pi]
    simp only [Real.volume_Ico, sub_zero, ENNReal.ofReal_one, Finset.prod_const_one, one_mul,
      Module.finrank_fin_fun]
    rw [MeasureTheory.Measure.addHaar_image_linearMap, LinearMap.det_toLin', volume_pi_pi]
    simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_mul (abs_nonneg _),
      show (2 : ENNReal) ^ N = ENNReal.ofReal (2 ^ N) by
        rw [ENNReal.ofReal_pow (by norm_num)]; simp]
    rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)]
    have : δ - -δ = 2 * δ := by ring
    rw [this, mul_pow]
    have h2 : (0:ℝ) < 2 ^ N := by positivity
    nlinarith
  have : Countable (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin N)))).toAddSubgroup :=
    inferInstanceAs (Countable (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin N)))))
  obtain ⟨x, hx0, hxS⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure fund hsymm hconv hvol
  have hint : ∀ i, ∃ z : ℤ, (x : Fin N → ℝ) i = z := by
    intro i
    have := ((Pi.basisFun ℝ (Fin N)).mem_span_iff_repr_mem ℤ (x : Fin N → ℝ)).mp x.2 i
    obtain ⟨z, hz⟩ := this
    exact ⟨z, by simpa using hz.symm⟩
  choose c hc using hint
  obtain ⟨a, ha, hax⟩ := hxS
  refine ⟨c, ?_, a, fun k => ?_, fun j => ?_⟩
  · intro h0
    apply hx0
    ext i
    simp [hc i, h0]
  · have := ha k (Set.mem_univ _)
    rw [abs_le]; exact this
  · rw [← hc j, ← hax]
    simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]

lemma OMA.det_big (N : ℕ) (hN1 : 1 ≤ N) (ρ θ s : ℝ) (hs0 : 0 < s) (hρdef : ρ = 2 / s)
    (hρ : 1 < ρ) (hθ : 0 < θ)
    (hN : (2 * N / θ) ^ 2 < ρ ^ (N - 1)) (d : ℝ)
    (hd : d = ∏ k : Fin N, (2 ^ ((k:ℕ) - 1) * s⁻¹ ^ (k:ℕ))) :
    1 < |d| * (θ / N) ^ N := by
  have hρ0 : 0 < ρ := by linarith
  have hlead : ∀ k : ℕ, ρ ^ k / 2 ≤ 2 ^ (k - 1) * s⁻¹ ^ k := by
    intro k
    rw [hρdef, div_eq_mul_inv 2 s, mul_pow]
    rcases k with _ | k
    · norm_num
    · have : (2:ℝ) ^ (k + 1) * s⁻¹ ^ (k + 1) / 2 = 2 ^ k * s⁻¹ ^ (k + 1) := by ring
      rw [this, Nat.add_sub_cancel]
  have hge : ∏ k : Fin N, (ρ ^ (k:ℕ) / 2) ≤ d := by
    rw [hd]
    apply Finset.prod_le_prod
    · intro k _; positivity
    · intro k _; exact hlead k
  set S := ∑ k ∈ Finset.range N, k with hS
  have hprod : ∏ k : Fin N, (ρ ^ (k:ℕ) / 2) = ρ ^ S / 2 ^ N := by
    rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Fin.sum_univ_eq_sum_range (fun k => k) N]
  have hS2 : S * 2 = N * (N - 1) := Finset.sum_range_id_mul_two N
  set X := (2 * N / θ) ^ N with hXdef
  have hNpos : (0:ℝ) < N := by exact_mod_cast hN1
  have hX0 : 0 < X := by positivity
  have hXS : X < ρ ^ S := by
    have h1 : ((2 * N / θ) ^ 2) ^ N < (ρ ^ (N - 1)) ^ N :=
      pow_lt_pow_left₀ hN (by positivity) (by omega)
    have h2 : X ^ 2 < (ρ ^ S) ^ 2 := by
      have e1 : X ^ 2 = ((2 * (N:ℝ) / θ) ^ 2) ^ N := by
        rw [hXdef, ← pow_mul, ← pow_mul, mul_comm N 2]
      have e2 : (ρ ^ S) ^ 2 = (ρ ^ (N - 1)) ^ N := by
        rw [← pow_mul, ← pow_mul, hS2, mul_comm]
      rw [e1, e2]; exact h1
    exact (pow_lt_pow_iff_left₀ hX0.le (by positivity) (by norm_num)).mp h2
  have hkey : ρ ^ S / 2 ^ N * (θ / N) ^ N = ρ ^ S / X := by
    rw [hXdef, div_pow, div_pow, mul_pow]
    field_simp
  have hd0 : 0 < d := lt_of_lt_of_le (by rw [hprod]; positivity) hge
  rw [abs_of_pos hd0]
  calc (1:ℝ) < ρ ^ S / X := by rw [one_lt_div hX0]; exact hXS
    _ = ρ ^ S / 2 ^ N * (θ / N) ^ N := hkey.symm
    _ ≤ d * (θ / N) ^ N := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [← hprod]; exact hge

theorem OMA.solution : type_of% @OMA.S_mo_124161.main := by
  intro a b hab hba ε hε
  set m := (a + b) / 2 with hm
  set s := (b - a + 4) / 4 with hsdef
  have hs1 : 1 ≤ s := by rw [hsdef]; linarith
  have hs2 : s < 2 := by rw [hsdef]; linarith
  have hs0 : 0 < s := by linarith
  set ρ := 2 / s with hρdef
  have hρ : 1 < ρ := by rw [hρdef, lt_div_iff₀ hs0]; linarith
  set θ := min 1 (ε / 8) with hθdef
  have hθ : 0 < θ := lt_min one_pos (by linarith)
  have hθ1 : θ ≤ 1 := min_le_left _ _
  have hθε : θ ≤ ε / 8 := min_le_right _ _
  obtain ⟨N, hN1, hN⟩ := OMA.exists_N ρ θ hρ hθ
  have hNpos : (0:ℝ) < N := by exact_mod_cast hN1
  set δ := θ / N with hδdef
  have hδ : 0 < δ := div_pos hθ hNpos
  let M : Matrix (Fin N) (Fin N) ℝ := fun j k => (OMA.qq m s k).coeff j
  have hMdet : M.det = ∏ k : Fin N, (2 ^ ((k:ℕ) - 1) * s⁻¹ ^ (k:ℕ)) := by
    rw [Matrix.det_of_isUpperTriangular]
    · apply Finset.prod_congr rfl
      intro k _
      exact OMA.qq_lead m s hs0.ne' k
    · intro i j hij
      apply coeff_eq_zero_of_natDegree_lt
      rw [OMA.qq_natDegree m s hs0.ne']
      exact hij
  have hdet := OMA.det_big N hN1 ρ θ s hs0 hρdef hρ hθ hN M.det hMdet
  obtain ⟨c, hc0, av, hav, hcj⟩ := OMA.lattice_step N M δ hδ hdet
  let P : Polynomial ℤ := ∑ j : Fin N, C (c j) * X ^ (j:ℕ)
  have hP0 : P ≠ 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hc0
    intro hP
    apply hj
    have : P.coeff j = c j := by
      simp only [P, finsetSum_coeff, coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb
        rw [if_neg]
        intro h
        exact hb (Fin.ext h.symm)
      · simp
    rw [← this, hP]
    simp
  have heval : ∀ t : ℝ, P.eval₂ (Int.castRingHom ℝ) t =
      ∑ k : Fin N, av k * (OMA.qq m s k).eval t := by
    intro t
    have h1 : P.eval₂ (Int.castRingHom ℝ) t = ∑ j : Fin N, (c j : ℝ) * t ^ (j:ℕ) := by
      simp only [P, eval₂_finsetSum]
      apply Finset.sum_congr rfl
      intro j _
      rw [eval₂_mul, eval₂_C, eval₂_X_pow]
      simp
    rw [h1]
    simp_rw [hcj, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    have hdeg : (OMA.qq m s k).natDegree < N := by
      rw [OMA.qq_natDegree m s hs0.ne']; exact k.2
    rw [eval_eq_sum_range' hdeg, Finset.mul_sum,
      ← Fin.sum_univ_eq_sum_range (fun i => av k * ((OMA.qq m s k).coeff i * t ^ i)) N]
    apply Finset.sum_congr rfl
    intro j _
    simp only [M]
    ring
  have hbound : ∀ t ∈ Set.uIoc a b, ‖(P.eval₂ (Int.castRingHom ℝ) t) ^ 2‖ ≤ θ ^ 2 := by
    intro t ht
    rw [Set.uIoc_of_le hab] at ht
    have htm : |t - m| ≤ s := by
      rw [abs_le, hm, hsdef]; constructor <;> linarith [ht.1, ht.2]
    have h1 : |P.eval₂ (Int.castRingHom ℝ) t| ≤ θ := by
      rw [heval]
      calc |∑ k : Fin N, av k * (OMA.qq m s k).eval t|
          ≤ ∑ k : Fin N, |av k * (OMA.qq m s k).eval t| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin N, δ := by
          apply Finset.sum_le_sum
          intro k _
          rw [abs_mul]
          calc |av k| * |(OMA.qq m s k).eval t| ≤ δ * 1 :=
                mul_le_mul (hav k) (OMA.qq_bound m s hs0 k t htm) (abs_nonneg _) hδ.le
            _ = δ := mul_one δ
        _ = θ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hδdef]
          field_simp
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at hint
  refine ⟨P, hP0, ?_⟩
  have hθ2 : θ ^ 2 ≤ θ := by nlinarith
  calc (∫ x in a..b, (P.eval₂ (Int.castRingHom ℝ) x) ^ 2)
      ≤ |∫ x in a..b, (P.eval₂ (Int.castRingHom ℝ) x) ^ 2| := le_abs_self _
    _ ≤ θ ^ 2 * (b - a) := hint
    _ ≤ θ * 4 := by nlinarith
    _ < ε := by linarith
