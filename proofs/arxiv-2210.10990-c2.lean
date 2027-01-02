import OMAStatements.S_arxiv_2210_10990_c2
import Mathlib

namespace ConfAux
open OMA.S_arxiv_2210_10990_c2 Finset

lemma tri (p q : ℂ) : triDirichlet p q - triArea p q = ‖q - Complex.I * p‖ ^ 2 / 4 := by
  simp only [triDirichlet, triArea, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp
  ring

lemma energy_eq (n : ℕ) (u : ℕ → ℕ → ℂ) : conformalEnergy n u = ∑ i ∈ range n, ∑ j ∈ range n,
    (‖(u i (j + 1) - u i j) - Complex.I * (u (i + 1) j - u i j)‖ ^ 2 / 4 +
      ‖(u (i + 1) (j + 1) - u (i + 1) j) - Complex.I * (u (i + 1) (j + 1) - u i (j + 1))‖ ^ 2 / 4) := by
  simp only [conformalEnergy, dirichlet, area, ← sum_sub_distrib, ← tri]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

lemma energy_nonneg (n : ℕ) (u : ℕ → ℕ → ℂ) : 0 ≤ conformalEnergy n u := by
  rw [energy_eq]; positivity

lemma sq_sub_le (a b : ℂ) : ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have := norm_sub_le a b
  nlinarith [norm_nonneg (a - b), norm_nonneg a, norm_nonneg b, sq_nonneg (‖a‖ - ‖b‖)]

lemma energy_sub_le (n : ℕ) (u w : ℕ → ℕ → ℂ) :
    conformalEnergy n (fun i j => u i j - w i j) ≤ 2 * conformalEnergy n u + 2 * conformalEnergy n w := by
  simp only [energy_eq, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have h1 := sq_sub_le ((u i (j + 1) - u i j) - Complex.I * (u (i + 1) j - u i j))
    ((w i (j + 1) - w i j) - Complex.I * (w (i + 1) j - w i j))
  have h2 := sq_sub_le ((u (i + 1) (j + 1) - u (i + 1) j) - Complex.I * (u (i + 1) (j + 1) - u i (j + 1)))
    ((w (i + 1) (j + 1) - w (i + 1) j) - Complex.I * (w (i + 1) (j + 1) - w i (j + 1)))
  have e1 : ((u i (j + 1) - w i (j + 1)) - (u i j - w i j)) -
      Complex.I * ((u (i + 1) j - w (i + 1) j) - (u i j - w i j)) =
      ((u i (j + 1) - u i j) - Complex.I * (u (i + 1) j - u i j)) -
      ((w i (j + 1) - w i j) - Complex.I * (w (i + 1) j - w i j)) := by ring
  have e2 : ((u (i + 1) (j + 1) - w (i + 1) (j + 1)) - (u (i + 1) j - w (i + 1) j)) -
      Complex.I * ((u (i + 1) (j + 1) - w (i + 1) (j + 1)) - (u i (j + 1) - w i (j + 1))) =
      ((u (i + 1) (j + 1) - u (i + 1) j) - Complex.I * (u (i + 1) (j + 1) - u i (j + 1))) -
      ((w (i + 1) (j + 1) - w (i + 1) j) - Complex.I * (w (i + 1) (j + 1) - w i (j + 1))) := by ring
  rw [e1, e2]
  linarith

/-- cross product -/
noncomputable def cr (x y : ℂ) : ℝ := (starRingEnd ℂ x * y).im / 2

lemma cr_zero (y : ℂ) : cr 0 y = 0 := by simp [cr]
lemma cr_zero' (y : ℂ) : cr y 0 = 0 := by simp [cr]

lemma cell (a b c d : ℂ) : triArea (b - a) (c - a) + triArea (d - c) (d - b) =
    (cr a b - cr c d) + (cr b d - cr a c) := by
  simp only [triArea, cr]; simp; ring

lemma area_zero (n : ℕ) (g : ℕ → ℕ → ℂ)
    (hg : ∀ i j, i ≤ n → j ≤ n → (i = 0 ∨ i = n ∨ j = 0 ∨ j = n) → g i j = 0) : area n g = 0 := by
  simp only [area, cell, sum_add_distrib]
  have h1 : ∑ i ∈ range n, ∑ j ∈ range n, (cr (g i j) (g (i + 1) j) - cr (g i (j + 1)) (g (i + 1) (j + 1))) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    have hi := mem_range.1 hi
    rw [sum_range_sub' (fun j => cr (g i j) (g (i + 1) j)), hg i 0 (by omega) (by omega) (by simp),
      hg i n (by omega) (by omega) (by simp), cr_zero, cr_zero, sub_zero]
  have h2 : ∑ i ∈ range n, ∑ j ∈ range n, (cr (g (i + 1) j) (g (i + 1) (j + 1)) - cr (g i j) (g i (j + 1))) = 0 := by
    rw [sum_comm]
    refine sum_eq_zero fun j hj => ?_
    have hj := mem_range.1 hj
    rw [sum_range_sub (fun i => cr (g i j) (g i (j + 1))), hg 0 j (by omega) (by omega) (by simp),
      hg n j (by omega) (by omega) (by simp), cr_zero, cr_zero, sub_zero]
  rw [h1, h2, add_zero]

lemma sup_le (n : ℕ) (g : ℕ → ℕ → ℂ)
    (hg : ∀ i j, i ≤ n → j ≤ n → (i = 0 ∨ i = n ∨ j = 0 ∨ j = n) → g i j = 0) (i j : ℕ) (hi : i ≤ n) (hj : j ≤ n) :
    ‖g i j‖ ^ 2 ≤ 4 * n * dirichlet n g := by
  have hd : 0 ≤ dirichlet n g := by simp only [dirichlet, triDirichlet]; positivity
  rcases hj.eq_or_lt with rfl | hj'
  · rw [hg i j hi le_rfl (by simp)]; rw [norm_zero, zero_pow two_ne_zero]; positivity
  have h1 : g i j = ∑ k ∈ range i, (g (k + 1) j - g k j) := by
    rw [sum_range_sub (fun k => g k j), hg 0 j (by omega) hj (by simp), sub_zero]
  have h2 : ‖g i j‖ ^ 2 ≤ i * ∑ k ∈ range i, ‖g (k + 1) j - g k j‖ ^ 2 := by
    rw [h1]
    calc _ ≤ (∑ k ∈ range i, ‖g (k + 1) j - g k j‖) ^ 2 := by gcongr; exact norm_sum_le _ _
      _ ≤ _ := by simpa using sq_sum_le_card_mul_sum_sq (s := range i) (f := fun k => ‖g (k + 1) j - g k j‖)
  have h3 : ∑ k ∈ range i, ‖g (k + 1) j - g k j‖ ^ 2 ≤ 4 * dirichlet n g := by
    calc _ ≤ ∑ k ∈ range n, ‖g (k + 1) j - g k j‖ ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (range_mono hi) fun _ _ _ => by positivity
      _ ≤ _ := by
        rw [dirichlet, mul_sum]
        refine sum_le_sum fun k _ => ?_
        rw [mul_sum]
        refine le_trans ?_ (single_le_sum (f := fun j => 4 *
          (triDirichlet (g (k + 1) j - g k j) (g k (j + 1) - g k j) +
          triDirichlet (g (k + 1) (j + 1) - g k (j + 1)) (g (k + 1) (j + 1) - g (k + 1) j)))
          (fun j _ => by simp only [triDirichlet]; positivity) (mem_range.2 hj'))
        simp only [triDirichlet]
        nlinarith [sq_nonneg ‖g k (j + 1) - g k j‖, sq_nonneg ‖g (k + 1) (j + 1) - g k (j + 1)‖,
          sq_nonneg ‖g (k + 1) (j + 1) - g (k + 1) j‖]
  have h4 : (i : ℝ) ≤ n := by exact_mod_cast hi
  calc _ ≤ _ := h2
    _ ≤ n * (4 * dirichlet n g) := by gcongr
    _ = _ := by ring

lemma taylor {U : Set ℂ} {f : ℂ → ℂ} (hU : IsOpen U) {K : Set ℂ} (hK : IsCompact K) (hc : Convex ℝ K)
    (hKU : K ⊆ U) (hf : DifferentiableOn ℂ f U) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ K, ∀ w ∈ K, ‖f w - f z - deriv f z * (w - z)‖ ≤ M * ‖w - z‖ ^ 2 := by
  have h1 := hf.deriv hU
  have h2 := (h1.deriv hU).continuousOn.mono hKU
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn h2
  have hM0 : ∀ z ∈ K, 0 ≤ M := fun z hz => (norm_nonneg _).trans (hM z hz)
  refine ⟨max M 0, le_max_right _ _, fun z hz w hw => ?_⟩
  have hL : ∀ y ∈ K, ‖deriv f y - deriv f z‖ ≤ max M 0 * ‖y - z‖ := fun y hy =>
    hc.norm_image_sub_le_of_norm_deriv_le (fun x hx => h1.differentiableAt (hU.mem_nhds (hKU hx)))
      (fun x hx => (hM x hx).trans (le_max_left _ _)) hz hy
  have hseg : segment ℝ z w ⊆ K := hc.segment_subset hz hw
  have := (convex_segment z w).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun y => f y - deriv f z * y) (f' := fun y => deriv f y - deriv f z * 1) (C := max M 0 * ‖w - z‖)
    (fun y hy => (((hf.differentiableAt (hU.mem_nhds (hKU (hseg hy)))).hasDerivAt).sub
      ((hasDerivAt_id y).const_mul _)).hasDerivWithinAt)
    (fun y hy => by
      rw [mul_one]
      refine (hL y (hseg hy)).trans ?_
      gcongr
      have := (convex_closedBall z ‖w - z‖).segment_subset (Metric.mem_closedBall_self (norm_nonneg _))
        (show w ∈ Metric.closedBall z ‖w - z‖ by rw [Metric.mem_closedBall, dist_eq_norm]) hy
      rwa [Metric.mem_closedBall, dist_eq_norm] at this)
    (left_mem_segment ℝ z w) (right_mem_segment ℝ z w)
  calc _ = ‖(f w - deriv f z * w) - (f z - deriv f z * z)‖ := by congr 1; ring
    _ ≤ _ := this
    _ = _ := by ring

lemma exists_min (n : ℕ) (f : ℂ → ℂ) : ∃ u, IsMinimizer n f u := by
  let V : Submodule ℂ (ℕ → ℕ → ℂ) :=
    { carrier := {g | ∀ i j, i ≤ n → j ≤ n → (i = 0 ∨ i = n ∨ j = 0 ∨ j = n) → g i j = 0}
      add_mem' := fun {a b} ha hb i j h1 h2 h3 => by simp [ha i j h1 h2 h3, hb i j h1 h2 h3]
      zero_mem' := fun i j _ _ _ => rfl
      smul_mem' := fun c a ha i j h1 h2 h3 => by simp [ha i j h1 h2 h3] }
  let L : (ℕ → ℕ → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin n × Fin n × Fin 2) :=
    { toFun := fun u => WithLp.toLp 2 fun x =>
        if x.2.2 = 0 then (u x.1 (x.2.1 + 1) - u x.1 x.2.1) - Complex.I * (u (x.1 + 1) x.2.1 - u x.1 x.2.1)
        else (u (x.1 + 1) (x.2.1 + 1) - u (x.1 + 1) x.2.1) - Complex.I * (u (x.1 + 1) (x.2.1 + 1) - u x.1 (x.2.1 + 1))
      map_add' := fun a b => by ext x; simp; split_ifs <;> ring
      map_smul' := fun c a => by ext x; simp; split_ifs <;> ring }
  have hL : ∀ u, conformalEnergy n u = ‖L u‖ ^ 2 / 4 := by
    intro u
    rw [energy_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, sum_div, ← Fin.sum_univ_eq_sum_range
      (fun i => ∑ j ∈ range n, _) n]
    refine sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type, sum_div, ← Fin.sum_univ_eq_sum_range (fun j => _) n]
    refine sum_congr rfl fun j _ => ?_
    simp [L, add_div]
  obtain ⟨y, hy, hmin⟩ := (V.map L).exists_norm_eq_iInf_of_complete_subspace
    (Submodule.complete_of_finiteDimensional _) (L (sample f n))
  obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.1 hy
  refine ⟨sample f n - v, fun i j h1 h2 h3 => by simp [hv i j h1 h2 h3], fun w hw => ?_⟩
  have hw' : L (sample f n - w) ∈ V.map L :=
    Submodule.mem_map_of_mem (fun i j h1 h2 h3 => by simp [hw i j h1 h2 h3])
  have h1 : ‖L (sample f n) - L v‖ ≤ ‖L (sample f n) - L (sample f n - w)‖ := by
    rw [hmin]
    exact ciInf_le ⟨0, by rintro _ ⟨x, rfl⟩; exact norm_nonneg _⟩
      (⟨_, hw'⟩ : ((V.map L : Submodule ℂ _) : Set (EuclideanSpace ℂ (Fin n × Fin n × Fin 2))))
  rw [← map_sub, ← map_sub, sub_sub_cancel] at h1
  rw [hL, hL]
  gcongr

lemma sample_energy {f : ℂ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ z ∈ Set.Icc (0:ℝ) 1 ×ℂ Set.Icc (0:ℝ) 1, ∀ w ∈ Set.Icc (0:ℝ) 1 ×ℂ Set.Icc (0:ℝ) 1,
      ‖f w - f z - deriv f z * (w - z)‖ ≤ M * ‖w - z‖ ^ 2) (n : ℕ) (hn : 1 ≤ n) :
    conformalEnergy n (sample f n) ≤ 2 * M ^ 2 / n ^ 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
  let P : ℕ → ℕ → ℂ := fun i j => ((i : ℂ) + (j : ℂ) * Complex.I) / (n : ℂ)
  have hP : ∀ i j, i ≤ n → j ≤ n → P i j ∈ Set.Icc (0:ℝ) 1 ×ℂ Set.Icc (0:ℝ) 1 := by
    intro i j hi hj
    have hi' : (i : ℝ) ≤ n := by exact_mod_cast hi
    have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
    have e : P i j = (((i : ℝ) / n : ℝ) : ℂ) + (((j : ℝ) / n : ℝ) : ℂ) * Complex.I := by
      simp only [P]; push_cast; ring
    rw [e, Complex.mem_reProdIm]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofReal_mul,
      Complex.im_ofReal_mul, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add]
    exact ⟨⟨by positivity, (div_le_one hn0).2 hi'⟩, ⟨by positivity, (div_le_one hn0).2 hj'⟩⟩
  have nrm : ∀ c : ℂ, ‖c‖ = 1 → ‖c / (n : ℂ)‖ ^ 2 = 1 / n ^ 2 := by
    intro c hc; rw [norm_div, hc, Complex.norm_natCast, div_pow, one_pow]
  have comb : ∀ (z w1 w2 c : ℂ), z ∈ Set.Icc (0:ℝ) 1 ×ℂ Set.Icc (0:ℝ) 1 → w1 ∈ Set.Icc (0:ℝ) 1 ×ℂ Set.Icc (0:ℝ) 1 →
      w2 ∈ Set.Icc (0:ℝ) 1 ×ℂ Set.Icc (0:ℝ) 1 → ‖c‖ = 1 → w1 - z = c / n → w2 - z = Complex.I * c / n →
      ‖(f w2 - f z) - Complex.I * (f w1 - f z)‖ ^ 2 ≤ 4 * M ^ 2 / n ^ 4 := by
    intro z w1 w2 c hz h1 h2 hc e1 e2
    have b1 := h z hz w1 h1
    have b2 := h z hz w2 h2
    rw [e1, nrm c hc] at b1
    rw [e2, nrm _ (by rw [norm_mul, hc, Complex.norm_I, one_mul])] at b2
    have e : (f w2 - f z) - Complex.I * (f w1 - f z) = (f w2 - f z - deriv f z * (Complex.I * c / n)) -
      Complex.I * (f w1 - f z - deriv f z * (c / n)) := by ring
    have b3 : ‖(f w2 - f z) - Complex.I * (f w1 - f z)‖ ≤ 2 * (M * (1 / n ^ 2)) := by
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, one_mul]; linarith
    calc _ ≤ (2 * (M * (1 / n ^ 2))) ^ 2 := by gcongr
      _ = _ := by field_simp; ring
  rw [energy_eq]
  calc _ ≤ ∑ i ∈ range n, ∑ j ∈ range n, (2 * M ^ 2 / n ^ 4 : ℝ) := by
        refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
        have hi := mem_range.1 hi
        have hj := mem_range.1 hj
        have t1 := comb (P i j) (P (i + 1) j) (P i (j + 1)) 1 (hP _ _ (by omega) (by omega))
          (hP _ _ (by omega) (by omega)) (hP _ _ (by omega) (by omega)) (by simp)
          (by simp only [P]; push_cast; field_simp; ring) (by simp only [P]; push_cast; field_simp; ring)
        have t2 := comb (P (i + 1) (j + 1)) (P i (j + 1)) (P (i + 1) j) (-1) (hP _ _ (by omega) (by omega))
          (hP _ _ (by omega) (by omega)) (hP _ _ (by omega) (by omega)) (by simp)
          (by simp only [P]; push_cast; field_simp; ring) (by simp only [P]; push_cast; field_simp; ring)
        have t2' : ‖(sample f n (i + 1) (j + 1) - sample f n (i + 1) j) -
            Complex.I * (sample f n (i + 1) (j + 1) - sample f n i (j + 1))‖ ^ 2 ≤ 4 * M ^ 2 / n ^ 4 := by
          rw [← norm_neg]
          refine le_trans (le_of_eq ?_) t2
          congr 2; simp only [sample, P]; ring
        have t1' : ‖(sample f n i (j + 1) - sample f n i j) -
            Complex.I * (sample f n (i + 1) j - sample f n i j)‖ ^ 2 ≤ 4 * M ^ 2 / n ^ 4 := t1
        have e : (2 * M ^ 2 / n ^ 4 : ℝ) = (4 * M ^ 2 / n ^ 4) / 4 + (4 * M ^ 2 / n ^ 4) / 4 := by ring
        rw [e]; gcongr
    _ = _ := by simp; field_simp

end ConfAux

theorem OMA.solution : type_of% @OMA.S_arxiv_2210_10990_c2.main := by
  intro U f hU hK hf
  obtain ⟨M, hM, hT⟩ := ConfAux.taylor hU (isCompact_Icc.reProdIm isCompact_Icc)
    (((convex_Icc (0:ℝ) 1).linear_preimage Complex.reLm).inter ((convex_Icc (0:ℝ) 1).linear_preimage Complex.imLm))
    (fun z hz => hK z hz.1.1 hz.1.2 hz.2.1 hz.2.2) hf
  refine ⟨32 * M ^ 2, fun n hn => ⟨ConfAux.exists_min n f, fun u hu => ?_⟩⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hF := ConfAux.sample_energy hM hT n hn
  have h1 : OMA.S_arxiv_2210_10990_c2.conformalEnergy n u ≤ _ := (hu.2 _ fun i j _ _ _ => rfl).trans hF
  have hg : ∀ i j, i ≤ n → j ≤ n → (i = 0 ∨ i = n ∨ j = 0 ∨ j = n) →
      u i j - OMA.S_arxiv_2210_10990_c2.sample f n i j = 0 := fun i j a b c => by rw [hu.1 i j a b c, sub_self]
  have hA := ConfAux.area_zero n (fun i j => u i j - OMA.S_arxiv_2210_10990_c2.sample f n i j) hg
  have h2 := ConfAux.energy_sub_le n u (OMA.S_arxiv_2210_10990_c2.sample f n)
  rw [OMA.S_arxiv_2210_10990_c2.conformalEnergy, hA, sub_zero] at h2
  have h3 : OMA.S_arxiv_2210_10990_c2.dirichlet n
      (fun i j => u i j - OMA.S_arxiv_2210_10990_c2.sample f n i j) ≤ 8 * M ^ 2 / n ^ 2 := by
    refine h2.trans ?_
    have : 8 * M ^ 2 / (n : ℝ) ^ 2 = 2 * (2 * M ^ 2 / n ^ 2) + 2 * (2 * M ^ 2 / n ^ 2) := by ring
    rw [this]; gcongr
  refine ⟨ConfAux.energy_nonneg n u, h1.trans ?_, h3.trans ?_, fun i j hi hj => ?_⟩
  · gcongr; nlinarith [sq_nonneg M]
  · gcongr; nlinarith [sq_nonneg M]
  · refine (ConfAux.sup_le n _ hg i j hi hj).trans ?_
    calc _ ≤ 4 * (n : ℝ) * (8 * M ^ 2 / n ^ 2) := by gcongr
      _ = _ := by field_simp; ring
