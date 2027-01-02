import OMAStatements.S_arxiv_2601_07453_c2
open OMA.S_arxiv_2601_07453_c2
open MeasureTheory Filter Set
open scoped Topology ComplexConjugate
noncomputable section

variable {d : ℕ} {M L : ℝ} {Ψ : ℝ → Space d → Space d → ℂ}
  {F : Point d → ℂ} {n : Mode d}

private lemma waveBound {ψ : Space d → Space d → ℂ} (ε : ℝ) (x : Point d)
    (h : ∀ η, squareBound M (plus ψ η) ∧ squareBound M (minus ψ η)) :
    ‖∫ u, wave ψ ε x u ∂cell d‖ ≤ M := by
  let η := kappa x.2 - x.2
  obtain ⟨⟨hi, hp⟩, ⟨hj, hq⟩⟩ := h η
  have major := (hi.add hj).div_const (2:ℝ)
  refine (norm_integral_le_of_norm_le major (Eventually.of_forall ?_)).trans ?_
  · intro u
    simp only [wave, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_conj, one_mul,
      Pi.add_apply]
    nlinarith [sq_nonneg (‖plus ψ η u‖ - ‖minus ψ η u‖)]
  · rw [integral_div]
    simp only [Pi.add_apply]
    rw [integral_add hi hj]
    linarith

private lemma gap_coord (n : Mode d) (k : Space d) (i : Fin d) (a : ℝ) :
    gap n (k + coord i a) = gap n k + (8 * Real.pi^2 * (n i : ℝ)) * a := by
  have expansion (j : Fin d) :
      (n j : ℝ) * (2 * (k + coord i a) j - n j) =
      (n j : ℝ) * (2 * k j - n j) + if j = i then 2 * (n i : ℝ) * a else 0 := by
    by_cases h : j = i
    · subst j
      simp [coord]
      ring
    · simp [coord,h]
  unfold gap
  simp_rw [expansion]
  rw [Finset.sum_add_distrib]
  simp
  ring

private lemma cross
    (lip : ∀ p k i a, ‖F (p,k + coord i a) - F (p,k)‖ ≤ L * |a|)
    (hn : n ≠ 0) (agree : ∀ p k, gap n k = 0 → F (p,k - shift n) = F (p,k))
    (hl : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p k, ‖F (p,k - shift n) - F (p,k)‖ ≤ C * |gap n k| := by
  obtain ⟨i, hi⟩ : ∃ i, n i ≠ 0 := by
    by_contra! e
    exact hn (funext e)
  let r := 8 * Real.pi^2 * (n i : ℝ)
  have hr : r ≠ 0 := by
    unfold r
    exact mul_ne_zero (by positivity) (by exact_mod_cast hi)
  refine ⟨2 * L / |r|, by positivity, ?_⟩
  intro p k
  let a := -gap n k / r
  have hz : gap n (k + coord i a) = 0 := by
    rw [gap_coord]
    change gap n k + r * (-gap n k / r) = 0
    rw [mul_div_cancel₀ _ hr, add_neg_cancel]
  have eq : F (p, k - shift n + coord i a) = F (p, k + coord i a) := by
    rw [show k - shift n + coord i a = k + coord i a - shift n by abel]
    exact agree p _ hz
  have he := lip p (k - shift n) i a
  rw [eq, norm_sub_rev] at he
  calc
    _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ (F (p,k + coord i a)) _
    _ ≤ L * |a| + L * |a| := add_le_add he (lip p k i a)
    _ = _ := by rw [show |a| = |gap n k| / |r| by unfold a; rw [abs_div,abs_neg]]; ring

private lemma kernelLimit (τ ε b : ℝ) (hε : 0 < ε) :
    |kernel τ ε b| ≤ ε * (2/b^2) := by
  have bound : |1 - Real.cos (b * τ / ε)| ≤ 2 := by
    have t := abs_le.mp (Real.abs_cos_le_one (b*τ/ε))
    rw [abs_le]
    constructor <;> linarith
  unfold kernel
  rw [abs_div, abs_mul, abs_of_pos hε, abs_of_nonneg (sq_nonneg b), ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left bound hε.le) (sq_nonneg b)

private lemma kernelBound (τ ε b : ℝ) (hε : 0 < ε) :
    |kernel τ ε b| * |b| ≤ |τ| := by
  by_cases hb : b = 0
  · simp [hb]
  have ht : |1 - Real.cos (b * τ / ε)| ≤ |b| * |τ| / ε := by
    have h := Real.abs_cos_sub_cos_le 0 (b * τ / ε)
    rwa [Real.cos_zero, zero_sub, abs_neg, abs_div, abs_mul, abs_of_pos hε] at h
  unfold kernel
  rw [abs_div, abs_mul, abs_of_pos hε, abs_of_nonneg (sq_nonneg b)]
  calc
    _ ≤ ε * (|b| * |τ| / ε) / b^2 * |b| :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left ht hε.le) (sq_nonneg b)) (abs_nonneg _)
    _ = |τ| := by
      rw [mul_div_cancel₀ _ hε.ne', ← sq_abs b]
      have : |b| ≠ 0 := abs_ne_zero.mpr hb
      field_simp

private lemma term_bound {τ ε C : ℝ} (hε : 0 < ε) (hm : 0 ≤ M) (hc : 0 ≤ C)
    (waveL2 : ∀ η, squareBound M (plus (Ψ ε) η) ∧ squareBound M (minus (Ψ ε) η))
    (cancel : ∀ p k, ‖F (p,k - shift n) - F (p,k)‖ ≤ C * |gap n k|)
    (x : Point d) : ‖term Ψ F τ n ε x‖ ≤ M * C * |τ| := by
  unfold term
  rw [norm_smul, Real.norm_eq_abs, norm_mul]
  calc
    _ ≤ |kernel τ ε (gap n x.2)| * (M * (C * |gap n x.2|)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (waveBound ε x waveL2) (cancel x.1 x.2) (norm_nonneg _) hm)
        (abs_nonneg _)
    _ = M * C * (|kernel τ ε (gap n x.2)| * |gap n x.2|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (kernelBound _ _ _ hε) (mul_nonneg hm hc)

private lemma term_zero {τ : ℝ}
    (waveL2 : ∀ ε > 0, ∀ η, squareBound M (plus (Ψ ε) η) ∧ squareBound M (minus (Ψ ε) η))
    (x : Point d) : Tendsto (fun ε => term Ψ F τ n ε x) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let C := 2 / (gap n x.2)^2 * (M * ‖F (x.1,x.2 - shift n) - F x‖)
  have tend : Tendsto (fun ε => ε * C) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have he : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0:ℝ)) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using he.mul_const C
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ tend
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  unfold term
  rw [norm_smul, Real.norm_eq_abs, norm_mul]
  unfold C
  rw [← mul_assoc ε]
  exact mul_le_mul (kernelLimit _ _ _ hε)
    (mul_le_mul_of_nonneg_right (waveBound ε x (waveL2 ε hε)) (norm_nonneg _))
    (by positivity) (by positivity)

private lemma vanish {τ C : ℝ} {K : Set (Point d)} (hm : 0 ≤ M) (hc : 0 ≤ C)
    (compact : IsCompact K) (hsupp : ∀ x ∉ K, F x = 0)
    (waveL2 : ∀ ε > 0, ∀ η, squareBound M (plus (Ψ ε) η) ∧ squareBound M (minus (Ψ ε) η))
    (cancel : ∀ p k, ‖F (p,k - shift n) - F (p,k)‖ ≤ C * |gap n k|)
    (meas : ∀ ε > 0, AEStronglyMeasurable (term Ψ F τ n ε) volume) :
    Tendsto (fun ε => ∫ x, term Ψ F τ n ε x) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let S := K ∪ (fun x : Point d => (x.1, x.2 + shift n)) '' K
  have compactS : IsCompact S :=
    compact.union (compact.image (continuous_fst.prodMk (continuous_snd.add continuous_const)))
  let envelope := S.indicator (fun _ => M * C * |τ|)
  have integr : Integrable envelope volume :=
    (integrable_indicator_iff compactS.measurableSet).mpr
      (integrableOn_const compactS.measure_lt_top.ne)
  have domin (ε : ℝ) (hε : 0 < ε) (x : Point d) :
      ‖term Ψ F τ n ε x‖ ≤ envelope x := by
    by_cases h : x ∈ S
    · rw [show envelope x = M * C * |τ| from indicator_of_mem h _]
      exact term_bound hε hm hc (waveL2 ε hε) cancel x
    · have ho : x ∉ K := fun hk => h (Or.inl hk)
      have ho' : (x.1, x.2 - shift n) ∉ K := by
        intro hk
        exact h (Or.inr ⟨_, hk, by simp⟩)
      simp [term, hsupp x ho, hsupp _ ho', envelope,h]
  have lim := tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (l := 𝓝[>] (0:ℝ)) (F := term Ψ F τ n) (f := fun _ => (0:ℂ)) envelope
    (Eventually.mono self_mem_nhdsWithin (fun ε h => meas ε h))
    (Eventually.mono self_mem_nhdsWithin (fun ε h => Eventually.of_forall (domin ε h)))
    integr (Eventually.of_forall fun x => term_zero waveL2 x)
  simpa using lim

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_07453_c2.main := by
  intro d S ν Ψ F K τ M L hm hl compact hsupp lip agree waveL2 _ meas
  have single (n : Mode d) (hn : n ∈ S) :
      Tendsto (fun ε => (2 * ‖ν n‖^2) • (∫ x, term Ψ F τ n ε x))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    obtain ⟨C, hc, cancel⟩ := cross lip (agree n hn).1 (agree n hn).2 hl
    have h := vanish hm hc compact hsupp waveL2 cancel (fun ε hε => meas ε hε n hn)
    have hh := h.const_smul (2 * ‖ν n‖^2)
    rw [smul_zero] at hh
    exact hh
  simpa using tendsto_finsetSum S single

end
