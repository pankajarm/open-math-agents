import OMAStatements.S_mo_259278

open Filter OMA.S_mo_259278

theorem OMA.solution : type_of% @OMA.S_mo_259278.main := by
  intro q hq0 hq1
  have hexp_gt1 : 1 < Real.exp q := Real.one_lt_exp_iff.mpr hq0
  have hstep_eq : ∀ x : ℝ, (Real.exp (q / Real.exp q)) ^ x = Real.exp (q / Real.exp q * x) := by
    intro x
    rw [← Real.exp_mul]
  have hfixed : Real.exp (q / Real.exp q * Real.exp q) = Real.exp q := by
    rw [div_mul_cancel₀ _ (Real.exp_pos q).ne']
  have hstep_pos : ∀ x : ℝ, x < Real.exp q →
      x < (Real.exp (q / Real.exp q)) ^ x ∧
      (Real.exp (q / Real.exp q)) ^ x < Real.exp q ∧
      Real.exp q - (Real.exp (q / Real.exp q)) ^ x ≤ q * (Real.exp q - x) := by
    intro x hx
    rw [hstep_eq]
    have hlt_exp : Real.exp (q / Real.exp q * x) < Real.exp q := by
      calc Real.exp (q / Real.exp q * x)
          < Real.exp (q / Real.exp q * Real.exp q) :=
            Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hx (div_pos hq0 (Real.exp_pos q)))
        _ = Real.exp q := hfixed
    have hexp_diff : Real.exp q - Real.exp (q / Real.exp q * x) ≤
        q * (Real.exp q - x) := by
      have h1 : 1 - (q - q / Real.exp q * x) ≤ Real.exp (-(q - q / Real.exp q * x)) := by
        linarith [Real.add_one_le_exp (-(q - q / Real.exp q * x))]
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos q).le
      have hprod : Real.exp q * Real.exp (-(q - q / Real.exp q * x)) = Real.exp (q / Real.exp q * x) := by
        rw [← Real.exp_add]
        congr 1; ring
      rw [hprod] at h2
      have h3 : Real.exp q * (1 - (q - q / Real.exp q * x)) =
          Real.exp q - q * (Real.exp q - x) := by
        have hne := (Real.exp_pos q).ne'
        field_simp [hne]
      linarith
    have hx_lt : x < Real.exp (q / Real.exp q * x) := by
      have hdx : 0 < Real.exp q - x := sub_pos.mpr hx
      nlinarith
    exact ⟨hx_lt, hlt_exp, hexp_diff⟩
  have hlt_all : ∀ n : ℕ, tower q n < Real.exp q := by
    intro n
    induction n with
    | zero => simpa [tower] using hexp_gt1
    | succ n ih => exact (hstep_pos (tower q n) ih).2.1
  have hstrict : StrictMono (tower q) :=
    strictMono_nat_of_lt_succ fun n => (hstep_pos (tower q n) (hlt_all n)).1
  have herr : ∀ n : ℕ, 0 ≤ Real.exp q - tower q n ∧
      Real.exp q - tower q n ≤ q ^ n * (Real.exp q - 1) := by
    intro n
    refine ⟨sub_nonneg.mpr (hlt_all n).le, ?_⟩
    induction n with
    | zero => simp [tower]
    | succ n ih =>
      have h1 := (hstep_pos (tower q n) (hlt_all n)).2.2
      have h2 := mul_le_mul_of_nonneg_left ih hq0.le
      rw [pow_succ', mul_assoc]
      exact h1.trans h2
  refine ⟨hstrict, herr, ?_⟩
  have hzero : Tendsto (fun n : ℕ => q ^ n * (Real.exp q - 1)) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).mul_const (Real.exp q - 1)
  have hdiff_tend : Tendsto (fun n : ℕ => Real.exp q - tower q n) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
      (fun n => (herr n).1) (fun n => (herr n).2)
  have hrew : (fun n : ℕ => tower q n) = fun n => Real.exp q - (Real.exp q - tower q n) := by
    funext n; ring
  change Tendsto (fun n : ℕ => tower q n) atTop (nhds (Real.exp q))
  rw [hrew]
  simpa using (tendsto_const_nhds (x := Real.exp q)).sub hdiff_tend
