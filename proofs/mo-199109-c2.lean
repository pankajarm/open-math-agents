import OMAStatements.S_mo_199109_c2
open MeasureTheory Filter Real
open scoped Topology
open OMA.S_mo_199109_c2

private lemma pass {k : ℕ} {μ : Measure (Fin k → ℝ)} {η : (Fin k → ℝ) → ℝ}
    {K : ℕ → ℝ → ℝ → ℝ} (h : Controlled μ η K)
    (hk : ∀ x y, Tendsto (fun n => K n x y) atTop (𝓝 (bulk x y))) :
    Tendsto (fun n => ∫ x, corr η (K n) x ∂μ) atTop (𝓝 (∫ x, corr η bulk x ∂μ)) := by
  obtain ⟨b,hb,h⟩ := h
  apply tendsto_integral_of_dominated_convergence b (fun n => (h n).1) hb (fun n => (h n).2)
  apply Filter.Eventually.of_forall
  intro x
  let M := fun (L : ℝ → ℝ → ℝ) => Matrix.of fun i j => L (x i) (x j)
  have hm : Tendsto (fun n => M (K n)) atTop (𝓝 (M bulk)) := by
    exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => hk _ _
  have hd : Continuous (fun m : Matrix (Fin k) (Fin k) ℝ => m.det) :=
    continuous_id.matrix_det
  exact tendsto_const_nhds.mul ((hd.tendsto (M bulk)).comp hm)

theorem OMA.solution : type_of% @OMA.S_mo_199109_c2.main := by
  intro A B d hA hB hd k μ η hu hg
  constructor
  · apply pass hu
    intro x y
    have h : Tendsto (fun n : ℕ => π*(x-y) / (n+1 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _
        tendsto_natCast_atTop_atTop)
    have hs : Tendsto (fun n : ℕ => sinc (π*(x-y) / (n+1 : ℝ))) atTop (𝓝 1) := by
      simpa only [sinc_zero, Function.comp_def] using (continuous_sinc.tendsto 0).comp h
    simpa only [div_one] using! (tendsto_const_nhds (x := bulk x y)).div hs one_ne_zero
  apply pass hg
  intro x y
  by_cases ex : x = y
  · subst y
    simpa [line,bulk] using hd x
  have h : π * (x-y) ≠ 0 := mul_ne_zero pi_ne_zero (sub_ne_zero.mpr ex)
  simp only [line,if_neg ex,bulk,sinc_of_ne_zero h]
  have htrig : sin (π*(x-y)) = sin (π*x)*cos (π*y) - cos (π*x)*sin (π*y) := by
    rw [mul_sub,sin_sub]
  rw [htrig]
  exact (((hA x).mul (hB y)).sub ((hB x).mul (hA y))).div_const _
