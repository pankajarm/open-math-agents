import OMAStatements.S_mo_418206
import Mathlib

open Filter Topology in
theorem OMA.lp_tendsto_zero_207 (y : lp (fun _ : ℕ => ℝ) 2) :
    Tendsto (fun i => (y : ℕ → ℝ) i) atTop (𝓝 0) := by
  have hs := (lp.summable_inner (𝕜 := ℝ) (G := fun _ : ℕ => ℝ) y y).tendsto_atTop_zero
  have h2 := (Real.continuous_sqrt.tendsto 0).comp hs
  simp only [Function.comp_def, Real.sqrt_zero] at h2
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine h2.congr (fun i => ?_)
  simp only [RCLike.inner_apply, conj_trivial]
  rw [mul_comm]
  exact Real.sqrt_mul_self_eq_abs _

open Filter Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_418206.main) := by
  rintro ⟨b, a, hb0, hb1, ha, H⟩
  let E := lp (fun _ : ℕ => ℝ) 2
  have key := H E (Metric.closedBall 0 1) subset_rfl
    (by rw [(convex_closedBall (0:E) 1).convexHull_eq, Metric.isClosed_closedBall.closure_eq])
    (3/5) (1/5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hL : OMA.S_mo_418206.NetCondition (Metric.closedBall (0:E) 1) (3/5) (1/5) := by
    intro I _ _ _ u x hu hw hd
    have hg := hw (innerSL ℝ x)
    simp only [innerSL_apply_apply] at hg
    have hb : ∀ i, 2 * inner ℝ x (u i) ≤ 16/25 + ‖x‖^2 := by
      intro i
      have h1 : ‖u i‖ ≤ 1 := by simpa using hu i
      have h2 := hd i
      have h3 : ‖(u i - x) + x‖^2 = ‖u i - x‖^2 + 2 * inner ℝ (u i - x) x + ‖x‖^2 :=
        norm_add_sq_real _ _
      rw [sub_add_cancel, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm] at h3
      have h4 : ‖u i‖^2 ≤ 1 := by nlinarith [norm_nonneg (u i)]
      nlinarith
    have hlim := le_of_tendsto' (hg.const_mul 2) hb
    rw [real_inner_self_eq_norm_sq] at hlim
    nlinarith [norm_nonneg x]
  have hR : ¬ OMA.S_mo_418206.NetCondition (Metric.closedBall (0:E) 1) (b*(3/5)) (a*(1/5)) := by
    intro hN
    let e : ℕ → E := fun i => lp.single 2 i (1:ℝ)
    have he : ∀ i (f : E), inner ℝ (e i) f = f i := by
      intro i f
      simp only [e]; rw [lp.inner_single_left]; simp
    have hee : ∀ i j, (e i : ℕ → ℝ) j = if j = i then 1 else 0 := by
      intro i j
      simp only [e, lp.single_apply]
      split_ifs with h <;> simp_all
    have hn : ∀ i, ‖e i‖ = 1 := by intro i; simp only [e]; rw [lp.norm_single (by norm_num)]; simp
    let x : E := (4/5 : ℝ) • e 0
    let u : ℕ → E := fun n => x + (3/5 : ℝ) • e (n+1)
    have hnx : ‖x‖ = 4/5 := by simp [x, norm_smul, hn]
    have hux : ∀ n, u n - x = (3/5 : ℝ) • e (n+1) := by intro n; simp [u]
    have hc := hN ℕ u x ?_ ?_ ?_
    · rw [hnx] at hc; linarith
    · intro n
      have h3 : ‖x + (3/5 : ℝ) • e (n+1)‖^2 = ‖x‖^2 + 2 * inner ℝ x ((3/5 : ℝ) • e (n+1))
          + ‖(3/5 : ℝ) • e (n+1)‖^2 := norm_add_sq_real _ _
      have h0 : inner ℝ x ((3/5 : ℝ) • e (n+1)) = 0 := by
        simp only [x, inner_smul_left, inner_smul_right, he, hee]
        simp
      rw [h0, hnx, norm_smul (3/5 : ℝ), hn] at h3
      have : ‖u n‖^2 ≤ 1 := by simp only [u]; rw [h3]; norm_num
      simp only [Metric.mem_closedBall, dist_zero_right]
      nlinarith [norm_nonneg (u n)]
    · intro φ
      set y := (InnerProductSpace.toDual ℝ E).symm φ
      have hφ : ∀ v, φ v = inner ℝ y v := fun v => (InnerProductSpace.toDual_symm_apply).symm
      have hy := OMA.lp_tendsto_zero_207 y
      have hy' := (hy.comp (tendsto_add_atTop_nat 1)).const_mul (3/5 : ℝ)
      have : Tendsto (fun n => φ x + (3/5 : ℝ) * (y : ℕ → ℝ) (n+1)) atTop (𝓝 (φ x)) := by
        simpa using hy'.const_add (φ x)
      refine this.congr (fun n => ?_)
      simp only [u, map_add, map_smul, smul_eq_mul]
      rw [hφ (e (n+1)), real_inner_comm, he]
    · intro n
      rw [hux, norm_smul, hn]
      norm_num
      nlinarith
  exact hR (key.1 hL)
