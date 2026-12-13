import OMAStatements.S_mo_362493
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_362493
open scoped ENNReal

theorem OMA.mm_abs (x : ℝ) : |mazurMap x| = Real.sqrt |x| := by
  unfold mazurMap
  split_ifs <;> simp [Real.sqrt_nonneg]

theorem OMA.mm_sq (x : ℝ) : (mazurMap x) ^ 2 = |x| := by
  rw [← sq_abs, OMA.mm_abs, Real.sq_sqrt (abs_nonneg x)]

theorem OMA.inv_mm (x : ℝ) : mazurInv (mazurMap x) = x := by
  unfold mazurInv
  rw [OMA.mm_abs]
  unfold mazurMap
  have h := Real.mul_self_sqrt (abs_nonneg x)
  split_ifs with hx
  · rw [abs_of_nonneg hx] at h ⊢; linarith
  · rw [abs_of_neg (not_le.1 hx)] at h ⊢; linarith

theorem OMA.mm_inv (y : ℝ) : mazurMap (mazurInv y) = y := by
  unfold mazurMap mazurInv
  rw [abs_mul, abs_abs, ← sq, Real.sqrt_sq (abs_nonneg y)]
  rcases le_or_gt 0 y with hy | hy
  · rw [if_pos (mul_nonneg hy (abs_nonneg y)), abs_of_nonneg hy]; ring
  · rw [if_neg (by nlinarith [abs_of_neg hy]), abs_of_neg hy]; ring

theorem OMA.pq_bound (p q : ℝ) : (p - q) ^ 2 ≤ 2 * abs (p * |p| - q * |q|) := by
  rcases le_or_gt 0 p with hp | hp <;> rcases le_or_gt 0 q with hq | hq
  · rw [abs_of_nonneg hp, abs_of_nonneg hq]
    rcases le_or_gt q p with h | h
    · rw [abs_of_nonneg (by nlinarith)]; nlinarith
    · rw [abs_of_neg (by nlinarith)]; nlinarith
  · rw [abs_of_nonneg hp, abs_of_neg hq, abs_of_nonneg (by nlinarith)]; nlinarith [sq_nonneg (p + q)]
  · rw [abs_of_neg hp, abs_of_nonneg hq, abs_of_neg (by nlinarith)]; nlinarith [sq_nonneg (p + q)]
  · rw [abs_of_neg hp, abs_of_neg hq]
    rcases le_or_gt q p with h | h
    · rw [abs_of_nonneg (by nlinarith)]; nlinarith
    · rw [abs_of_neg (by nlinarith)]; nlinarith

theorem OMA.mm_lip (a b : ℝ) : (mazurMap a - mazurMap b) ^ 2 ≤ 2 * |a - b| := by
  have := OMA.pq_bound (mazurMap a) (mazurMap b)
  have ha := OMA.inv_mm a
  have hb := OMA.inv_mm b
  unfold mazurInv at ha hb
  rw [ha, hb] at this
  exact this

theorem OMA.inv_lip (y z : ℝ) : |mazurInv y - mazurInv z| ≤ |y| * |y - z| + |z| * |y - z| := by
  unfold mazurInv
  have e : y * |y| - z * |z| = y * (|y| - |z|) + |z| * (y - z) := by ring
  rw [e]
  calc abs (y * (|y| - |z|) + |z| * (y - z)) ≤ abs (y * (|y| - |z|)) + abs (|z| * (y - z)) :=
        abs_add_le _ _
    _ ≤ |y| * |y - z| + |z| * |y - z| := by
      rw [abs_mul, abs_mul, abs_abs]
      have := abs_abs_sub_abs_le_abs_sub y z
      gcongr

theorem OMA.memF (f : lp (fun _ : ℕ => ℝ) 1) : Memℓp (fun n => mazurMap (f n)) 2 := by
  apply memℓp_gen
  have hs := (lp.memℓp f).summable (p := 1) (by simp)
  have e : ∀ n, ‖mazurMap (f n)‖ ^ (2 : ℝ≥0∞).toReal = ‖f n‖ ^ (1 : ℝ≥0∞).toReal := by
    intro n
    simp only [ENNReal.toReal_ofNat, ENNReal.toReal_one, Real.rpow_one, Real.rpow_two,
      Real.norm_eq_abs, sq_abs]
    exact OMA.mm_sq _
  simp_rw [e]
  exact hs

theorem OMA.memG (g : lp (fun _ : ℕ => ℝ) 2) : Memℓp (fun n => mazurInv (g n)) 1 := by
  apply memℓp_gen
  have hs := (lp.memℓp g).summable (p := 2) (by simp)
  have e : ∀ n, ‖mazurInv (g n)‖ ^ (1 : ℝ≥0∞).toReal = ‖g n‖ ^ (2 : ℝ≥0∞).toReal := by
    intro n
    simp only [ENNReal.toReal_ofNat, ENNReal.toReal_one, Real.rpow_one, Real.rpow_two,
      Real.norm_eq_abs, mazurInv, abs_mul, abs_abs, sq]
  simp_rw [e]
  exact hs

noncomputable def OMA.Fm (f : lp (fun _ : ℕ => ℝ) 1) : lp (fun _ : ℕ => ℝ) 2 :=
  ⟨fun n => mazurMap (f n), OMA.memF f⟩

noncomputable def OMA.Gm (g : lp (fun _ : ℕ => ℝ) 2) : lp (fun _ : ℕ => ℝ) 1 :=
  ⟨fun n => mazurInv (g n), OMA.memG g⟩

theorem OMA.Fm_bound (f g : lp (fun _ : ℕ => ℝ) 1) :
    ‖OMA.Fm f - OMA.Fm g‖ ≤ Real.sqrt (2 * ‖f - g‖) := by
  apply lp.norm_le_of_forall_sum_le (by simp) (Real.sqrt_nonneg _)
  intro s
  have h1 := lp.sum_rpow_le_norm_rpow (p := 1) (by simp) (f - g) s
  simp only [ENNReal.toReal_ofNat, ENNReal.toReal_one, Real.rpow_one, Real.rpow_two] at h1 ⊢
  rw [Real.sq_sqrt (by positivity)]
  calc ∑ i ∈ s, ‖(OMA.Fm f - OMA.Fm g) i‖ ^ 2 ≤ ∑ i ∈ s, 2 * ‖(f - g) i‖ := by
        apply Finset.sum_le_sum
        intro i _
        simp only [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs, OMA.Fm]
        exact OMA.mm_lip _ _
    _ = 2 * ∑ i ∈ s, ‖(f - g) i‖ := by rw [Finset.mul_sum]
    _ ≤ 2 * ‖f - g‖ := by linarith

theorem OMA.Gm_bound (g h : lp (fun _ : ℕ => ℝ) 2) :
    ‖OMA.Gm g - OMA.Gm h‖ ≤ (‖g‖ + ‖h‖) * ‖g - h‖ := by
  have hpq : (2 : ℝ≥0∞).toReal.HolderConjugate (2 : ℝ≥0∞).toReal := by
    simpa using Real.HolderConjugate.two_two
  have c1 := lp.tsum_mul_le_mul_norm hpq g (g - h)
  have c2 := lp.tsum_mul_le_mul_norm hpq h (g - h)
  have hC : 0 ≤ (‖g‖ + ‖h‖) * ‖g - h‖ := by positivity
  apply lp.norm_le_of_forall_sum_le (by simp) hC
  intro s
  simp only [ENNReal.toReal_one, Real.rpow_one]
  have s1 : ∑ i ∈ s, ‖g i‖ * ‖(g - h) i‖ ≤ ∑' i, ‖g i‖ * ‖(g - h) i‖ :=
    c1.1.sum_le_tsum s (fun i _ => by positivity)
  have s2 : ∑ i ∈ s, ‖h i‖ * ‖(g - h) i‖ ≤ ∑' i, ‖h i‖ * ‖(g - h) i‖ :=
    c2.1.sum_le_tsum s (fun i _ => by positivity)
  calc ∑ i ∈ s, ‖(OMA.Gm g - OMA.Gm h) i‖
      ≤ ∑ i ∈ s, (‖g i‖ * ‖(g - h) i‖ + ‖h i‖ * ‖(g - h) i‖) := by
        apply Finset.sum_le_sum
        intro i _
        simp only [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs, OMA.Gm]
        exact OMA.inv_lip _ _
    _ = ∑ i ∈ s, ‖g i‖ * ‖(g - h) i‖ + ∑ i ∈ s, ‖h i‖ * ‖(g - h) i‖ := Finset.sum_add_distrib
    _ ≤ ‖g‖ * ‖g - h‖ + ‖h‖ * ‖g - h‖ := by linarith [c1.2, c2.2]
    _ = (‖g‖ + ‖h‖) * ‖g - h‖ := by ring

theorem OMA.solution : type_of% @OMA.S_mo_362493.main := by
  let E : lp (fun _ : ℕ => ℝ) 1 ≃ lp (fun _ : ℕ => ℝ) 2 :=
    { toFun := OMA.Fm
      invFun := OMA.Gm
      left_inv := fun f => by
        apply lp.ext; funext n
        exact OMA.inv_mm (f n)
      right_inv := fun g => by
        apply lp.ext; funext n
        exact OMA.mm_inv (g n) }
  have hF : Continuous OMA.Fm := by
    rw [continuous_iff_continuousAt]
    intro f
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun g => OMA.Fm_bound g f) ?_
    have : Continuous fun g : lp (fun _ : ℕ => ℝ) 1 => Real.sqrt (2 * ‖g - f‖) := by fun_prop
    simpa using this.tendsto f
  have hG : Continuous OMA.Gm := by
    rw [continuous_iff_continuousAt]
    intro h
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun g => OMA.Gm_bound g h) ?_
    have : Continuous fun g : lp (fun _ : ℕ => ℝ) 2 => (‖g‖ + ‖h‖) * ‖g - h‖ := by fun_prop
    simpa using this.tendsto h
  exact ⟨{ toEquiv := E, continuous_toFun := hF, continuous_invFun := hG },
    fun f n => rfl, fun g n => rfl⟩
