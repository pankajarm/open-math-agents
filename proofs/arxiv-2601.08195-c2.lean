import OMAStatements.S_arxiv_2601_08195_c2
import Mathlib

namespace Ke3McKayZ2

open Filter Topology OMA.S_arxiv_2601_08195_c2

lemma tanh_lim {f : ℝ → ℝ} (hf : Tendsto f atTop atTop) :
    Tendsto (fun n => Real.sinh (f n) / Real.cosh (f n)) atTop (𝓝 1) := by
  have e : ∀ x : ℝ, Real.sinh x / Real.cosh x
      = (1 - Real.exp (-x) ^ 2) / (1 + Real.exp (-x) ^ 2) := by
    intro x
    rw [Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
    have hx := Real.exp_pos x
    field_simp
  have g : Tendsto (fun n => Real.exp (-f n)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hf
  have h2 := (tendsto_const_nhds (x := (1 : ℝ))).sub (g.pow 2)
  have h3 := (tendsto_const_nhds (x := (1 : ℝ))).add (g.pow 2)
  have h4 : Tendsto (fun n => (1 - Real.exp (-f n) ^ 2) / (1 + Real.exp (-f n) ^ 2)) atTop
      (𝓝 ((1 - 0 ^ 2) / (1 + 0 ^ 2))) := h2.div h3 (by norm_num)
  norm_num at h4
  simpa only [e] using h4

lemma facts {a n : ℝ} (ha : 0 < a) (hn : 0 < n) :
    0 < Real.sqrt n ∧ 0 < Real.sqrt (n + a) ∧ 0 < θ a n ∧ 0 < k a n ∧
    θ a n ^ 2 = Real.sqrt n * Real.sqrt (n + a) ∧
    k a n * θ a n = Real.sqrt n ∧ Real.sqrt n / k a n = θ a n := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 hn
  have ht : 0 < Real.sqrt (n + a) := Real.sqrt_pos.2 (by linarith)
  have hth : 0 < θ a n := Real.sqrt_pos.2 (mul_pos hs ht)
  have hk : 0 < k a n := Real.sqrt_pos.2 (div_pos hs ht)
  have hth2 : θ a n ^ 2 = Real.sqrt n * Real.sqrt (n + a) := Real.sq_sqrt (mul_pos hs ht).le
  have hkth : k a n * θ a n = Real.sqrt n := by
    unfold k θ
    rw [← Real.sqrt_mul (div_pos hs ht).le]
    have : Real.sqrt n / Real.sqrt (n + a) * (Real.sqrt n * Real.sqrt (n + a))
        = Real.sqrt n ^ 2 := by field_simp
    rw [this, Real.sqrt_sq hs.le]
  refine ⟨hs, ht, hth, hk, hth2, hkth, ?_⟩
  rw [← hkth]; field_simp

/-- The closed form of `exp A(n)`. -/
lemma exp_A {a n : ℝ} (ha : 0 < a) (hn : 0 < n) :
    NormedSpace.exp (A a n) =
      !![Real.cosh (θ a n), k a n * Real.sinh (θ a n);
         Real.sinh (θ a n) / k a n, Real.cosh (θ a n)] := by
  obtain ⟨hs, ht, hth, hk, hth2, hkth, hsk⟩ := facts ha hn
  set s := Real.sqrt n
  set t := Real.sqrt (n + a)
  set th := θ a n
  set kk := k a n
  let S : Matrix (Fin 2) (Fin 2) ℝ := !![s, s; th, -th]
  have hdet : IsUnit S.det := by
    simp only [S, Matrix.det_fin_two_of]
    exact (ne_of_lt (by nlinarith [mul_pos hs hth])).isUnit
  have hAS : A a n * S = S * Matrix.diagonal ![th, -th] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, S, Matrix.mul_apply, Fin.sum_univ_two, s] <;> nlinarith [hth2]
  have hA : A a n = S * Matrix.diagonal ![th, -th] * S⁻¹ := by
    rw [← hAS, Matrix.mul_nonsing_inv_cancel_right _ _ hdet]
  have hD : NormedSpace.exp (Matrix.diagonal ![th, -th])
      = Matrix.diagonal ![Real.exp th, Real.exp (-th)] := by
    rw [Matrix.exp_diagonal, Pi.exp_def]
    congr 1
    funext i; fin_cases i <;> simp [Real.exp_eq_exp_ℝ]
  rw [hA, Matrix.exp_conj _ _ ((Matrix.isUnit_iff_isUnit_det _).2 hdet), hD]
  have hES : !![Real.cosh th, kk * Real.sinh th; Real.sinh th / kk, Real.cosh th] * S
      = S * Matrix.diagonal ![Real.exp th, Real.exp (-th)] := by
    have e1 : kk * Real.sinh th * th = s * Real.sinh th := by rw [← hkth]; ring
    have e2 : Real.sinh th / kk * s = th * Real.sinh th := by rw [← hsk]; ring
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [S, Matrix.mul_apply, Fin.sum_univ_two] <;> (try rw [e1]) <;> (try rw [e2]) <;>
      rw [Real.cosh_eq, Real.sinh_eq] <;> ring
  rw [← hES, Matrix.mul_nonsing_inv_cancel_right _ _ hdet]

lemma C_eq {a n : ℝ} (ha : 0 < a) (hn : 0 < n) :
    C a n = !![Real.cosh (θ a n), k a n * Real.sinh (θ a n);
         -(Real.sinh (θ a n) / k a n), -Real.cosh (θ a n)] := by
  rw [C, exp_A ha hn]
  ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_two]

lemma theta_ge (a : ℝ) (ha : 0 < a) (n : ℝ) : Real.sqrt n ≤ θ a n := by
  have h1 : Real.sqrt n ≤ Real.sqrt (n + a) := Real.sqrt_le_sqrt (by linarith)
  have h2 : Real.sqrt n * Real.sqrt n ≤ Real.sqrt n * Real.sqrt (n + a) :=
    mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
  calc Real.sqrt n = Real.sqrt (Real.sqrt n * Real.sqrt n) :=
        (Real.sqrt_mul_self (Real.sqrt_nonneg _)).symm
    _ ≤ θ a n := Real.sqrt_le_sqrt h2

lemma theta_lim (a : ℝ) (ha : 0 < a) : Tendsto (θ a) atTop atTop :=
  tendsto_atTop_mono (theta_ge a ha) Real.tendsto_sqrt_atTop

lemma k_lim (a : ℝ) (ha : 0 < a) : Tendsto (k a) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℝ => a / (n + a)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ a tendsto_id)
  have h2 : Tendsto (fun n : ℝ => n / (n + a)) atTop (𝓝 1) := by
    have h3 := (tendsto_const_nhds (x := (1 : ℝ))).sub h1
    rw [sub_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : n + a ≠ 0 := by linarith
    field_simp; ring
  have h4 : Tendsto (fun n : ℝ => Real.sqrt (Real.sqrt (n / (n + a)))) atTop (𝓝 1) := by
    have := (Real.continuous_sqrt.comp Real.continuous_sqrt).tendsto 1
    simp only [Function.comp, Real.sqrt_one] at this
    exact this.comp h2
  refine h4.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [k, Real.sqrt_div' n (by linarith)]

lemma sqrtk_lim (a : ℝ) (ha : 0 < a) : Tendsto (fun n => Real.sqrt (k a n)) atTop (𝓝 1) := by
  have := (Real.continuous_sqrt.tendsto 1).comp (k_lim a ha)
  rw [Real.sqrt_one] at this
  exact this

end Ke3McKayZ2

open Filter Topology OMA.S_arxiv_2601_08195_c2 Ke3McKayZ2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2601_08195_c2.main := by
  intro a ha
  have hth := theta_lim a ha
  have hth2 : Tendsto (fun n => θ a n / 2) atTop atTop := hth.atTop_div_const two_pos
  have hk := k_lim a ha
  have hr := sqrtk_lim a ha
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨hs, ht, hth, hk, hth2, hkth, hsk⟩ := facts ha hn
    have hr0 : 0 < Real.sqrt (k a n) := Real.sqrt_pos.2 hk
    have hr2 : Real.sqrt (k a n) ^ 2 = k a n := Real.sq_sqrt hk.le
    set r := Real.sqrt (k a n)
    set x := θ a n / 2 with hxdef
    have hx : θ a n = 2 * x := by rw [hxdef]; ring
    have ex := Real.exp_pos x
    have hdet : (P a n).det = 1 := by
      rw [Matrix.det_fin_two]
      simp only [P, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one]
      rw [← hxdef, Real.cosh_eq, Real.sinh_eq, Real.exp_neg]
      field_simp; ring
    have hPB : P a n * B = C a n * P a n := by
      rw [C_eq ha hn, ← hr2, hx]
      have e2 : Real.exp (2 * x) = Real.exp x ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [P, B, Matrix.mul_apply, Fin.sum_univ_two, ← hxdef] <;>
        rw [Real.cosh_eq, Real.sinh_eq, Real.cosh_eq, Real.sinh_eq, Real.exp_neg, Real.exp_neg,
          e2] <;> field_simp <;> ring
    refine ⟨hdet, ?_⟩
    rw [hPB, Matrix.mul_nonsing_inv_cancel_right _ _ (by rw [hdet]; exact isUnit_one)]
  · refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    have ht := tanh_lim hth2
    fin_cases i <;> fin_cases j <;> simp only [P, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.isValue]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      obtain ⟨-, -, -, hk0, -⟩ := facts ha hn
      have := Real.sqrt_pos.2 hk0
      have := Real.cosh_pos (θ a n / 2)
      try simp only [Pi.div_apply]
      field_simp
    · have := ht.neg
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      obtain ⟨-, -, -, hk0, -⟩ := facts ha hn
      have := Real.sqrt_pos.2 hk0
      have := Real.cosh_pos (θ a n / 2)
      try simp only [Pi.div_apply]
      field_simp
    · have := ht.neg.div (hr.mul hr) (by norm_num)
      rw [mul_one, div_one] at this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      obtain ⟨-, -, -, hk0, -⟩ := facts ha hn
      have := Real.sqrt_pos.2 hk0
      have := Real.cosh_pos (θ a n / 2)
      try simp only [Pi.div_apply]
      field_simp
    · have := (tendsto_const_nhds (x := (1 : ℝ))).div (hr.mul hr) (by norm_num)
      rw [mul_one, div_one] at this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      obtain ⟨-, -, -, hk0, -⟩ := facts ha hn
      have := Real.sqrt_pos.2 hk0
      have := Real.cosh_pos (θ a n / 2)
      try simp only [Pi.div_apply]
      field_simp
  · refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    have ht := tanh_lim hth
    have key : ∀ i j : Fin 2, (fun n => ((1 / Real.cosh (θ a n)) • C a n) i j) =ᶠ[atTop]
        (fun n => ((1 / Real.cosh (θ a n)) • !![Real.cosh (θ a n), k a n * Real.sinh (θ a n);
          -(Real.sinh (θ a n) / k a n), -Real.cosh (θ a n)]) i j) := by
      intro i j
      filter_upwards [eventually_gt_atTop 0] with n hn
      rw [C_eq ha hn]
    refine Tendsto.congr' (key i j).symm ?_
    fin_cases i <;> fin_cases j <;> simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.isValue]
    · refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
      have := Real.cosh_pos (θ a n)
      try simp only [Pi.div_apply]
      field_simp
    · have := hk.mul ht
      rw [mul_one] at this
      refine this.congr' (Eventually.of_forall fun n => ?_)
      have := Real.cosh_pos (θ a n)
      try simp only [Pi.div_apply]
      field_simp
    · have := ht.neg.div hk (by norm_num)
      rw [div_one] at this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      obtain ⟨-, -, -, hk0, -⟩ := facts ha hn
      have := Real.cosh_pos (θ a n)
      try simp only [Pi.div_apply]
      field_simp
    · refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
      have := Real.cosh_pos (θ a n)
      try simp only [Pi.div_apply]
      field_simp
