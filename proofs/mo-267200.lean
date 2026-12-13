import OMAStatements.S_mo_267200
import Mathlib
-- Credit: @pankajarm

open Set

theorem x212h_cnorm (t : ℝ) : ‖(-(1 / 2 : ℂ) - Complex.I * (t : ℂ))‖ ≤ 1 / 2 + |t| := by
  refine (norm_sub_le _ _).trans ?_
  simp [Complex.norm_real]

theorem x212h_norm_b (t x : ℝ) (hx : 0 < x) :
    ‖((x : ℂ)) ^ (-(1 / 2 : ℂ) - Complex.I * (t : ℂ))‖ = (√x)⁻¹ := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp only [Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hx.le]
  congr 1; norm_num

theorem x212h_diff (t : ℝ) (k : ℝ) (hk : 0 < k) :
    ‖((k : ℂ)) ^ (-(1 / 2 : ℂ) - Complex.I * (t : ℂ)) -
      ((k + 1 : ℝ) : ℂ) ^ (-(1 / 2 : ℂ) - Complex.I * (t : ℂ))‖ ≤
      (1 + 2 * |t|) * ((√k)⁻¹ - (√(k + 1))⁻¹) := by
  set c : ℂ := -(1 / 2 : ℂ) - Complex.I * (t : ℂ) with hc
  set f : ℝ → ℂ := fun x => ((x : ℂ)) ^ c - (k : ℂ) ^ c with hf
  set f' : ℝ → ℂ := fun x => c * (x : ℂ) ^ (c - 1) with hf'
  set B : ℝ → ℝ := fun x => (1 + 2 * |t|) * ((√k)⁻¹ - (√x)⁻¹) with hB
  set B' : ℝ → ℝ := fun x => (1 + 2 * |t|) * (1 / (2 * √x) / (√x) ^ 2) with hB'
  have hder : ∀ x : ℝ, 0 < x → HasDerivAt f (f' x) x := by
    intro x hx
    have h1 : HasDerivAt (fun z : ℂ => z ^ c) (c * (x : ℂ) ^ (c - 1)) (x : ℂ) := by
      have := (hasDerivAt_id (x : ℂ)).cpow_const (c := c) (by
        simp only [id]; exact Complex.ofReal_mem_slitPlane.mpr hx)
      simpa using this
    have h2 := h1.comp_ofReal
    exact h2.sub_const _
  have hderB : ∀ x : ℝ, 0 < x → HasDerivAt B (B' x) x := by
    intro x hx
    have h1 := Real.hasDerivAt_sqrt (ne_of_gt hx)
    have h2 := (h1.inv (ne_of_gt (Real.sqrt_pos.mpr hx))).const_sub ((√k)⁻¹)
    have h3 := h2.const_mul (1 + 2 * |t|)
    refine h3.congr_deriv ?_
    simp only [hB']; ring
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := k) (b := k + 1)
    (f := f) (f' := f') (B := B) (B' := B')
    (fun x hx => (hder x (by linarith [hx.1])).continuousAt.continuousWithinAt)
    (fun x hx => (hder x (by linarith [hx.1])).hasDerivWithinAt)
    (by simp [hf, hB])
    (fun x hx => (hderB x (by linarith [hx.1])).continuousAt.continuousWithinAt)
    (fun x hx => (hderB x (by linarith [hx.1])).hasDerivWithinAt)
    (by
      intro x hx
      have hx0 : 0 < x := by linarith [hx.1]
      simp only [hf', hB']
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
      have hre : (c - 1).re = -(3 / 2 : ℝ) := by
        simp [hc]; norm_num
      rw [hre]
      have hs : 0 < √x := Real.sqrt_pos.mpr hx0
      have hsx : √x ^ 2 = x := Real.sq_sqrt hx0.le
      have e : x ^ (-(3 / 2 : ℝ)) = 2 * (1 / (2 * √x) / √x ^ 2) := by
        rw [Real.rpow_neg hx0.le, hsx]
        have : x ^ (3 / 2 : ℝ) = x * √x := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hx0.le (by norm_num)]; norm_num
        rw [this]; field_simp
      rw [e]
      have := x212h_cnorm t
      have hp : 0 ≤ 1 / (2 * √x) / √x ^ 2 := by positivity
      nlinarith)
    (show k + 1 ∈ Icc k (k + 1) from ⟨by linarith, le_rfl⟩)
  rw [norm_sub_rev]
  simpa [hf, hB] using key

noncomputable def x212h_b (t : ℝ) (n : ℕ) : ℂ := (n : ℂ) ^ (-(1 / 2 : ℂ) - Complex.I * (t : ℂ))

theorem x212h_bnorm (t : ℝ) (n : ℕ) (hn : 1 ≤ n) : ‖x212h_b t n‖ = (√(n : ℝ))⁻¹ := by
  have := x212h_norm_b t (n : ℝ) (by exact_mod_cast hn)
  rw [Complex.ofReal_natCast] at this
  exact this

theorem x212h_bdiff (t : ℝ) (k : ℕ) (hk : 1 ≤ k) :
    ‖x212h_b t k - x212h_b t (k + 1)‖ ≤
      (1 + 2 * |t|) * ((√(k : ℝ))⁻¹ - (√((k + 1 : ℕ) : ℝ))⁻¹) := by
  have := x212h_diff t (k : ℝ) (by exact_mod_cast hk)
  rw [Complex.ofReal_natCast] at this
  unfold x212h_b
  push_cast at this ⊢
  exact this

theorem x212h_sqrt_sum (N : ℕ) : ∑ n ∈ Finset.Icc 1 N, (√(n : ℝ))⁻¹ ≤ 2 * √(N : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    set a := √((N + 1 : ℕ) : ℝ) with ha
    set b := √(N : ℝ) with hb
    have ha2 : a ^ 2 = (N : ℝ) + 1 := by rw [ha, Real.sq_sqrt (by positivity)]; push_cast; ring
    have hb2 : b ^ 2 = (N : ℝ) := Real.sq_sqrt (by positivity)
    have ha0 : 0 < a := Real.sqrt_pos.mpr (by positivity)
    have hb0 : 0 ≤ b := Real.sqrt_nonneg _
    have hab : b ≤ a := Real.sqrt_le_sqrt (by push_cast; linarith)
    have : a⁻¹ ≤ 2 * (a - b) := by
      rw [inv_eq_one_div, div_le_iff₀ ha0]; nlinarith
    linarith

theorem x212h_bound1 (χ : ℕ → ℂ) (t : ℝ) (hχ : ∀ n, ‖χ n‖ ≤ 1) (N : ℕ) :
    ‖∑ n ∈ Finset.Icc 1 N, χ n * x212h_b t n‖ ≤ 2 * √(N : ℝ) := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n hn => ?_).trans (x212h_sqrt_sum N))
  rw [norm_mul, x212h_bnorm t n (Finset.mem_Icc.mp hn).1]
  have := hχ n
  have : 0 ≤ (√(n : ℝ))⁻¹ := by positivity
  nlinarith

theorem x212h_abel_id (χ : ℕ → ℂ) (t : ℝ) (m N : ℕ) (h : m ≤ N) :
    ∑ n ∈ Finset.Ioc m N, χ n * x212h_b t n =
      (∑ n ∈ Finset.Ioc m N, χ n) * x212h_b t N +
        ∑ k ∈ Finset.Ico m N, (∑ n ∈ Finset.Ioc m k, χ n) * (x212h_b t k - x212h_b t (k + 1)) := by
  induction N, h using Nat.le_induction with
  | base => simp
  | succ N hmN ih =>
    rw [Finset.sum_Ioc_succ_top hmN, Finset.sum_Ioc_succ_top hmN, Finset.sum_Ico_succ_top hmN, ih]
    ring

theorem x212h_abel_bound (χ : ℕ → ℂ) (t : ℝ) (m N : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hT : ∀ k, ‖∑ n ∈ Finset.Ioc m k, χ n‖ ≤ C) :
    ‖∑ n ∈ Finset.Ioc m N, χ n * x212h_b t n‖ ≤ C * (1 + 2 * |t|) * (√((m + 1 : ℕ) : ℝ))⁻¹ := by
  have ht : 0 ≤ |t| := abs_nonneg t
  rcases le_or_gt N m with hNm | hNm
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty, norm_zero]
    positivity
  have hR : ∀ N', m + 1 ≤ N' →
      ∑ k ∈ Finset.Ico m N', ‖(∑ n ∈ Finset.Ioc m k, χ n) * (x212h_b t k - x212h_b t (k + 1))‖ ≤
        C * (1 + 2 * |t|) * ((√((m + 1 : ℕ) : ℝ))⁻¹ - (√(N' : ℝ))⁻¹) := by
    intro N' hN'
    induction N', hN' using Nat.le_induction with
    | base => simp
    | succ N' hmN ih =>
      rw [Finset.sum_Ico_succ_top (by omega)]
      have h1 := x212h_bdiff t N' (by omega)
      have h2 := hT N'
      rw [norm_mul]
      have h3 : ‖∑ n ∈ Finset.Ioc m N', χ n‖ * ‖x212h_b t N' - x212h_b t (N' + 1)‖ ≤
          C * ((1 + 2 * |t|) * ((√(N' : ℝ))⁻¹ - (√((N' + 1 : ℕ) : ℝ))⁻¹)) :=
        mul_le_mul h2 h1 (norm_nonneg _) hC
      linarith
  rw [x212h_abel_id χ t m N hNm.le]
  refine (norm_add_le _ _).trans ?_
  have hA := hR N hNm
  have hB := (norm_sum_le (Finset.Ico m N) fun k =>
    (∑ n ∈ Finset.Ioc m k, χ n) * (x212h_b t k - x212h_b t (k + 1)))
  have hC1 : ‖(∑ n ∈ Finset.Ioc m N, χ n) * x212h_b t N‖ ≤ C * (√(N : ℝ))⁻¹ := by
    rw [norm_mul, x212h_bnorm t N (by omega)]
    exact mul_le_mul_of_nonneg_right (hT N) (by positivity)
  have hs : 0 ≤ (√(N : ℝ))⁻¹ := by positivity
  have : C * (√(N : ℝ))⁻¹ ≤ C * (1 + 2 * |t|) * (√(N : ℝ))⁻¹ := by
    have := mul_nonneg hC hs
    nlinarith
  linarith

theorem x212h_Icc_eq (N : ℕ) : Finset.Icc 1 N = Finset.Ioc 0 N := by
  ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega

theorem OMA.solution : type_of% @OMA.S_mo_267200.main := by
  intro χ M t N hM hχ hS
  have hb : ∀ n : ℕ, (n : ℂ) ^ (-(1 / 2 : ℂ) - Complex.I * (t : ℂ)) = x212h_b t n := fun n => rfl
  simp only [hb]
  have ht : 0 ≤ |t| := abs_nonneg t
  set A := M * (1 + 2 * |t|) with hAdef
  have hA0 : 0 ≤ A := by positivity
  have h1 := x212h_bound1 χ t hχ N
  have h2 : ‖∑ n ∈ Finset.Icc 1 N, χ n * x212h_b t n‖ ≤ A := by
    have := x212h_abel_bound χ t 0 N M hM (fun k => by rw [← x212h_Icc_eq]; exact hS k)
    rw [x212h_Icc_eq]
    simpa using this
  have h3 : ‖∑ n ∈ Finset.Icc 1 N, χ n * x212h_b t n‖ ≤ 4 * √A := by
    set K := ⌊A⌋₊ with hK
    have hKA : (K : ℝ) ≤ A := Nat.floor_le hA0
    have hAK : A < (K : ℝ) + 1 := Nat.lt_floor_add_one A
    have hsK : √(K : ℝ) ≤ √A := Real.sqrt_le_sqrt hKA
    have hsA : 0 ≤ √A := Real.sqrt_nonneg A
    rcases le_or_gt N K with hNK | hNK
    · have : √(N : ℝ) ≤ √(K : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hNK)
      linarith
    · rw [x212h_Icc_eq, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le K) hNK.le]
      refine (norm_add_le _ _).trans ?_
      have hhead := x212h_bound1 χ t hχ K
      rw [x212h_Icc_eq] at hhead
      have htail := x212h_abel_bound χ t K N (2 * M) (by positivity) (fun k => by
        rcases le_or_gt K k with hk | hk
        · have e := Finset.sum_Ioc_consecutive χ (Nat.zero_le K) hk
          have e2 : ∑ n ∈ Finset.Ioc K k, χ n =
              ∑ n ∈ Finset.Ioc 0 k, χ n - ∑ n ∈ Finset.Ioc 0 K, χ n := by
            rw [← e]; ring
          rw [e2]
          refine (norm_sub_le _ _).trans ?_
          have a1 := hS k
          have a2 := hS K
          rw [x212h_Icc_eq] at a1 a2
          linarith
        · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty, norm_zero]; positivity)
      have hK1 : (0 : ℝ) < √((K + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have hsq : A * (√((K + 1 : ℕ) : ℝ))⁻¹ ≤ √A := by
        rw [← div_eq_mul_inv, div_le_iff₀ hK1]
        have : √A ≤ √((K + 1 : ℕ) : ℝ) := Real.sqrt_le_sqrt (by push_cast; linarith)
        have hAA : A = √A * √A := (Real.mul_self_sqrt hA0).symm
        calc A = √A * √A := hAA
          _ ≤ √A * √((K + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left this hsA
      have : 2 * M * (1 + 2 * |t|) * (√((K + 1 : ℕ) : ℝ))⁻¹ = 2 * (A * (√((K + 1 : ℕ) : ℝ))⁻¹) := by
        rw [hAdef]; ring
      linarith
  exact le_min h1 (le_min h2 h3)
