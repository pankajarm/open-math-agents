import OMAStatements.S_mo_410198
import Mathlib
noncomputable def OMA.mo410198F (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![v 0 + v 1, v 0 * v 1 * (1 + v 2)]

theorem OMA.mo410198F_apply0 (v : EuclideanSpace ℝ (Fin 3)) : OMA.mo410198F v 0 = v 0 + v 1 := rfl
theorem OMA.mo410198F_apply1 (v : EuclideanSpace ℝ (Fin 3)) :
    OMA.mo410198F v 1 = v 0 * v 1 * (1 + v 2) := rfl

theorem OMA.solution : type_of% @OMA.S_mo_410198.main := by
  refine ⟨2, 3, by norm_num, OMA.mo410198F, ?_, 0, ?_, 1 / 2, by norm_num, ?_⟩
  · intro j u v huv t
    ext i
    fin_cases j
    · have h1 := huv 1 (by decide)
      have h2 := huv 2 (by decide)
      fin_cases i
      · simp only [Fin.zero_eta, OMA.mo410198F_apply0, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, h1]
        ring
      · simp only [Fin.mk_one, OMA.mo410198F_apply1, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, h1, h2]
        ring
    · have h1 := huv 0 (by decide)
      have h2 := huv 2 (by decide)
      fin_cases i
      · simp only [Fin.zero_eta, OMA.mo410198F_apply0, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, h1]
        ring
      · simp only [Fin.mk_one, OMA.mo410198F_apply1, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, h1, h2]
        ring
    · have h1 := huv 0 (by decide)
      have h2 := huv 1 (by decide)
      fin_cases i
      · simp only [Fin.zero_eta, OMA.mo410198F_apply0, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, h1, h2]
        ring
      · simp only [Fin.mk_one, OMA.mo410198F_apply1, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, h1, h2]
        ring
  · have hr : Set.range OMA.mo410198F = Set.univ := by
      refine Set.eq_univ_of_forall (fun w => ?_)
      have hs : (0 : ℝ) ≤ w 0 ^ 2 + 4 := by positivity
      obtain ⟨r, hq⟩ : ∃ r : ℝ, r ^ 2 = w 0 ^ 2 + 4 := ⟨_, Real.sq_sqrt hs⟩
      refine ⟨WithLp.toLp 2 ![(w 0 + r) / 2, (w 0 - r) / 2, -w 1 - 1], ?_⟩
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, OMA.mo410198F_apply0]
        simp
        ring
      · simp only [Fin.mk_one, OMA.mo410198F_apply1]
        simp
        linear_combination (w 1 / 4) * hq
    rw [hr, frontier_univ]
    exact Set.notMem_empty _
  · rintro ⟨ε, hε, hsub⟩
    have hmem : (WithLp.toLp 2 ![0, ε / 2] : EuclideanSpace ℝ (Fin 2)) ∈
        Metric.ball (OMA.mo410198F 0) ε := by
      rw [Metric.mem_ball, EuclideanSpace.dist_eq, Fin.sum_univ_two]
      simp only [PiLp.toLp_apply, OMA.mo410198F_apply0, OMA.mo410198F_apply1]
      simp only [WithLp.ofLp_zero, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero, mul_zero, zero_mul, Real.dist_eq, sub_zero, sq_abs]
      rw [Real.sqrt_lt' hε]
      nlinarith
    obtain ⟨v, hv, hfv⟩ := hsub hmem
    have e0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) hfv
    have e1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) hfv
    simp only [OMA.mo410198F_apply0, OMA.mo410198F_apply1] at e0 e1
    simp at e0 e1
    rw [Metric.mem_ball, dist_zero_right] at hv
    have h2 := PiLp.norm_apply_le v 2
    rw [Real.norm_eq_abs] at h2
    have h2' : 0 < 1 + v 2 := by
      have := neg_abs_le (v 2)
      linarith
    have hv1 : v 1 = - v 0 := by linarith
    rw [hv1] at e1
    have : v 0 * -v 0 * (1 + v 2) ≤ 0 := by
      have : 0 ≤ v 0 * v 0 * (1 + v 2) := mul_nonneg (mul_self_nonneg _) h2'.le
      linarith
    linarith

