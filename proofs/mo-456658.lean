import OMAStatements.S_mo_456658

open OMA.S_mo_456658

namespace OMA_mo_456658

/-! ### Helper lemmas for `h1Inner` -/

private lemma h1Inner_zero_left (g : ℕ →₀ ℂ) : h1Inner 0 g = 0 := by
  simp [h1Inner]

private lemma h1Inner_zero_right (f : ℕ →₀ ℂ) : h1Inner f 0 = 0 := by
  simp [h1Inner]

private lemma h1Inner_add_left (f₁ f₂ g : ℕ →₀ ℂ) :
    h1Inner (f₁ + f₂) g = h1Inner f₁ g + h1Inner f₂ g := by
  unfold h1Inner
  rw [Finsupp.sum_add_index']
  · intro n; simp
  · intro n a b; simp [add_mul, mul_add]

private lemma h1Inner_add_right (f g₁ g₂ : ℕ →₀ ℂ) :
    h1Inner f (g₁ + g₂) = h1Inner f g₁ + h1Inner f g₂ := by
  unfold h1Inner
  simp only [Finsupp.coe_add, Pi.add_apply, mul_add]
  exact Finset.sum_add_distrib

private lemma star_h1Inner (f g : ℕ →₀ ℂ) : star (h1Inner f g) = h1Inner g f := by
  unfold h1Inner
  rw [Finsupp.sum_of_support_subset f (Finset.subset_union_left (s₂ := g.support)) _ (by intro _ _; simp)]
  rw [Finsupp.sum_of_support_subset g (Finset.subset_union_right (s₁ := f.support)) _ (by intro _ _; simp)]
  rw [star_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [star_mul', star_natCast, star_star]
  ring

private lemma h1Inner_self_re_eq (f : ℕ →₀ ℂ) :
    star (h1Inner f f) = h1Inner f f := star_h1Inner f f

/-! ### Part 1: Pressley-Segal 2-cocycle -/

private lemma part1_unitary (g₁ g₂ : LU1) : ‖psCocycle g₁ g₂‖ = 1 := by
  unfold psCocycle
  rw [norm_mul, norm_zpow, Circle.norm_coe, one_zpow, one_mul]
  rw [Complex.norm_exp]
  have hre : ((1 / 2 : ℂ) * (h1Inner g₂.2.2 g₁.2.2 - h1Inner g₁.2.2 g₂.2.2)).re = 0 := by
    have hconj : star (h1Inner g₂.2.2 g₁.2.2 - h1Inner g₁.2.2 g₂.2.2) =
        -(h1Inner g₂.2.2 g₁.2.2 - h1Inner g₁.2.2 g₂.2.2) := by
      rw [star_sub, star_h1Inner, star_h1Inner]; ring
    have hre0 : (h1Inner g₂.2.2 g₁.2.2 - h1Inner g₁.2.2 g₂.2.2).re = 0 := by
      have h := congrArg Complex.re hconj
      simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at h
      linarith
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hhalf, Complex.re_ofReal_mul, hre0, mul_zero]
  rw [hre, Real.exp_zero]

private lemma part1_norm (g : LU1) :
    psCocycle lu1One g = 1 ∧ psCocycle g lu1One = 1 := by
  constructor
  · simp [psCocycle, lu1One, h1Inner_zero_left, h1Inner_zero_right]
  · simp [psCocycle, lu1One, h1Inner_zero_left, h1Inner_zero_right]

private lemma part1_cocycle (g₁ g₂ g₃ : LU1) :
    psCocycle g₁ g₂ * psCocycle (lu1Mul g₁ g₂) g₃ =
      psCocycle g₁ (lu1Mul g₂ g₃) * psCocycle g₂ g₃ := by
  unfold psCocycle lu1Mul
  simp only [Circle.coe_mul, mul_zpow, zpow_add₀ (Circle.coe_ne_zero _)]
  have hexp :
      Complex.exp ((1 / 2 : ℂ) * (h1Inner g₂.2.2 g₁.2.2 - h1Inner g₁.2.2 g₂.2.2)) *
      Complex.exp ((1 / 2 : ℂ) * (h1Inner g₃.2.2 (g₁.2.2 + g₂.2.2) - h1Inner (g₁.2.2 + g₂.2.2) g₃.2.2)) =
      Complex.exp ((1 / 2 : ℂ) * (h1Inner (g₂.2.2 + g₃.2.2) g₁.2.2 - h1Inner g₁.2.2 (g₂.2.2 + g₃.2.2))) *
      Complex.exp ((1 / 2 : ℂ) * (h1Inner g₃.2.2 g₂.2.2 - h1Inner g₂.2.2 g₃.2.2)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    rw [h1Inner_add_left, h1Inner_add_right, h1Inner_add_left, h1Inner_add_right]
    ring
  calc ((g₁.1 : ℂ) ^ g₂.2.1 * Complex.exp ((1 / 2 : ℂ) * (h1Inner g₂.2.2 g₁.2.2 - h1Inner g₁.2.2 g₂.2.2))) *
        ((g₁.1 : ℂ) ^ g₃.2.1 * (g₂.1 : ℂ) ^ g₃.2.1 *
          Complex.exp ((1 / 2 : ℂ) * (h1Inner g₃.2.2 (g₁.2.2 + g₂.2.2) - h1Inner (g₁.2.2 + g₂.2.2) g₃.2.2)))
      = ((g₁.1 : ℂ) ^ g₂.2.1 * (g₁.1 : ℂ) ^ g₃.2.1 * (g₂.1 : ℂ) ^ g₃.2.1) *
          (Complex.exp ((1 / 2 : ℂ) * (h1Inner g₂.2.2 g₁.2.2 - h1Inner g₁.2.2 g₂.2.2)) *
           Complex.exp ((1 / 2 : ℂ) * (h1Inner g₃.2.2 (g₁.2.2 + g₂.2.2) - h1Inner (g₁.2.2 + g₂.2.2) g₃.2.2))) := by ring
    _ = ((g₁.1 : ℂ) ^ g₂.2.1 * (g₁.1 : ℂ) ^ g₃.2.1 * (g₂.1 : ℂ) ^ g₃.2.1) *
          (Complex.exp ((1 / 2 : ℂ) * (h1Inner (g₂.2.2 + g₃.2.2) g₁.2.2 - h1Inner g₁.2.2 (g₂.2.2 + g₃.2.2))) *
           Complex.exp ((1 / 2 : ℂ) * (h1Inner g₃.2.2 g₂.2.2 - h1Inner g₂.2.2 g₃.2.2))) := by rw [hexp]
    _ = ((g₁.1 : ℂ) ^ g₂.2.1 * (g₁.1 : ℂ) ^ g₃.2.1 *
          Complex.exp ((1 / 2 : ℂ) * (h1Inner (g₂.2.2 + g₃.2.2) g₁.2.2 - h1Inner g₁.2.2 (g₂.2.2 + g₃.2.2)))) *
        ((g₂.1 : ℂ) ^ g₃.2.1 * Complex.exp ((1 / 2 : ℂ) * (h1Inner g₃.2.2 g₂.2.2 - h1Inner g₂.2.2 g₃.2.2))) := by ring

private lemma part1_nontrivial :
    ¬ ∃ b : LU1 → ℂ, (∀ g, b g ≠ 0) ∧
      ∀ g₁ g₂, psCocycle g₁ g₂ * b (lu1Mul g₁ g₂) = b g₁ * b g₂ := by
  rintro ⟨b, hb0, hcb⟩
  let g₁ : LU1 := (-1, 0, 0)
  let g₂ : LU1 := (1, 1, 0)
  have hcomm : lu1Mul g₁ g₂ = lu1Mul g₂ g₁ := by
    simp [lu1Mul, g₁, g₂, mul_comm, add_comm]
  have h1 := hcb g₁ g₂
  have h2 := hcb g₂ g₁
  rw [← hcomm, mul_comm (b g₂) (b g₁)] at h2
  have heq : psCocycle g₁ g₂ * b (lu1Mul g₁ g₂) = psCocycle g₂ g₁ * b (lu1Mul g₁ g₂) := by
    rw [h1, h2]
  have hps : psCocycle g₁ g₂ = psCocycle g₂ g₁ := mul_right_cancel₀ (hb0 _) heq
  have h1val : psCocycle g₁ g₂ = -1 := by
    simp [psCocycle, g₁, g₂, h1Inner_zero_left]
  have h2val : psCocycle g₂ g₁ = 1 := by
    simp [psCocycle, g₁, g₂, h1Inner_zero_left]
  rw [h1val, h2val] at hps
  norm_num at hps

/-! ### Part 2: Projective unitary action on `CohFock` -/

private lemma basicAction_single (g : LU1) (p : ℤ × (ℕ →₀ ℂ)) (a : ℂ) :
    basicAction g (Finsupp.single p a) =
      (a * ((g.1 : ℂ) ^ p.1) *
        Complex.exp (-(1 / 2 : ℂ) * h1Inner g.2.2 g.2.2 - h1Inner g.2.2 p.2)) •
        Finsupp.single (p.1 + g.2.1, p.2 + g.2.2) (1 : ℂ) := by
  simp only [basicAction, Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply,
    smul_smul]
  ring_nf

private lemma part2_one : basicAction lu1One = LinearMap.id := by
  apply LinearMap.ext
  intro x
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  | single p a =>
    simp [basicAction_single, lu1One, h1Inner_zero_left]

private lemma part2_comp (g₁ g₂ : LU1) :
    (basicAction g₁).comp (basicAction g₂) = psCocycle g₁ g₂ • basicAction (lu1Mul g₁ g₂) := by
  apply LinearMap.ext
  intro x
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  | single p a =>
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, basicAction_single, map_smul, smul_smul,
      one_mul]
    have hp : (p.1 + g₂.2.1 + g₁.2.1, p.2 + g₂.2.2 + g₁.2.2) =
        (p.1 + (lu1Mul g₁ g₂).2.1, p.2 + (lu1Mul g₁ g₂).2.2) := by
      simp only [lu1Mul, Prod.mk.injEq]
      constructor <;> abel
    rw [hp]
    congr 1
    unfold psCocycle lu1Mul
    simp only [Circle.coe_mul, mul_zpow, zpow_add₀ (Circle.coe_ne_zero _)]
    have hexp :
        Complex.exp (-(1 / 2 : ℂ) * h1Inner g₂.2.2 g₂.2.2 - h1Inner g₂.2.2 p.2) *
        Complex.exp (-(1 / 2 : ℂ) * h1Inner g₁.2.2 g₁.2.2 - h1Inner g₁.2.2 (p.2 + g₂.2.2)) =
        Complex.exp ((1 / 2 : ℂ) * (h1Inner g₂.2.2 g₁.2.2 - h1Inner g₁.2.2 g₂.2.2)) *
        Complex.exp (-(1 / 2 : ℂ) * h1Inner (g₁.2.2 + g₂.2.2) (g₁.2.2 + g₂.2.2) -
          h1Inner (g₁.2.2 + g₂.2.2) p.2) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      rw [h1Inner_add_left, h1Inner_add_right, h1Inner_add_right, h1Inner_add_right, h1Inner_add_left]
      ring
    calc a * (g₂.1 : ℂ) ^ p.1 * Complex.exp (-(1 / 2 : ℂ) * h1Inner g₂.2.2 g₂.2.2 - h1Inner g₂.2.2 p.2) *
          ((g₁.1 : ℂ) ^ p.1 * (g₁.1 : ℂ) ^ g₂.2.1 *
            Complex.exp (-(1 / 2 : ℂ) * h1Inner g₁.2.2 g₁.2.2 - h1Inner g₁.2.2 (p.2 + g₂.2.2)))
        = (a * (g₁.1 : ℂ) ^ g₂.2.1 * (g₁.1 : ℂ) ^ p.1 * (g₂.1 : ℂ) ^ p.1) *
            (Complex.exp (-(1 / 2 : ℂ) * h1Inner g₂.2.2 g₂.2.2 - h1Inner g₂.2.2 p.2) *
             Complex.exp (-(1 / 2 : ℂ) * h1Inner g₁.2.2 g₁.2.2 - h1Inner g₁.2.2 (p.2 + g₂.2.2))) := by ring
      _ = (a * (g₁.1 : ℂ) ^ g₂.2.1 * (g₁.1 : ℂ) ^ p.1 * (g₂.1 : ℂ) ^ p.1) *
            (Complex.exp ((1 / 2 : ℂ) * (h1Inner g₂.2.2 g₁.2.2 - h1Inner g₁.2.2 g₂.2.2)) *
             Complex.exp (-(1 / 2 : ℂ) * h1Inner (g₁.2.2 + g₂.2.2) (g₁.2.2 + g₂.2.2) -
               h1Inner (g₁.2.2 + g₂.2.2) p.2)) := by rw [hexp]
      _ = (g₁.1 : ℂ) ^ g₂.2.1 * Complex.exp ((1 / 2 : ℂ) * (h1Inner g₂.2.2 g₁.2.2 - h1Inner g₁.2.2 g₂.2.2)) *
          (a * ((g₁.1 : ℂ) ^ p.1 * (g₂.1 : ℂ) ^ p.1) *
            Complex.exp (-(1 / 2 : ℂ) * h1Inner (g₁.2.2 + g₂.2.2) (g₁.2.2 + g₂.2.2) -
              h1Inner (g₁.2.2 + g₂.2.2) p.2)) := by ring

private lemma bargmannForm_zero_left (y : CohFock) : bargmannForm 0 y = 0 := by
  simp [bargmannForm]

private lemma bargmannForm_zero_right (x : CohFock) : bargmannForm x 0 = 0 := by
  simp [bargmannForm]

private lemma bargmannForm_add_left (x₁ x₂ y : CohFock) :
    bargmannForm (x₁ + x₂) y = bargmannForm x₁ y + bargmannForm x₂ y := by
  unfold bargmannForm
  rw [Finsupp.sum_add_index']
  · intro p; simp
  · intro p a b
    simp only [Finsupp.sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs <;> simp [add_mul]

private lemma bargmannForm_add_right (x y₁ y₂ : CohFock) :
    bargmannForm x (y₁ + y₂) = bargmannForm x y₁ + bargmannForm x y₂ := by
  unfold bargmannForm
  simp only [Finsupp.sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  change (Finsupp.sum (y₁ + y₂) fun q b => if p.1 = q.1 then star (x p) * b * Complex.exp (h1Inner p.2 q.2) else 0) =
    (Finsupp.sum y₁ fun q b => if p.1 = q.1 then star (x p) * b * Complex.exp (h1Inner p.2 q.2) else 0) +
    (Finsupp.sum y₂ fun q b => if p.1 = q.1 then star (x p) * b * Complex.exp (h1Inner p.2 q.2) else 0)
  rw [Finsupp.sum_add_index']
  · intro q; simp
  · intro q a b
    split_ifs <;> simp [mul_add, add_mul]

private lemma bargmannForm_single (p q : ℤ × (ℕ →₀ ℂ)) (a b : ℂ) :
    bargmannForm (Finsupp.single p a) (Finsupp.single q b) =
      if p.1 = q.1 then star a * b * Complex.exp (h1Inner p.2 q.2) else 0 := by
  unfold bargmannForm
  by_cases ha : a = 0
  · subst ha; simp
  · rw [Finsupp.sum_single_index (by simp)]
    by_cases hb : b = 0
    · subst hb; simp
    · rw [Finsupp.sum_single_index (by simp)]

private lemma part2_unitary (g : LU1) (x y : CohFock) :
    bargmannForm (basicAction g x) (basicAction g y) = bargmannForm x y := by
  induction x using Finsupp.induction_linear with
  | zero => simp [bargmannForm_zero_left]
  | add x₁ x₂ h₁ h₂ =>
    rw [map_add, bargmannForm_add_left, bargmannForm_add_left, h₁, h₂]
  | single p a =>
    induction y using Finsupp.induction_linear with
    | zero => simp [bargmannForm_zero_right]
    | add y₁ y₂ h₁ h₂ =>
      rw [map_add, bargmannForm_add_right, bargmannForm_add_right, h₁, h₂]
    | single q b =>
      rw [basicAction_single, basicAction_single, Finsupp.smul_single, Finsupp.smul_single,
        smul_eq_mul, smul_eq_mul, mul_one, mul_one, bargmannForm_single, bargmannForm_single]
      have hiff : p.1 + g.2.1 = q.1 + g.2.1 ↔ p.1 = q.1 := add_left_inj g.2.1
      simp only [hiff]
      split_ifs with hpq
      · rw [hpq]
        have hcirc : star ((g.1 : ℂ) ^ q.1) * ((g.1 : ℂ) ^ q.1) = 1 := by
          have h1 : star (g.1 : ℂ) * (g.1 : ℂ) = 1 := by
            rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
              Circle.norm_coe, one_pow, Complex.ofReal_one]
          rw [star_zpow₀, ← mul_zpow, h1, one_zpow]
        simp only [star_mul']
        have hstar_exp :
            star (Complex.exp (-(1 / 2 : ℂ) * h1Inner g.2.2 g.2.2 - h1Inner g.2.2 p.2)) =
              Complex.exp (-(1 / 2 : ℂ) * h1Inner g.2.2 g.2.2 - h1Inner p.2 g.2.2) := by
          rw [Complex.star_def, ← Complex.exp_conj]
          congr 1
          simp only [map_sub, map_mul, map_neg, map_div₀, map_one, map_ofNat]
          change -(1 / 2 : ℂ) * star (h1Inner g.2.2 g.2.2) - star (h1Inner g.2.2 p.2) = _
          rw [star_h1Inner, star_h1Inner]
        rw [hstar_exp]
        have hexp :
            Complex.exp (-(1 / 2 : ℂ) * h1Inner g.2.2 g.2.2 - h1Inner p.2 g.2.2) *
            Complex.exp (-(1 / 2 : ℂ) * h1Inner g.2.2 g.2.2 - h1Inner g.2.2 q.2) *
            Complex.exp (h1Inner (p.2 + g.2.2) (q.2 + g.2.2)) =
            Complex.exp (h1Inner p.2 q.2) := by
          rw [← Complex.exp_add, ← Complex.exp_add]
          congr 1
          rw [h1Inner_add_left, h1Inner_add_right, h1Inner_add_right]
          ring
        calc star a * star ((g.1 : ℂ) ^ q.1) *
              Complex.exp (-(1 / 2 : ℂ) * h1Inner g.2.2 g.2.2 - h1Inner p.2 g.2.2) *
              (b * (g.1 : ℂ) ^ q.1 *
                Complex.exp (-(1 / 2 : ℂ) * h1Inner g.2.2 g.2.2 - h1Inner g.2.2 q.2)) *
              Complex.exp (h1Inner (p.2 + g.2.2) (q.2 + g.2.2))
            = (star ((g.1 : ℂ) ^ q.1) * (g.1 : ℂ) ^ q.1) * (star a * b) *
                (Complex.exp (-(1 / 2 : ℂ) * h1Inner g.2.2 g.2.2 - h1Inner p.2 g.2.2) *
                 Complex.exp (-(1 / 2 : ℂ) * h1Inner g.2.2 g.2.2 - h1Inner g.2.2 q.2) *
                 Complex.exp (h1Inner (p.2 + g.2.2) (q.2 + g.2.2))) := by ring
          _ = star a * b * Complex.exp (h1Inner p.2 q.2) := by rw [hcirc, hexp, one_mul]
      · rfl

private lemma part2_cyclic (k : ℤ) (α : ℕ →₀ ℂ) :
    ∃ c : ℂ, c ≠ 0 ∧
      basicAction (1, k, α) (Finsupp.single (0, 0) 1) = c • Finsupp.single (k, α) 1 := by
  refine ⟨Complex.exp (-(1 / 2 : ℂ) * h1Inner α α), Complex.exp_ne_zero _, ?_⟩
  rw [basicAction_single]
  simp [h1Inner_zero_right]

/-! ### Part 3: Heisenberg oscillator algebra and irreducibility of `AlgFock` -/

private lemma opJ0_single (k : ℤ) (P : MvPolynomial ℕ ℂ) :
    opJ0 (Finsupp.single k P) = Finsupp.single k ((k : ℂ) • P) := by
  simp [opJ0]

private lemma opJNeg_single (n : ℕ) (k : ℤ) (P : MvPolynomial ℕ ℂ) :
    opJNeg n (Finsupp.single k P) = Finsupp.single k (MvPolynomial.X n * P) := by
  simp [opJNeg]

private lemma opJPos_single (n : ℕ) (k : ℤ) (P : MvPolynomial ℕ ℂ) :
    opJPos n (Finsupp.single k P) = Finsupp.single k (((n + 1 : ℕ) : ℂ) • MvPolynomial.pderiv n P) := by
  simp [opJPos]

private lemma opShift_single (w k : ℤ) (P : MvPolynomial ℕ ℂ) :
    opShift w (Finsupp.single k P) = Finsupp.single (k + w) P := by
  simp [opShift]

private lemma part3_comm_pos_neg (m n : ℕ) :
    (opJPos m).comp (opJNeg n) - (opJNeg n).comp (opJPos m) =
      (if m = n then ((m + 1 : ℕ) : ℂ) else 0) • LinearMap.id := by
  apply LinearMap.ext
  intro x
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  | single k P =>
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
      opJPos_single, opJNeg_single, Finsupp.smul_single]
    rw [← Finsupp.single_sub]
    congr 1
    rw [Derivation.leibniz, MvPolynomial.pderiv_X, smul_add, smul_eq_mul, smul_eq_mul,
      Algebra.mul_smul_comm]
    split_ifs with hmn
    · subst hmn
      simp only [Pi.single_eq_same, mul_one, add_sub_cancel_left]
    · simp only [Pi.single_eq_of_ne (Ne.symm hmn), mul_zero, smul_zero, add_zero, sub_self,
        zero_smul]

private lemma part3_comm_pos_pos (m n : ℕ) :
    (opJPos m).comp (opJPos n) = (opJPos n).comp (opJPos m) := by
  apply LinearMap.ext
  intro x
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  | single k P =>
    simp only [LinearMap.comp_apply, opJPos_single]
    congr 1
    have hcomm : MvPolynomial.pderiv m (MvPolynomial.pderiv n P) =
        MvPolynomial.pderiv n (MvPolynomial.pderiv m P) := by
      ext s
      simp only [MvPolynomial.coeff_pderiv]
      rw [add_right_comm s (Finsupp.single m 1) (Finsupp.single n 1)]
      by_cases hmn : m = n
      · subst hmn; rfl
      · simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne hmn,
          Finsupp.single_eq_of_ne (Ne.symm hmn), add_zero]
        ring
    rw [Derivation.map_smul, Derivation.map_smul, smul_comm, hcomm]

private lemma part3_comm_neg_neg (m n : ℕ) :
    (opJNeg m).comp (opJNeg n) = (opJNeg n).comp (opJNeg m) := by
  apply LinearMap.ext
  intro x
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  | single k P =>
    simp only [LinearMap.comp_apply, opJNeg_single]
    congr 1
    ring

private lemma part3_comm_J0_shift (w : ℤ) :
    opJ0.comp (opShift w) - (opShift w).comp opJ0 = (w : ℂ) • opShift w := by
  apply LinearMap.ext
  intro x
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  | single k P =>
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      opJ0_single, opShift_single, Finsupp.smul_single]
    rw [← Finsupp.single_sub]
    congr 1
    rw [Int.cast_add, add_smul, add_sub_cancel_left]

private lemma opJ0_sub_smul_apply (c : ℤ) (x : AlgFock) (j : ℤ) :
    (opJ0 x - (c : ℂ) • x) j = ((j - c : ℤ) : ℂ) • x j := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ =>
    simp only [map_add, smul_add, add_sub_add_comm, Finsupp.add_apply, h₁, h₂, smul_add]
  | single k P =>
    simp only [opJ0_single, Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.single_apply]
    split_ifs with hkj
    · subst hkj; rw [Int.cast_sub, sub_smul]
    · simp

private lemma single_mem_of_mem_J0 {W : Submodule ℂ AlgFock}
    (hJ0 : ∀ x ∈ W, opJ0 x ∈ W) {x : AlgFock} (hx : x ∈ W) (k : ℤ) :
    Finsupp.single k (x k) ∈ W := by
  -- Eliminate all j ∈ x.support \ {k} by applying (opJ0 - j • id)
  have hprod : ∀ (S : Finset ℤ) (y : AlgFock), y ∈ W →
      (∀ j ∈ y.support, j = k ∨ j ∈ S) → k ∉ S →
      Finsupp.single k (y k) ∈ W := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro y hy hsupp _
      have hyk : y = Finsupp.single k (y k) := by
        apply Finsupp.ext; intro j
        by_cases hj : j = k
        · subst hj; simp
        · rw [Finsupp.single_eq_of_ne hj]
          by_contra hne
          have hmem : j ∈ y.support := Finsupp.mem_support_iff.mpr hne
          rcases hsupp j hmem with rfl | hmem'
          · exact hj rfl
          · exact Finset.notMem_empty j hmem'
      rwa [← hyk]
    | @insert a S' ha ih =>
      intro y hy hsupp hkS
      have hka : k ≠ a := fun h => hkS (h ▸ Finset.mem_insert_self a S')
      have hkS' : k ∉ S' := fun h => hkS (Finset.mem_insert_of_mem h)
      let z : AlgFock := opJ0 y - (a : ℂ) • y
      have hzW : z ∈ W := W.sub_mem (hJ0 y hy) (W.smul_mem _ hy)
      have hzsupp : ∀ j ∈ z.support, j = k ∨ j ∈ S' := by
        intro j hj
        rw [Finsupp.mem_support_iff, opJ0_sub_smul_apply] at hj
        have hja : j ≠ a := by
          intro h; subst h; simp at hj
        have hjy : j ∈ y.support := by
          rw [Finsupp.mem_support_iff]
          intro h0; rw [h0, smul_zero] at hj; exact hj rfl
        rcases hsupp j hjy with rfl | hmem
        · exact Or.inl rfl
        · exact Or.inr ((Finset.mem_insert.mp hmem).resolve_left hja)
      have hzk : Finsupp.single k (z k) ∈ W := ih z hzW hzsupp hkS'
      rw [opJ0_sub_smul_apply, ← Finsupp.smul_single] at hzk
      have hne : ((k - a : ℤ) : ℂ) ≠ 0 := by
        exact_mod_cast sub_ne_zero.mpr hka
      have h1 := W.smul_mem (((k - a : ℤ) : ℂ)⁻¹) hzk
      rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at h1
  exact hprod (x.support.erase k) x hx
    (fun j hj => by
      by_cases hjk : j = k
      · exact Or.inl hjk
      · exact Or.inr (Finset.mem_erase.mpr ⟨hjk, hj⟩))
    (Finset.notMem_erase k x.support)

private lemma single_one_mem_of_poly {W : Submodule ℂ AlgFock}
    (hJPos : ∀ n : ℕ, ∀ x ∈ W, opJPos n x ∈ W) {k : ℤ} :
    ∀ (d : ℕ) (P : MvPolynomial ℕ ℂ), P ≠ 0 → P.totalDegree ≤ d →
      Finsupp.single k P ∈ W → Finsupp.single k 1 ∈ W := by
  intro d
  induction d with
  | zero =>
    intro P hP hdeg hmem
    have hconst : P = MvPolynomial.C (MvPolynomial.coeff 0 P) := by
      ext m
      by_cases hm : m = 0
      · subst hm; simp
      · rw [MvPolynomial.coeff_C, if_neg (Ne.symm hm)]
        by_contra hne
        have hle : m.sum (fun _ e => e) ≤ P.totalDegree :=
          Finset.le_sup (f := fun s : ℕ →₀ ℕ => s.sum fun _ e => e)
            (MvPolynomial.mem_support_iff.mpr hne)
        have hsum0 : m.sum (fun _ e => e) = 0 := by omega
        apply hm
        ext n
        by_contra hn
        have hmemn : n ∈ m.support := Finsupp.mem_support_iff.mpr hn
        have hle1 : m n ≤ m.sum (fun _ e => e) :=
          Finset.single_le_sum (f := fun i => m i) (fun _ _ => Nat.zero_le _) hmemn
        simp only [Finsupp.coe_zero, Pi.zero_apply] at hn ⊢
        omega
    have hc0 : MvPolynomial.coeff 0 P ≠ 0 := by
      intro h0; apply hP; rw [hconst, h0, map_zero]
    rw [hconst, show MvPolynomial.C (MvPolynomial.coeff 0 P) = (MvPolynomial.coeff 0 P) • (1 : MvPolynomial ℕ ℂ) by
      simp [Algebra.smul_def]] at hmem
    rw [← Finsupp.smul_single] at hmem
    have h1 := W.smul_mem (MvPolynomial.coeff 0 P)⁻¹ hmem
    rwa [smul_smul, inv_mul_cancel₀ hc0, one_smul] at h1
  | succ d ih =>
    intro P hP hdeg hmem
    by_cases hle : P.totalDegree ≤ d
    · exact ih P hP hle hmem
    · have hgt : 0 < P.totalDegree := by omega
      -- Find a monomial m ∈ P.support with positive degree, hence some variable n with m n > 0
      have hex : ∃ m ∈ P.support, 0 < m.sum (fun _ e => e) := by
        by_contra hall
        push_neg at hall
        have h0 : P.totalDegree = 0 := by
          unfold MvPolynomial.totalDegree
          exact Nat.eq_zero_of_le_zero (Finset.sup_le hall)
        omega
      rcases hex with ⟨m, hm, hmsum⟩
      have hexn : ∃ n ∈ m.support, 0 < m n := by
        by_contra hall
        push_neg at hall
        have h0 : m.sum (fun _ e => e) = 0 := by
          apply Finset.sum_eq_zero
          intro n hn
          exact Nat.eq_zero_of_le_zero (hall n hn)
        omega
      rcases hexn with ⟨n, hn, hmn⟩
      let Q : MvPolynomial ℕ ℂ := MvPolynomial.pderiv n P
      have hQne : Q ≠ 0 := by
        intro hQ0
        have hc := congrArg (MvPolynomial.coeff (m - Finsupp.single n 1)) hQ0
        rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_pderiv] at hc
        have hadd : m - Finsupp.single n 1 + Finsupp.single n 1 = m := by
          ext i
          simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
            Finsupp.single_apply]
          split_ifs with hni
          · subst hni; omega
          · omega
        rw [hadd] at hc
        have hcm : MvPolynomial.coeff m P ≠ 0 := MvPolynomial.mem_support_iff.mp hm
        have hcast : ((m n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hval : (((m - Finsupp.single n 1 : ℕ →₀ ℕ) n : ℂ) + 1) = (m n : ℂ) := by
          exact_mod_cast (by simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same]; omega :
            ((m - Finsupp.single n 1 : ℕ →₀ ℕ) n) + 1 = m n)
        rw [hval] at hc
        exact mul_ne_zero hcm hcast hc
      have hQdeg : Q.totalDegree ≤ d := by
        unfold MvPolynomial.totalDegree
        rw [Finset.sup_le_iff]
        intro s hs
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hs
        have hne : MvPolynomial.coeff (s + Finsupp.single n 1) P ≠ 0 :=
          fun h0 => hs (by rw [h0, zero_mul])
        have hleP : (s + Finsupp.single n 1).sum (fun _ e => e) ≤ P.totalDegree :=
          Finset.le_sup (f := fun t : ℕ →₀ ℕ => t.sum fun _ e => e)
            (MvPolynomial.mem_support_iff.mpr hne)
        have hsumadd : (s + Finsupp.single n 1).sum (fun _ e => e) = s.sum (fun _ e => e) + 1 := by
          rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
        omega
      have hQmem : Finsupp.single k Q ∈ W := by
        have h1 := hJPos n _ hmem
        rw [opJPos_single, ← Finsupp.smul_single] at h1
        have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
        have h2 := W.smul_mem (((n + 1 : ℕ) : ℂ)⁻¹) h1
        rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at h2
      exact ih Q hQne hQdeg hQmem

private lemma part3_irred (W : Submodule ℂ AlgFock)
    (hW : W ≠ ⊥)
    (hJ0 : ∀ x ∈ W, opJ0 x ∈ W)
    (hJNeg : ∀ n : ℕ, ∀ x ∈ W, opJNeg n x ∈ W)
    (hJPos : ∀ n : ℕ, ∀ x ∈ W, opJPos n x ∈ W)
    (hShift : ∀ w : ℤ, ∀ x ∈ W, opShift w x ∈ W) :
    W = ⊤ := by
  have hex : ∃ x ∈ W, x ≠ 0 := by
    by_contra hall
    push_neg at hall
    apply hW
    rw [eq_bot_iff]
    intro x hx
    exact hall x hx
  rcases hex with ⟨x, hxW, hx0⟩
  have hexk : ∃ k : ℤ, x k ≠ 0 := by
    by_contra hall; push_neg at hall
    exact hx0 (Finsupp.ext hall)
  rcases hexk with ⟨k₀, hk₀⟩
  have hsingle0 : Finsupp.single k₀ (x k₀) ∈ W := single_mem_of_mem_J0 hJ0 hxW k₀
  have h1k₀ : Finsupp.single k₀ 1 ∈ W :=
    single_one_mem_of_poly hJPos (x k₀).totalDegree (x k₀) hk₀ le_rfl hsingle0
  have h1all : ∀ k : ℤ, Finsupp.single k 1 ∈ W := by
    intro k
    have h := hShift (k - k₀) _ h1k₀
    rw [opShift_single, add_sub_cancel] at h
    exact h
  have hpoly : ∀ (k : ℤ) (P : MvPolynomial ℕ ℂ), Finsupp.single k P ∈ W := by
    intro k P
    induction P using MvPolynomial.induction_on with
    | C a =>
      have h := W.smul_mem a (h1all k)
      rw [Finsupp.smul_single] at h
      simpa [Algebra.smul_def] using h
    | add p q hp hq =>
      rw [Finsupp.single_add]
      exact W.add_mem hp hq
    | mul_X p n hp =>
      have h := hJNeg n _ hp
      rw [opJNeg_single, mul_comm] at h
      exact h
  rw [eq_top_iff]
  intro y hy
  clear hy
  induction y using Finsupp.induction_linear with
  | zero => exact W.zero_mem
  | add y₁ y₂ h₁ h₂ => exact W.add_mem h₁ h₂
  | single k P => exact hpoly k P

/-! ### Part 4: Boson-Fermion correspondence -/

-- Finite-window Maya diagram ↔ partition bijection.
-- For fixed k : ℤ and E : ℕ, let M = E + k.natAbs + 1.
-- Any (A, B) with (∑ a ∈ A, a) + (∑ b ∈ B, (b + 1)) = E satisfies A ⊆ range M and B ⊆ range M.
-- Map (A, B) to S = A.image Int.ofNat ∪ (range M \ B).image (fun b => -(b : ℤ) - 1) ⊆ Ico (-M) M,
-- which has cardinality N = (M + k).toNat and sum E - M*(M+1)/2.
-- Sorting S in decreasing order gives s_0 > s_1 > ... > s_{N-1} ≥ -M.
-- Setting λ_i = (s_i - (k - 1 - i)).toNat gives a weakly decreasing list of N nats
-- with sum E - k*(k-1)/2, whose positive entries form a Finsupp μ : ℕ →₀ ℕ with
-- ∑ (n+1) * μ n = E - k*(k-1)/2.

private def mayaOf (M : ℕ) (p : Finset ℕ × Finset ℕ) : Finset ℤ :=
  p.1.image (fun a : ℕ => (a : ℤ)) ∪
    (Finset.range M \ p.2).image (fun b : ℕ => -(b : ℤ) - 1)

private def invMaya (M : ℕ) (S : Finset ℤ) : Finset ℕ × Finset ℕ :=
  ((Finset.range M).filter (fun a : ℕ => (a : ℤ) ∈ S),
   (Finset.range M).filter (fun b : ℕ => -(b : ℤ) - 1 ∉ S))

private lemma maya_left_inv (M : ℕ) (p : Finset ℕ × Finset ℕ)
    (h1 : p.1 ⊆ Finset.range M) (h2 : p.2 ⊆ Finset.range M) :
    invMaya M (mayaOf M p) = p := by
  unfold invMaya
  apply Prod.ext
  · apply Finset.ext; intro a
    rw [Finset.mem_filter]
    simp only [mayaOf, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff]
    constructor
    · rintro ⟨_, ⟨a', ha', h⟩ | ⟨b', _, h⟩⟩
      · have : a' = a := Int.ofNat.inj h; rwa [← this]
      · omega
    · intro ha
      exact ⟨h1 ha, Or.inl ⟨a, ha, rfl⟩⟩
  · apply Finset.ext; intro a
    rw [Finset.mem_filter]
    simp only [mayaOf, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff]
    constructor
    · rintro ⟨ha, hnot⟩
      by_contra hna
      apply hnot
      exact Or.inr ⟨a, ⟨ha, hna⟩, rfl⟩
    · intro ha
      refine ⟨h2 ha, ?_⟩
      rintro (⟨a', _, h⟩ | ⟨b', ⟨_, hnb⟩, h⟩)
      · omega
      · have : b' = a := by omega
        exact hnb (this ▸ ha)

private lemma maya_right_inv (M : ℕ) (S : Finset ℤ)
    (hS : S ⊆ Finset.Ico (-(M : ℤ)) (M : ℤ)) :
    mayaOf M (invMaya M S) = S := by
  ext z
  simp only [mayaOf, invMaya, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_sdiff, Finset.mem_range]
  constructor
  · rintro (⟨a, ⟨_, haS⟩, rfl⟩ | ⟨b, ⟨hbM, hnot⟩, rfl⟩)
    · exact haS
    · by_contra hnb
      exact hnot ⟨hbM, hnb⟩
  · intro hzS
    have hzI := Finset.mem_Ico.mp (hS hzS)
    by_cases hz0 : 0 ≤ z
    · left
      refine ⟨z.toNat, ⟨?_, ?_⟩, Int.toNat_of_nonneg hz0⟩
      · omega
      · rwa [Int.toNat_of_nonneg hz0]
    · right
      refine ⟨(-z - 1).toNat, ⟨?_, ?_⟩, ?_⟩
      · omega
      · intro h
        apply h.2
        have heq : -(((-z - 1).toNat : ℤ)) - 1 = z := by omega
        rwa [heq]
      · omega

private lemma maya_card (M : ℕ) (p : Finset ℕ × Finset ℕ) (h2 : p.2 ⊆ Finset.range M) :
    ((mayaOf M p).card : ℤ) = (M : ℤ) + ((p.1.card : ℤ) - (p.2.card : ℤ)) := by
  have hdisj : Disjoint (p.1.image (fun a : ℕ => (a : ℤ)))
      ((Finset.range M \ p.2).image (fun b : ℕ => -(b : ℤ) - 1)) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rcases Finset.mem_image.mp hz1 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hz2 with ⟨b, _, h⟩
    omega
  rw [mayaOf, Finset.card_union_of_disjoint hdisj]
  have hc1 : (p.1.image (fun a : ℕ => (a : ℤ))).card = p.1.card :=
    Finset.card_image_of_injective _ (fun _ _ h => Int.ofNat.inj h)
  have hc2 : ((Finset.range M \ p.2).image (fun b : ℕ => -(b : ℤ) - 1)).card =
      (Finset.range M \ p.2).card :=
    Finset.card_image_of_injective _ (fun _ _ h => by omega)
  rw [hc1, hc2, Finset.card_sdiff_of_subset h2, Finset.card_range]
  have hle : p.2.card ≤ M := by
    calc p.2.card ≤ (Finset.range M).card := Finset.card_le_card h2
      _ = M := Finset.card_range M
  omega

private lemma sum_range_succ_int (M : ℕ) :
    (∑ b ∈ Finset.range M, ((b : ℤ) + 1)) = (M : ℤ) * ((M : ℤ) + 1) / 2 := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have h2 : (2 : ℤ) ∣ (m : ℤ) * ((m : ℤ) + 1) := by
      rcases Int.even_or_odd (m : ℤ) with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact ⟨r * ((m : ℤ) + 1), by rw [hr]; ring⟩
      · exact ⟨(m : ℤ) * (r + 1), by rw [hr]; ring⟩
    have h2' : (2 : ℤ) ∣ ((m : ℤ) + 1) * ((m : ℤ) + 1 + 1) := by
      rcases Int.even_or_odd ((m : ℤ) + 1) with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact ⟨r * ((m : ℤ) + 1 + 1), by rw [hr]; ring⟩
      · exact ⟨((m : ℤ) + 1) * (r + 1), by rw [hr]; ring⟩
    have hm1 := Int.mul_ediv_cancel' h2
    have hm2 := Int.mul_ediv_cancel' h2'
    push_cast at hm2 ⊢
    linarith

private lemma maya_sum (M : ℕ) (p : Finset ℕ × Finset ℕ) (h2 : p.2 ⊆ Finset.range M) :
    (∑ z ∈ mayaOf M p, z) =
      (((∑ a ∈ p.1, a) + (∑ b ∈ p.2, (b + 1)) : ℕ) : ℤ) - (M : ℤ) * ((M : ℤ) + 1) / 2 := by
  have hdisj : Disjoint (p.1.image (fun a : ℕ => (a : ℤ)))
      ((Finset.range M \ p.2).image (fun b : ℕ => -(b : ℤ) - 1)) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rcases Finset.mem_image.mp hz1 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hz2 with ⟨b, _, h⟩
    omega
  rw [mayaOf, Finset.sum_union hdisj]
  rw [Finset.sum_image (g := fun a : ℕ => (a : ℤ)) (fun _ _ _ _ h => Int.ofNat.inj h)]
  rw [Finset.sum_image (g := fun b : ℕ => -(b : ℤ) - 1) (fun x _ y _ h => by dsimp only at h; omega)]
  have hsdiff : (∑ b ∈ Finset.range M \ p.2, (-(b : ℤ) - 1)) +
      (∑ b ∈ p.2, (-(b : ℤ) - 1)) = ∑ b ∈ Finset.range M, (-(b : ℤ) - 1) :=
    Finset.sum_sdiff h2
  have hneg : ∀ s : Finset ℕ, (∑ b ∈ s, (-(b : ℤ) - 1)) = -(∑ b ∈ s, ((b : ℤ) + 1)) := by
    intro s
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [hneg]
  rw [hneg, hneg, hneg] at hsdiff
  rw [sum_range_succ_int] at hsdiff
  push_cast
  linarith

-- Bijection between { S : Finset ℤ | S ⊆ Ico (-M) M ∧ S.card = N ∧ S.sum id = target }
-- and { μ : ℕ →₀ ℕ | μ.sum (fun n m => (n + 1) * m) = W }
-- where N = M + k, W = target + M*(M+1)/2 - k*(k-1)/2 = E - k*(k-1)/2.
-- Given S of card N, sort S descending as s_0 > s_1 > ... > s_{N-1}.
-- Define μ from the multiset of positive values of (s_i - (k - 1 - i)).toNat.
-- Conversely, given μ with ∑ (n+1)*μ(n) = W ≤ E < M ≤ N + ... wait:
-- How many nonzero parts can μ have? At most W ≤ E < M!
-- Wait: we need the number of parts of μ (i.e. μ.sum (fun _ m => m)) to be ≤ N = M + k!
-- Since M = E + k.natAbs + 1, we have N = M + k ≥ E + 1 > E ≥ W ≥ ∑ μ(n)!
-- Wait: what if k*(k-1)/2 is negative? No, k*(k-1) ≥ 0 for all k : ℤ!
-- So W = E - k*(k-1)/2 ≤ E < M + k = N!
-- Therefore EVERY μ with ∑ (n+1)*μ(n) = W has total number of parts ≤ W ≤ E < N!
-- So padding the sorted descending list of parts of μ with zeros to length N gives a weakly
-- decreasing list λ_0 ≥ λ_1 ≥ ... ≥ λ_{N-1} ≥ 0 of length N with ∑ λ_i = W and λ_0 ≤ W ≤ E < M!
-- Then s_i = (λ_i : ℤ) + (k - 1 - i) is strictly decreasing:
--   - s_0 = λ_0 + k - 1 ≤ E + k - 1 < M (since M = E + k.natAbs + 1),
--   - s_{N-1} = λ_{N-1} + k - 1 - (N - 1) = λ_{N-1} - M ≥ -M!
-- So {s_0, ..., s_{N-1}} ⊆ Ico (-M) M!

private def muToDescList (μ : ℕ →₀ ℕ) : List ℕ :=
  (μ.support.sort (· ≥ ·)).flatMap fun n => List.replicate (μ n) (n + 1)

private noncomputable def descListToMu (L : List ℕ) : ℕ →₀ ℕ :=
  L.foldr (fun x acc => if x = 0 then acc else acc + Finsupp.single (x - 1) 1) 0

private lemma descListToMu_append (L₁ L₂ : List ℕ) :
    descListToMu (L₁ ++ L₂) = descListToMu L₁ + descListToMu L₂ := by
  induction L₁ with
  | nil => simp [descListToMu]
  | cons a t ih =>
    simp only [List.cons_append, descListToMu, List.foldr_cons] at ih ⊢
    split_ifs <;> [exact ih; (rw [ih]; abel)]

private lemma descListToMu_replicate_zero (n : ℕ) :
    descListToMu (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [descListToMu, List.replicate_succ, List.foldr_cons, ↓reduceIte]
    exact ih

private lemma descListToMu_replicate_succ (m n : ℕ) :
    descListToMu (List.replicate m (n + 1)) = Finsupp.single n m := by
  induction m with
  | zero => simp [descListToMu]
  | succ r ih =>
    simp only [List.replicate_succ, descListToMu, List.foldr_cons, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at ih ⊢
    rw [ih, add_comm, ← Finsupp.single_add]
    congr 1; omega

private lemma descListToMu_muToDescList (μ : ℕ →₀ ℕ) :
    descListToMu (muToDescList μ) = μ := by
  unfold muToDescList
  have hfold : ∀ (L : List ℕ), L.Nodup →
      descListToMu (L.flatMap fun n => List.replicate (μ n) (n + 1)) =
        ∑ n ∈ L.toFinset, Finsupp.single n (μ n) := by
    intro L hnd
    induction L with
    | nil => simp [descListToMu]
    | cons a t ih =>
      rw [List.nodup_cons] at hnd
      rw [List.flatMap_cons, descListToMu_append, descListToMu_replicate_succ, ih hnd.2,
        List.toFinset_cons, Finset.sum_insert (by simpa using hnd.1)]
  rw [hfold _ (Finset.sort_nodup _ _)]
  have htoF : (μ.support.sort (· ≥ ·)).toFinset = μ.support := by
    ext n; simp [Finset.mem_sort]
  rw [htoF]
  ext n
  rw [Finsupp.finset_sum_apply]
  by_cases hn : n ∈ μ.support
  · rw [Finset.sum_eq_single n]
    · simp
    · intro b _ hbn; simp [Finsupp.single_eq_of_ne hbn.symm]
    · intro h; exact absurd hn h
  · rw [Finsupp.notMem_support_iff.mp hn]
    apply Finset.sum_eq_zero
    intro b hb
    have hbn : n ≠ b := fun h => hn (h ▸ hb)
    simp [Finsupp.single_eq_of_ne hbn]

private lemma muToDescList_sum (μ : ℕ →₀ ℕ) :
    (muToDescList μ).sum = μ.sum (fun n m => (n + 1) * m) := by
  unfold muToDescList
  have hsum : ∀ (L : List ℕ), L.Nodup →
      (L.flatMap fun n => List.replicate (μ n) (n + 1)).sum =
        ∑ n ∈ L.toFinset, (n + 1) * μ n := by
    intro L hnd
    induction L with
    | nil => simp
    | cons a t ih =>
      rw [List.nodup_cons] at hnd
      rw [List.flatMap_cons, List.sum_append, List.sum_replicate, smul_eq_mul, mul_comm,
        ih hnd.2, List.toFinset_cons, Finset.sum_insert (by simpa using hnd.1)]
  rw [hsum _ (Finset.sort_nodup _ _)]
  have htoF : (μ.support.sort (· ≥ ·)).toFinset = μ.support := by
    ext n; simp [Finset.mem_sort]
  rw [htoF, Finsupp.sum]

private lemma muToDescList_length_le_sum (μ : ℕ →₀ ℕ) :
    (muToDescList μ).length ≤ (muToDescList μ).sum := by
  have hpos : ∀ x ∈ muToDescList μ, 1 ≤ x := by
    intro x hx
    simp only [muToDescList, List.mem_flatMap, List.mem_replicate] at hx
    rcases hx with ⟨n, _, _, rfl⟩
    omega
  generalize muToDescList μ = L at hpos ⊢
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, List.sum_cons]
    have ha : 1 ≤ a := hpos a List.mem_cons_self
    have ht : t.length ≤ t.sum := ih (fun x hx => hpos x (List.mem_cons_of_mem a hx))
    omega

private lemma muToDescList_pairwise (μ : ℕ →₀ ℕ) :
    (muToDescList μ).Pairwise (· ≥ ·) := by
  unfold muToDescList
  have hsort : (μ.support.sort (· ≥ ·)).Pairwise (· ≥ ·) :=
    Finset.pairwise_sort μ.support (· ≥ ·)
  generalize μ.support.sort (· ≥ ·) = L at hsort ⊢
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.pairwise_cons] at hsort
    rw [List.flatMap_cons, List.pairwise_append]
    refine ⟨?_, ih hsort.2, ?_⟩
    · rw [List.pairwise_replicate]
      exact Or.inr le_rfl
    · intro x hx y hy
      rw [List.mem_replicate] at hx
      rw [List.mem_flatMap] at hy
      rcases hx with ⟨_, rfl⟩
      rcases hy with ⟨b, hb, hy'⟩
      rw [List.mem_replicate] at hy'
      rcases hy' with ⟨_, rfl⟩
      have hab : a ≥ b := hsort.1 b hb
      omega

private lemma descListToMu_sum (L : List ℕ) :
    (descListToMu L).sum (fun n m => (n + 1) * m) = L.sum := by
  induction L with
  | nil => simp [descListToMu]
  | cons a t ih =>
    simp only [descListToMu, List.foldr_cons, List.sum_cons] at ih ⊢
    split_ifs with ha
    · subst ha; simp [ih]
    · rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)]
      rw [Finsupp.sum_single_index (by simp), mul_one, ih]
      omega

private lemma muToDescList_descListToMu (L : List ℕ)
    (hpair : L.Pairwise (· ≥ ·)) (hpos : ∀ x ∈ L, 0 < x) :
    muToDescList (descListToMu L) = L := by
  -- Both lists are sorted descending (≥) and have the same count of every element
  have h1 : (muToDescList (descListToMu L)).Pairwise (· ≥ ·) := muToDescList_pairwise _
  -- Show both have the same count of every x : ℕ
  have hcnt : ∀ x : ℕ, (muToDescList (descListToMu L)).count x = L.count x := by
    intro x
    have hmu_cnt : ∀ (μ : ℕ →₀ ℕ) (x : ℕ), (muToDescList μ).count x =
        if x = 0 then 0 else μ (x - 1) := by
      intro μ x
      unfold muToDescList
      have hflat : ∀ (M : List ℕ), M.Nodup →
          (M.flatMap fun n => List.replicate (μ n) (n + 1)).count x =
            if x = 0 then 0 else if x - 1 ∈ M then μ (x - 1) else 0 := by
        intro M hnd
        induction M with
        | nil => simp
        | cons a t ih =>
          rw [List.nodup_cons] at hnd
          rw [List.flatMap_cons, List.count_append, ih hnd.2]
          by_cases hx0 : x = 0
          · subst hx0
            simp [List.count_replicate]
          · simp only [hx0, ↓reduceIte, List.mem_cons]
            by_cases hxa : x - 1 = a
            · have hx1 : x = a + 1 := by omega
              subst hx1
              have hnot : a ∉ t := hnd.1
              simp [List.count_replicate, hnot]
            · have hne : a + 1 ≠ x := by omega
              simp [List.count_replicate, hne, hxa]
      rw [hflat _ (Finset.sort_nodup _ _)]
      split_ifs with hx0 hmem
      · rfl
      · rfl
      · simp only [Finset.mem_sort, Finsupp.mem_support_iff, not_not] at hmem
        exact hmem.symm
    rw [hmu_cnt]
    by_cases hx0 : x = 0
    · subst hx0
      simp only [↓reduceIte]
      symm
      rw [List.count_eq_zero]
      intro h0; exact Nat.lt_irrefl 0 (hpos 0 h0)
    · simp only [hx0, ↓reduceIte]
      have hdesc : ∀ (L' : List ℕ), (descListToMu L') (x - 1) = L'.count x := by
        intro L'
        induction L' with
        | nil => simp [descListToMu]
        | cons a t ih =>
          simp only [descListToMu, List.foldr_cons, List.count_cons] at ih ⊢
          by_cases ha : a = 0
          · subst ha
            have hne : (0 == x) = false := beq_false_of_ne (Ne.symm hx0)
            simp [ih, hne]
          · simp only [ha, ↓reduceIte, Finsupp.add_apply, ih, Finsupp.single_apply]
            by_cases hax : a = x
            · subst hax; simp
            · have hne1 : a - 1 ≠ x - 1 := by omega
              have hne2 : (a == x) = false := beq_false_of_ne hax
              simp [hne1, hne2]
      exact hdesc L
  -- Two lists sorted by ≥ with the same element counts are equal
  have hperm : (muToDescList (descListToMu L)).Perm L :=
    List.perm_iff_count.mpr hcnt
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1) h1 hpair

private lemma list_map_range_sum {α : Type*} [AddCommMonoid α] (N : ℕ) (f : ℕ → α) :
    ((List.range N).map f).sum = ∑ i ∈ Finset.range N, f i := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Finset.sum_range_succ, ih]

private lemma sum_range_base_int (M N : ℕ) (k : ℤ) (hMN : (N : ℤ) = (M : ℤ) + k) :
    (∑ i ∈ Finset.range N, (k - 1 - (i : ℤ))) =
      k * (k - 1) / 2 - (M : ℤ) * ((M : ℤ) + 1) / 2 := by
  have h1 : (∑ i ∈ Finset.range N, (k - 1 - (i : ℤ))) =
      (N : ℤ) * (k - 1) - ∑ i ∈ Finset.range N, (i : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h2 : 2 * (∑ i ∈ Finset.range N, (i : ℤ)) = (N : ℤ) * ((N : ℤ) - 1) := by
    have hs := sum_range_succ_int N
    have hadd : (∑ b ∈ Finset.range N, ((b : ℤ) + 1)) =
        (∑ b ∈ Finset.range N, (b : ℤ)) + (N : ℤ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hd : (2 : ℤ) ∣ (N : ℤ) * ((N : ℤ) + 1) := by
      rcases Int.even_or_odd (N : ℤ) with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact ⟨r * ((N : ℤ) + 1), by rw [hr]; ring⟩
      · exact ⟨(N : ℤ) * (r + 1), by rw [hr]; ring⟩
    have hmul : 2 * ((N : ℤ) * ((N : ℤ) + 1) / 2) = (N : ℤ) * ((N : ℤ) + 1) :=
      Int.mul_ediv_cancel' hd
    linarith
  have hd2 : (2 : ℤ) ∣ k * (k - 1) := by
    rcases Int.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact ⟨r * (k - 1), by rw [hr]; ring⟩
    · exact ⟨k * r, by rw [hr]; ring⟩
  have hd3 : (2 : ℤ) ∣ (M : ℤ) * ((M : ℤ) + 1) := by
    rcases Int.even_or_odd (M : ℤ) with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact ⟨r * ((M : ℤ) + 1), by rw [hr]; ring⟩
    · exact ⟨(M : ℤ) * (r + 1), by rw [hr]; ring⟩
  have hm2 : 2 * (k * (k - 1) / 2) = k * (k - 1) := Int.mul_ediv_cancel' hd2
  have hm3 : 2 * ((M : ℤ) * ((M : ℤ) + 1) / 2) = (M : ℤ) * ((M : ℤ) + 1) := Int.mul_ediv_cancel' hd3
  have hmul_eq : 2 * (∑ i ∈ Finset.range N, (k - 1 - (i : ℤ))) =
      2 * (k * (k - 1) / 2 - (M : ℤ) * ((M : ℤ) + 1) / 2) := by
    rw [mul_sub (2 : ℤ) (k * (k - 1) / 2), hm2, hm3, h1, mul_sub, h2, hMN]
    ring
  linarith

private lemma part4_bijection (k : ℤ) (E : ℕ) :
    Nonempty
      ({p : Finset ℕ × Finset ℕ //
        (p.1.card : ℤ) - (p.2.card : ℤ) = k ∧
        (∑ a ∈ p.1, a) + (∑ b ∈ p.2, (b + 1)) = E} ≃
       {μ : ℕ →₀ ℕ //
        ((μ.sum fun n m => (n + 1) * m : ℕ) : ℤ) + k * (k - 1) / 2 = (E : ℤ)}) := by
  let M : ℕ := E + k.natAbs + 1
  let N : ℕ := (M + k).toNat
  have hMN : (N : ℤ) = (M : ℤ) + k := by
    have : 0 ≤ (M : ℤ) + k := by omega
    exact Int.toNat_of_nonneg this
  have hkk : 0 ≤ k * (k - 1) / 2 := by
    have : 0 ≤ k * (k - 1) := by
      rcases le_or_gt k 0 with hk | hk
      · nlinarith
      · nlinarith
    exact Int.ediv_nonneg this (by norm_num)
  -- Helper: bound on elements of p.1, p.2
  have hp_sub : ∀ p : Finset ℕ × Finset ℕ,
      (∑ a ∈ p.1, a) + (∑ b ∈ p.2, (b + 1)) = E →
      p.1 ⊆ Finset.range M ∧ p.2 ⊆ Finset.range M := by
    intro p hE
    constructor
    · intro a ha
      rw [Finset.mem_range]
      have hle : a ≤ ∑ x ∈ p.1, x := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) ha
      omega
    · intro b hb
      rw [Finset.mem_range]
      have hle : b + 1 ≤ ∑ x ∈ p.2, (x + 1) := Finset.single_le_sum (f := fun x => x + 1) (fun _ _ => Nat.zero_le _) hb
      omega
  -- Forward map: (A, B) ↦ μ
  let toFun : {p : Finset ℕ × Finset ℕ //
      (p.1.card : ℤ) - (p.2.card : ℤ) = k ∧
      (∑ a ∈ p.1, a) + (∑ b ∈ p.2, (b + 1)) = E} →
      {μ : ℕ →₀ ℕ //
      ((μ.sum fun n m => (n + 1) * m : ℕ) : ℤ) + k * (k - 1) / 2 = (E : ℤ)} := fun ⟨p, hk, hE⟩ =>
    let S := mayaOf M p
    let sList := S.sort (· ≥ ·)
    let lamList := (List.range N).map (fun i : ℕ => (sList.getD i 0 - (k - 1 - (i : ℤ))).toNat)
    ⟨descListToMu lamList, by
      have hsub := hp_sub p hE
      have hcard : S.card = N := by
        have hc := maya_card M p hsub.2
        change (S.card : ℤ) = (M : ℤ) + ((p.1.card : ℤ) - (p.2.card : ℤ)) at hc
        omega
      have hlen : sList.length = N := by
        rw [Finset.length_sort, hcard]
      have hSsub : S ⊆ Finset.Ico (-(M : ℤ)) (M : ℤ) := by
        intro z hz
        simp only [S, mayaOf, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff,
          Finset.mem_range] at hz
        rw [Finset.mem_Ico]
        rcases hz with ⟨a, ha, rfl⟩ | ⟨b, ⟨hbM, _⟩, rfl⟩
        · have haM := Finset.mem_range.mp (hsub.1 ha)
          omega
        · omega
      have hstrict : sList.Pairwise (· > ·) := by
        have hp : sList.Pairwise (· ≥ ·) := Finset.pairwise_sort S (· ≥ ·)
        have hnd : sList.Nodup := Finset.sort_nodup S (· ≥ ·)
        rw [List.Nodup] at hnd
        rw [List.pairwise_iff_getElem] at hp hnd ⊢
        intro i j hi hj hij
        have hge := hp i j hi hj hij
        have hne := hnd i j hi hj hij
        omega
      -- Every element sList[i] ≥ k - 1 - i (since sList[N-1] ≥ -M = k - 1 - (N - 1) and strictly decreasing)
      have hge_base : ∀ i (hi : i < N), k - 1 - (i : ℤ) ≤ sList[i]'(hlen.symm ▸ hi) := by
        intro i hi
        have hstep : ∀ d, ∀ j (hj : j + d < N),
            sList[j + d]'(hlen.symm ▸ hj) + (d : ℤ) ≤ sList[j]'(hlen.symm ▸ by omega) := by
          intro d
          induction d with
          | zero => intro j hj; simp
          | succ d ih =>
            intro j hj
            have h1 := ih j (by omega)
            have h2 : sList[j + (d + 1)]'(hlen.symm ▸ hj) < sList[j + d]'(hlen.symm ▸ by omega) := by
              rw [List.pairwise_iff_getElem] at hstrict
              exact hstrict (j + d) (j + (d + 1)) (by omega) (by omega) (by omega)
            omega
        have hlast_mem : sList[N - 1]'(hlen.symm ▸ by omega) ∈ S := by
          have hmem : sList[N - 1]'(hlen.symm ▸ by omega) ∈ sList := List.getElem_mem _
          exact (Finset.mem_sort _).mp hmem
        have hlast_ge : -(M : ℤ) ≤ sList[N - 1]'(hlen.symm ▸ by omega) :=
          (Finset.mem_Ico.mp (hSsub hlast_mem)).1
        have hdiff := hstep (N - 1 - i) i (by omega)
        have hidx : i + (N - 1 - i) = N - 1 := by omega
        simp only [hidx] at hdiff
        omega
      rw [descListToMu_sum]
      have hlam_sum : (lamList.sum : ℤ) = (∑ z ∈ S, z) - ∑ i ∈ Finset.range N, (k - 1 - (i : ℤ)) := by
        have h1 : (lamList.sum : ℤ) =
            ∑ i ∈ Finset.range N, (sList.getD i 0 - (k - 1 - (i : ℤ))) := by
          simp only [lamList]
          rw [list_map_range_sum]
          rw [Nat.cast_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.mem_range] at hi
          have hget : sList.getD i 0 = sList[i]'(hlen.symm ▸ hi) := by
            simp [List.getD_eq_getElem?_getD, hlen, hi]
          rw [hget]
          exact Int.toNat_of_nonneg (sub_nonneg.mpr (hge_base i hi))
        rw [h1, Finset.sum_sub_distrib]
        congr 1
        have hs : (∑ i ∈ Finset.range N, sList.getD i 0) = sList.sum := by
          rw [← hlen]
          clear h1 hge_base hstrict hSsub hlen hcard hsub hk hE
          induction sList with
          | nil => simp
          | cons a t ih =>
            rw [List.length_cons, Finset.sum_range_succ', List.sum_cons, add_comm]
            simp only [List.getD_cons_zero, List.getD_cons_succ]
            rw [ih]
        rw [hs]
        have hSsum : sList.sum = ∑ z ∈ S, z := by
          simpa [sList] using (List.sum_toFinset (f := id) (Finset.sort_nodup S (· ≥ ·))).symm
        exact hSsum
      rw [hlam_sum, maya_sum M p hsub.2, sum_range_base_int M N k hMN, hE]
      ring⟩
  -- Inverse map: μ ↦ (A, B)
  let invFun : {μ : ℕ →₀ ℕ //
      ((μ.sum fun n m => (n + 1) * m : ℕ) : ℤ) + k * (k - 1) / 2 = (E : ℤ)} →
      {p : Finset ℕ × Finset ℕ //
      (p.1.card : ℤ) - (p.2.card : ℤ) = k ∧
      (∑ a ∈ p.1, a) + (∑ b ∈ p.2, (b + 1)) = E} := fun ⟨μ, hμ⟩ =>
    let dList := muToDescList μ
    let padList := dList ++ List.replicate (N - dList.length) 0
    let sList := (List.range N).map (fun i : ℕ => (padList.getD i 0 : ℤ) + (k - 1 - (i : ℤ)))
    let S := sList.toFinset
    ⟨invMaya M S, by
      have hdlen : dList.length ≤ N := by
        have h1 := muToDescList_length_le_sum μ
        rw [muToDescList_sum] at h1
        change dList.length ≤ μ.sum (fun n m => (n + 1) * m) at h1
        omega
      have hplen : padList.length = N := by
        simp [padList, hdlen]
      have hppair : padList.Pairwise (· ≥ ·) := by
        rw [List.pairwise_append]
        refine ⟨muToDescList_pairwise μ, ?_, ?_⟩
        · rw [List.pairwise_replicate]; exact Or.inr le_rfl
        · intro x _ y hy
          rw [List.mem_replicate] at hy
          rw [hy.2]; exact Nat.zero_le x
      have hsstrict : sList.Pairwise (· > ·) := by
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        simp only [sList, List.length_map, List.length_range] at hi hj
        simp only [sList, List.getElem_map, List.getElem_range]
        have hgi : padList.getD i 0 = padList[i]'(hplen.symm ▸ hi) := by
          simp [List.getD_eq_getElem?_getD, hplen, hi]
        have hgj : padList.getD j 0 = padList[j]'(hplen.symm ▸ hj) := by
          simp [List.getD_eq_getElem?_getD, hplen, hj]
        rw [hgi, hgj]
        rw [List.pairwise_iff_getElem] at hppair
        have hge := hppair i j (hplen.symm ▸ hi) (hplen.symm ▸ hj) hij
        omega
      have hsnd : sList.Nodup := hsstrict.imp (fun h => ne_of_gt h)
      have hSsub : S ⊆ Finset.Ico (-(M : ℤ)) (M : ℤ) := by
        intro z hz
        rw [Finset.mem_Ico]
        simp only [S, List.mem_toFinset, sList, List.mem_map, List.mem_range] at hz
        rcases hz with ⟨i, hi, rfl⟩
        have hleE : padList.getD i 0 ≤ E := by
          have hmem : padList.getD i 0 ∈ padList := by
            have hget : padList.getD i 0 = padList[i]'(hplen.symm ▸ hi) := by
              simp [List.getD_eq_getElem?_getD, hplen, hi]
            rw [hget]; exact List.getElem_mem _
          have hle_sum : padList.getD i 0 ≤ padList.sum := List.le_sum_of_mem hmem
          have hpsum : padList.sum = μ.sum (fun n m => (n + 1) * m) := by
            simp [padList, dList, muToDescList_sum]
          omega
        omega
      have hmaya : mayaOf M (invMaya M S) = S := maya_right_inv M S hSsub
      have hinv2 : (invMaya M S).2 ⊆ Finset.range M := Finset.filter_subset _ _
      constructor
      · have hc := maya_card M (invMaya M S) hinv2
        rw [hmaya] at hc
        have hScard : S.card = N := by
          rw [List.toFinset_card_of_nodup hsnd]
          simp [sList]
        omega
      · have hsum := maya_sum M (invMaya M S) hinv2
        rw [hmaya] at hsum
        have hSsum : (∑ z ∈ S, z) = sList.sum := by
          simpa [S] using List.sum_toFinset (f := id) hsnd
        rw [hSsum] at hsum
        have hsl : sList.sum = (padList.sum : ℤ) + ∑ i ∈ Finset.range N, (k - 1 - (i : ℤ)) := by
          have h1 : sList.sum = ∑ i ∈ Finset.range N, ((padList.getD i 0 : ℤ) + (k - 1 - (i : ℤ))) := by
            simp only [sList]
            exact list_map_range_sum N (fun i => (padList.getD i 0 : ℤ) + (k - 1 - (i : ℤ)))
          rw [h1, Finset.sum_add_distrib]
          congr 1
          rw [← Nat.cast_sum]
          congr 1
          rw [← hplen]
          clear h1 hsum hSsum hmaya hSsub hsnd hsstrict hppair hplen hdlen hμ
          induction padList with
          | nil => simp
          | cons a t ih =>
            rw [List.length_cons, Finset.sum_range_succ', List.sum_cons, add_comm]
            simp only [List.getD_cons_zero, List.getD_cons_succ]
            rw [ih]
        have hpsum : padList.sum = μ.sum (fun n m => (n + 1) * m) := by
          simp [padList, dList, muToDescList_sum]
        rw [hsl, hpsum, sum_range_base_int M N k hMN] at hsum
        omega⟩
  refine ⟨⟨toFun, invFun, ?_, ?_⟩⟩
  · -- left_inv
    rintro ⟨p, hk, hE⟩
    ext1
    dsimp only [toFun, invFun]
    have hsub := hp_sub p hE
    let S := mayaOf M p
    let sList := S.sort (· ≥ ·)
    let lamList := (List.range N).map (fun i : ℕ => (sList.getD i 0 - (k - 1 - (i : ℤ))).toNat)
    have hcard : S.card = N := by
      have hc := maya_card M p hsub.2
      change (S.card : ℤ) = (M : ℤ) + ((p.1.card : ℤ) - (p.2.card : ℤ)) at hc
      omega
    have hlen : sList.length = N := by rw [Finset.length_sort, hcard]
    have hSsub : S ⊆ Finset.Ico (-(M : ℤ)) (M : ℤ) := by
      intro z hz
      simp only [S, mayaOf, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff,
        Finset.mem_range] at hz
      rw [Finset.mem_Ico]
      rcases hz with ⟨a, ha, rfl⟩ | ⟨b, ⟨hbM, _⟩, rfl⟩
      · have haM := Finset.mem_range.mp (hsub.1 ha); omega
      · omega
    have hstrict : sList.Pairwise (· > ·) := by
      have hp : sList.Pairwise (· ≥ ·) := Finset.pairwise_sort S (· ≥ ·)
      have hnd : sList.Nodup := Finset.sort_nodup S (· ≥ ·)
      rw [List.Nodup] at hnd
      rw [List.pairwise_iff_getElem] at hp hnd ⊢
      intro i j hi hj hij
      have hge := hp i j hi hj hij
      have hne := hnd i j hi hj hij
      omega
    have hge_base : ∀ i (hi : i < N), k - 1 - (i : ℤ) ≤ sList[i]'(hlen.symm ▸ hi) := by
      intro i hi
      have hstep : ∀ d, ∀ j (hj : j + d < N),
          sList[j + d]'(hlen.symm ▸ hj) + (d : ℤ) ≤ sList[j]'(hlen.symm ▸ by omega) := by
        intro d
        induction d with
        | zero => intro j hj; simp
        | succ d ih =>
          intro j hj
          have h1 := ih j (by omega)
          have h2 : sList[j + (d + 1)]'(hlen.symm ▸ hj) < sList[j + d]'(hlen.symm ▸ by omega) := by
            rw [List.pairwise_iff_getElem] at hstrict
            exact hstrict (j + d) (j + (d + 1)) (by omega) (by omega) (by omega)
          omega
      have hlast_mem : sList[N - 1]'(hlen.symm ▸ by omega) ∈ S :=
        (Finset.mem_sort _).mp (List.getElem_mem _)
      have hlast_ge : -(M : ℤ) ≤ sList[N - 1]'(hlen.symm ▸ by omega) :=
        (Finset.mem_Ico.mp (hSsub hlast_mem)).1
      have hdiff := hstep (N - 1 - i) i (by omega)
      have hidx : i + (N - 1 - i) = N - 1 := by omega
      simp only [hidx] at hdiff
      omega
    have hlam_pair : lamList.Pairwise (· ≥ ·) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [lamList, List.length_map, List.length_range] at hi hj
      simp only [lamList, List.getElem_map, List.getElem_range]
      have hgi : sList.getD i 0 = sList[i]'(hlen.symm ▸ hi) := by
        simp [List.getD_eq_getElem?_getD, hlen, hi]
      have hgj : sList.getD j 0 = sList[j]'(hlen.symm ▸ hj) := by
        simp [List.getD_eq_getElem?_getD, hlen, hj]
      rw [hgi, hgj]
      have hstep : ∀ d, ∀ a (ha : a + d < N),
          sList[a + d]'(hlen.symm ▸ ha) + (d : ℤ) ≤ sList[a]'(hlen.symm ▸ by omega) := by
        intro d
        induction d with
        | zero => intro a ha; simp
        | succ d ih =>
          intro a ha
          have h1 := ih a (by omega)
          have h2 : sList[a + (d + 1)]'(hlen.symm ▸ ha) < sList[a + d]'(hlen.symm ▸ by omega) := by
            rw [List.pairwise_iff_getElem] at hstrict
            exact hstrict (a + d) (a + (d + 1)) (by omega) (by omega) (by omega)
          omega
      have hdiff := hstep (j - i) i (by omega)
      have hidx : i + (j - i) = j := by omega
      simp only [hidx] at hdiff
      omega
    -- lamList = lamPos ++ zeros, where lamPos = lamList.filter (· > 0)
    have hlam_split : lamList = lamList.filter (· ≠ 0) ++ List.replicate (N - (lamList.filter (· ≠ 0)).length) 0 := by
      have hlen_lam : lamList.length = N := by simp [lamList]
      have hfilt : ∀ (L : List ℕ), L.Pairwise (· ≥ ·) →
          L = L.filter (· ≠ 0) ++ List.replicate (L.length - (L.filter (· ≠ 0)).length) 0 := by
        intro L hp
        induction L with
        | nil => simp
        | cons a t ih =>
          rw [List.pairwise_cons] at hp
          by_cases ha : a = 0
          · subst ha
            have ht0 : ∀ x ∈ t, x = 0 := fun x hx => Nat.eq_zero_of_le_zero (hp.1 x hx)
            have htf : t.filter (· ≠ 0) = [] := by
              rw [List.filter_eq_nil_iff]
              intro x hx; simp [ht0 x hx]
            have hteq : t = List.replicate t.length 0 :=
              List.eq_replicate_iff.mpr ⟨rfl, ht0⟩
            simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
              ↓reduceIte, htf, List.nil_append, List.length_cons, List.length_nil, Nat.sub_zero,
              List.replicate_succ]
            congr 1
          · simp only [List.filter_cons, ne_eq, ha, not_false_eq_true, decide_true, ↓reduceIte,
              List.cons_append, List.length_cons, Nat.add_sub_add_right]
            congr 1
            exact ih hp.2
      rw [← hlen_lam]
      exact hfilt lamList hlam_pair
    have hdesc_eq : descListToMu lamList = descListToMu (lamList.filter (· ≠ 0)) := by
      conv_lhs => rw [hlam_split]
      rw [descListToMu_append, descListToMu_replicate_zero, add_zero]
    have hmu_eq : muToDescList (descListToMu lamList) = lamList.filter (· ≠ 0) := by
      rw [hdesc_eq]
      exact muToDescList_descListToMu _ (hlam_pair.filter _)
        (fun x hx => Nat.pos_of_ne_zero (by simpa using (List.mem_filter.mp hx).2))
    have hpad_eq : muToDescList (descListToMu lamList) ++
        List.replicate (N - (muToDescList (descListToMu lamList)).length) 0 = lamList := by
      rw [hmu_eq]
      exact hlam_split.symm
    have hS_eq : ((List.range N).map (fun i : ℕ =>
        ((muToDescList (descListToMu lamList) ++
          List.replicate (N - (muToDescList (descListToMu lamList)).length) 0).getD i 0 : ℤ) +
          (k - 1 - (i : ℤ)))).toFinset = S := by
      rw [hpad_eq]
      ext z
      simp only [List.mem_toFinset, List.mem_map, List.mem_range]
      constructor
      · rintro ⟨i, hi, rfl⟩
        have hget : lamList.getD i 0 = (sList.getD i 0 - (k - 1 - (i : ℤ))).toNat := by
          simp [lamList, List.getD_eq_getElem?_getD, hi]
        have hsget : sList.getD i 0 = sList[i]'(hlen.symm ▸ hi) := by
          simp [List.getD_eq_getElem?_getD, hlen, hi]
        rw [hget, hsget, Int.toNat_of_nonneg (sub_nonneg.mpr (hge_base i hi)), sub_add_cancel]
        exact (Finset.mem_sort _).mp (List.getElem_mem _)
      · intro hz
        have hmem : z ∈ sList := (Finset.mem_sort _).mpr hz
        rcases List.getElem_of_mem hmem with ⟨i, hi, rfl⟩
        have hiN : i < N := hlen ▸ hi
        refine ⟨i, hiN, ?_⟩
        have hget : lamList.getD i 0 = (sList.getD i 0 - (k - 1 - (i : ℤ))).toNat := by
          simp [lamList, List.getD_eq_getElem?_getD, hiN]
        have hsget : sList.getD i 0 = sList[i]'hi := by
          simp [List.getD_eq_getElem?_getD, hlen, hiN]
        rw [hget, hsget, Int.toNat_of_nonneg (sub_nonneg.mpr (hge_base i hiN)), sub_add_cancel]
    rw [hS_eq]
    exact maya_left_inv M p hsub.1 hsub.2
  · -- right_inv
    rintro ⟨μ, hμ⟩
    ext1
    dsimp only [toFun, invFun]
    let dList := muToDescList μ
    let padList := dList ++ List.replicate (N - dList.length) 0
    let sList := (List.range N).map (fun i : ℕ => (padList.getD i 0 : ℤ) + (k - 1 - (i : ℤ)))
    let S := sList.toFinset
    have hdlen : dList.length ≤ N := by
      have h1 := muToDescList_length_le_sum μ
      rw [muToDescList_sum] at h1
      change dList.length ≤ μ.sum (fun n m => (n + 1) * m) at h1
      omega
    have hplen : padList.length = N := by simp [padList, hdlen]
    have hppair : padList.Pairwise (· ≥ ·) := by
      rw [List.pairwise_append]
      refine ⟨muToDescList_pairwise μ, ?_, ?_⟩
      · rw [List.pairwise_replicate]; exact Or.inr le_rfl
      · intro x _ y hy
        rw [List.mem_replicate] at hy
        rw [hy.2]; exact Nat.zero_le x
    have hsstrict : sList.Pairwise (· > ·) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [sList, List.length_map, List.length_range] at hi hj
      simp only [sList, List.getElem_map, List.getElem_range]
      have hgi : padList.getD i 0 = padList[i]'(hplen.symm ▸ hi) := by
        simp [List.getD_eq_getElem?_getD, hplen, hi]
      have hgj : padList.getD j 0 = padList[j]'(hplen.symm ▸ hj) := by
        simp [List.getD_eq_getElem?_getD, hplen, hj]
      rw [hgi, hgj]
      rw [List.pairwise_iff_getElem] at hppair
      have hge := hppair i j (hplen.symm ▸ hi) (hplen.symm ▸ hj) hij
      omega
    have hsnd : sList.Nodup := hsstrict.imp (fun h => ne_of_gt h)
    have hSsub : S ⊆ Finset.Ico (-(M : ℤ)) (M : ℤ) := by
      intro z hz
      rw [Finset.mem_Ico]
      simp only [S, List.mem_toFinset, sList, List.mem_map, List.mem_range] at hz
      rcases hz with ⟨i, hi, rfl⟩
      have hleE : padList.getD i 0 ≤ E := by
        have hmem : padList.getD i 0 ∈ padList := by
          have hget : padList.getD i 0 = padList[i]'(hplen.symm ▸ hi) := by
            simp [List.getD_eq_getElem?_getD, hplen, hi]
          rw [hget]; exact List.getElem_mem _
        have hle_sum : padList.getD i 0 ≤ padList.sum := List.le_sum_of_mem hmem
        have hpsum : padList.sum = μ.sum (fun n m => (n + 1) * m) := by
          simp [padList, dList, muToDescList_sum]
        omega
      omega
    have hmaya : mayaOf M (invMaya M S) = S := maya_right_inv M S hSsub
    rw [hmaya]
    have hsort_eq : S.sort (· ≥ ·) = sList := by
      have hperm : (S.sort (· ≥ ·)).Perm sList := by
        rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) hsnd]
        intro z; simp [S, Finset.mem_sort]
      exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1)
        (Finset.pairwise_sort S (· ≥ ·)) (hsstrict.imp (fun h => le_of_lt h))
    rw [hsort_eq]
    have hlam_eq : (List.range N).map (fun i : ℕ => (sList.getD i 0 - (k - 1 - (i : ℤ))).toNat) = padList := by
      apply List.ext_getElem
      · simp [hplen]
      · intro i hi1 hi2
        simp only [List.length_map, List.length_range] at hi1
        simp only [List.getElem_map, List.getElem_range]
        have hsget : sList.getD i 0 = (padList.getD i 0 : ℤ) + (k - 1 - (i : ℤ)) := by
          simp [sList, List.getD_eq_getElem?_getD, hi1]
        have hpget : padList.getD i 0 = padList[i]'hi2 := by
          simp [List.getD_eq_getElem?_getD, hi2]
        rw [hsget, add_sub_cancel_right, Int.toNat_natCast, hpget]
    rw [hlam_eq]
    simp only [padList]
    rw [descListToMu_append, descListToMu_replicate_zero, add_zero]
    exact descListToMu_muToDescList μ

/-! ### Part 5: Polarization obstruction for Laurent loops -/

private lemma laurentMul_single (γ : ℤ →₀ ℂ) (k m : ℤ) :
    laurentMul γ (Finsupp.single k 1) m = γ (m - k) := by
  unfold laurentMul
  have h1 : (γ.sum fun a c => (Finsupp.single k (1 : ℂ)).sum fun b d =>
      Finsupp.single (a + b) (c * d)) =
      γ.sum fun a c => Finsupp.single (a + k) c := by
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only
    rw [Finsupp.sum_single_index (by simp), mul_one]
  rw [h1, Finsupp.sum, Finsupp.finset_sum_apply]
  by_cases hmem : m - k ∈ γ.support
  · rw [Finset.sum_eq_single (m - k)]
    · simp
    · intro b _ hne
      rw [Finsupp.single_eq_of_ne (by omega)]
    · intro h; exact absurd hmem h
  · rw [Finsupp.notMem_support_iff.mp hmem]
    apply Finset.sum_eq_zero
    intro b hb
    have hne : m ≠ b + k := fun h => hmem (by rw [h, add_sub_cancel_right]; exact hb)
    rw [Finsupp.single_eq_of_ne hne]

private lemma part5_polarization (γ : ℤ →₀ ℂ) :
    ((∀ v : ℤ →₀ ℂ, (∀ m < 0, v m = 0) → ∀ m < 0, laurentMul γ v m = 0) ∧
     (∀ v : ℤ →₀ ℂ, (∀ m ≥ 0, v m = 0) → ∀ m ≥ 0, laurentMul γ v m = 0)) ↔
    (∀ m : ℤ, m ≠ 0 → γ m = 0) := by
  constructor
  · rintro ⟨hpos, hneg⟩ m hm
    rcases lt_or_gt_of_ne hm with hlt | hgt
    · have h := hpos (Finsupp.single 0 1) (fun j hj => by
        rw [Finsupp.single_eq_of_ne (by omega)]) m hlt
      rwa [laurentMul_single, sub_zero] at h
    · have h := hneg (Finsupp.single (-1) 1) (fun j hj => by
        rw [Finsupp.single_eq_of_ne (by omega)]) (m - 1) (by omega)
      rwa [laurentMul_single, show m - 1 - (-1) = m by omega] at h
  · intro hconst
    have hmul : ∀ v : ℤ →₀ ℂ, laurentMul γ v = γ 0 • v := by
      intro v
      unfold laurentMul
      have hsupp : γ.support ⊆ {0} := by
        intro m hm
        rw [Finset.mem_singleton]
        by_contra hne
        exact (Finsupp.mem_support_iff.mp hm) (hconst m hne)
      rw [Finsupp.sum_of_support_subset γ hsupp _ (by intro _ _; simp)]
      rw [Finset.sum_singleton]
      ext m
      simp only [Finsupp.smul_apply, smul_eq_mul, zero_add]
      rw [Finsupp.sum, Finsupp.finset_sum_apply]
      by_cases hm : m ∈ v.support
      · rw [Finset.sum_eq_single m]
        · simp
        · intro b _ hbm; rw [Finsupp.single_eq_of_ne hbm.symm]
        · intro h; exact absurd hm h
      · rw [Finsupp.notMem_support_iff.mp hm, mul_zero]
        apply Finset.sum_eq_zero
        intro b hb
        have hne : m ≠ b := fun h => hm (h ▸ hb)
        rw [Finsupp.single_eq_of_ne hne]
    constructor
    · intro v hv m hm
      rw [hmul, Finsupp.smul_apply, hv m hm, smul_zero]
    · intro v hv m hm
      rw [hmul, Finsupp.smul_apply, hv m hm, smul_zero]

end OMA_mo_456658

theorem OMA.solution : type_of% @OMA.S_mo_456658.main :=
  ⟨⟨OMA_mo_456658.part1_unitary, OMA_mo_456658.part1_norm,
    OMA_mo_456658.part1_cocycle, OMA_mo_456658.part1_nontrivial⟩,
   ⟨OMA_mo_456658.part2_one, OMA_mo_456658.part2_comp,
    OMA_mo_456658.part2_unitary, OMA_mo_456658.part2_cyclic⟩,
   ⟨OMA_mo_456658.part3_comm_pos_neg, OMA_mo_456658.part3_comm_pos_pos,
    OMA_mo_456658.part3_comm_neg_neg, OMA_mo_456658.part3_comm_J0_shift,
    OMA_mo_456658.part3_irred⟩,
   OMA_mo_456658.part4_bijection,
   OMA_mo_456658.part5_polarization⟩
