import OMAStatements.S_oeis_a121725_c2
import Mathlib

/-!
Proof of the completing edition of A121725.
(i) The proof of the former edition's recurrence is copied from upstream main,
proofs/oeis-a121725.lean, with the namespace renamed.
(ii) The integral side uses the moments of sqrt(1-x^2) and an explicit antiderivative for I(0);
the series side uses the square-root equation S^2 = R.
-/

open Real intervalIntegral MeasureTheory Set

namespace OMA.A121725C2

open OMA.S_oeis_a121725_c2

-- Copied from upstream main proofs/oeis-a121725.lean (Lede-dev PR #191459), namespace renamed.
open PowerSeries in
theorem part_i : ∀ n : ℕ, 3 ≤ n →
    ((n : ℚ) + 1) * a n + (-10 * (n : ℚ) - 10) * a (n - 1) + (-36 * (n : ℚ) + 72) * a (n - 2)
      + (360 * (n : ℚ) - 720) * a (n - 3) = 0 :=
  fun | m+3, _ => by
          have hS : S^2 = R := by
            have hu : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
            rw [S, ← subst_pow hu, sq, ← binomialSeries_add,
              show (1/2+1/2:ℚ) = (1:ℕ) by norm_num, binomialSeries_nat]
            simp [← coe_substAlgHom hu, substAlgHom_X]
          unfold a
          generalize hd : (_ * _⁻¹ : ℚ⟦X⟧) = G
          have hG := (eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).1 hd.symm
          have o {T V : ℚ⟦X⟧} (h : T=V*S) :
              2*S^2*V*d⁄dX ℚ T=(2*S^2*d⁄dX ℚ V+V*d⁄dX ℚ (S^2))*T := by simp [h];ring
          have L := o (sub_eq_iff_eq_add'.mpr hG)
          simp [hS,R,←map_ofNat C] at L
          simp only [map_ofNat] at L
          have key : (4*X - 40*X^2 - 144*X^3 + 1440*X^4)*d⁄dX ℚ G + (-4 + 288*X^2 - 1440*X^3)*G = 4*X^2 - 72*X^3 := mul_left_cancel₀ (ne_of_apply_ne constantCoeff (by simp) : (1 - 20*X + 100*X^2 : ℚ⟦X⟧) ≠ 0) (by
            linear_combination L)
          have h := congr(coeff (m+5) $key)
          simp [← map_ofNat C, add_mul, sub_mul, mul_assoc, coeff_derivative, coeff_X_pow_mul'] at h ⊢
          linear_combination h/4


noncomputable def I (n : ℕ) : ℝ := ∫ x in (-1 : ℝ)..1, x ^ n * √(1 - x ^ 2) / (10 - 6 * x)
noncomputable def M (n : ℕ) : ℝ := ∫ x in (-1 : ℝ)..1, x ^ n * √(1 - x ^ 2)

lemma den_ne {x : ℝ} (hx : x ∈ uIcc (-1 : ℝ) 1) : (10 - 6 * x) ≠ 0 := by
  rw [uIcc_of_le (by norm_num)] at hx
  exact ne_of_gt (by linarith [hx.2])

lemma intI (n : ℕ) : IntervalIntegrable (fun x : ℝ => x ^ n * √(1 - x ^ 2) / (10 - 6 * x))
    volume (-1) 1 :=
  ContinuousOn.intervalIntegrable (ContinuousOn.div (by fun_prop) (by fun_prop) fun _ hx => den_ne hx)

lemma intM (n : ℕ) : IntervalIntegrable (fun x : ℝ => x ^ n * √(1 - x ^ 2)) volume (-1) 1 :=
  Continuous.intervalIntegrable (by fun_prop) _ _

lemma I_succ (n : ℕ) : 6 * I (n + 1) = 10 * I n - M n := by
  rw [I, I, M, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul, ← integral_sub ((intI n).const_mul _) (intM n)]
  apply integral_congr
  intro x hx
  have := den_ne hx
  simp only
  field_simp
  ring

lemma hasDeriv_sqrt {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun y : ℝ => √(1 - y ^ 2)) (-(2 * x) / (2 * √(1 - x ^ 2))) x := by
  have h : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
  have := ((hasDerivAt_pow 2 x).const_sub 1).sqrt h
  convert this using 1
  ring

lemma sq_pos' {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) : 0 < √(1 - x ^ 2) :=
  Real.sqrt_pos.2 (by nlinarith [hx.1, hx.2])

lemma M_rec (n : ℕ) : ((n : ℝ) + 4) * M (n + 2) = ((n : ℝ) + 1) * M n := by
  have key : ∫ x in (-1 : ℝ)..1, (((n : ℝ) + 1) * (x ^ n * √(1 - x ^ 2)) - ((n : ℝ) + 4) * (x ^ (n + 2) * √(1 - x ^ 2)))
      = (fun x : ℝ => x ^ (n + 1) * ((1 - x ^ 2) * √(1 - x ^ 2))) 1
        - (fun x : ℝ => x ^ (n + 1) * ((1 - x ^ 2) * √(1 - x ^ 2))) (-1) := by
    refine integral_eq_sub_of_hasDerivAt_of_le (f := fun x : ℝ => x ^ (n + 1) * ((1 - x ^ 2) * √(1 - x ^ 2)))
      (f' := fun x : ℝ => (((n : ℝ) + 1) * (x ^ n * √(1 - x ^ 2)) - ((n : ℝ) + 4) * (x ^ (n + 2) * √(1 - x ^ 2))))
      (by norm_num) (by fun_prop) ?_ ?_
    · intro x hx
      have hs := hasDeriv_sqrt hx
      have hp := sq_pos' hx
      have h2 : √(1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by nlinarith [hx.1, hx.2])
      have := (hasDerivAt_pow (n + 1) x).mul (((hasDerivAt_pow 2 x).const_sub 1).mul hs)
      refine this.congr_deriv ?_
      simp only [Pi.mul_apply, Nat.add_sub_cancel]
      push_cast
      generalize √(1 - x ^ 2) = s at *
      rw [← h2]
      field_simp
      linear_combination ((n : ℝ) + 1) * x ^ n * h2
    · exact ((intM n).const_mul _).sub ((intM (n + 2)).const_mul _)
  rw [integral_sub ((intM n).const_mul _) ((intM (n + 2)).const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at key
  simp at key
  rw [M, M]
  linarith

lemma M_zero : M 0 = π / 2 := by
  simp [M, integral_sqrt_one_sub_sq]

lemma M_one : M 1 = 0 := by
  have key : ∫ x in (-1 : ℝ)..1, (-3 * (x ^ 1 * √(1 - x ^ 2)))
      = (fun x : ℝ => (1 - x ^ 2) * √(1 - x ^ 2)) 1
        - (fun x : ℝ => (1 - x ^ 2) * √(1 - x ^ 2)) (-1) := by
    refine integral_eq_sub_of_hasDerivAt_of_le (f := fun x : ℝ => (1 - x ^ 2) * √(1 - x ^ 2))
      (f' := fun x : ℝ => (-3 * (x ^ 1 * √(1 - x ^ 2)))) (by norm_num) (by fun_prop) ?_ ?_
    · intro x hx
      have hs := hasDeriv_sqrt hx
      have hp := sq_pos' hx
      have h2 : √(1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by nlinarith [hx.1, hx.2])
      have := ((hasDerivAt_pow 2 x).const_sub 1).mul hs
      refine this.congr_deriv ?_
      norm_num
      generalize √(1 - x ^ 2) = s at *
      field_simp
      linear_combination x * h2
    · exact (intM 1).const_mul _
  rw [intervalIntegral.integral_const_mul] at key
  simp at key
  rw [M]; simpa using key

lemma I_zero : I 0 = π / 18 := by
  have key : ∫ x in (-1 : ℝ)..1, x ^ 0 * √(1 - x ^ 2) / (10 - 6 * x)
      = (fun x : ℝ => -√(1 - x ^ 2) / 6 - arccos x / 18 + 4 / 9 * arctan (√(1 - x ^ 2) / (3 - x))) 1
        - (fun x : ℝ => -√(1 - x ^ 2) / 6 - arccos x / 18 + 4 / 9 * arctan (√(1 - x ^ 2) / (3 - x))) (-1) := by
    refine integral_eq_sub_of_hasDerivAt_of_le
      (f := fun x : ℝ => -√(1 - x ^ 2) / 6 - arccos x / 18 + 4 / 9 * arctan (√(1 - x ^ 2) / (3 - x)))
      (f' := fun x : ℝ => x ^ 0 * √(1 - x ^ 2) / (10 - 6 * x)) (by norm_num) ?_ ?_ ?_
    · have h3 : ∀ x ∈ Icc (-1 : ℝ) 1, (3 - x) ≠ 0 := fun x hx => ne_of_gt (by linarith [hx.2])
      apply ContinuousOn.add (ContinuousOn.sub (by fun_prop) (by fun_prop))
      apply ContinuousOn.mul continuousOn_const
      apply continuous_arctan.comp_continuousOn
      exact ContinuousOn.div (by fun_prop) (by fun_prop) h3
    · intro x hx
      have hs := hasDeriv_sqrt hx
      have hp := sq_pos' hx
      have h2 : √(1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by nlinarith [hx.1, hx.2])
      have h3 : (3 - x) ≠ 0 := ne_of_gt (by linarith [hx.2])
      have hd : (10 - 6 * x) ≠ 0 := ne_of_gt (by linarith [hx.2])
      have ha := Real.hasDerivAt_arccos (ne_of_gt hx.1) (ne_of_lt hx.2)
      have ht := (hs.div ((hasDerivAt_id x).const_sub 3) h3).arctan
      have := ((hs.neg.div_const 6).sub (ha.div_const 18)).add (ht.const_mul (4 / 9))
      refine this.congr_deriv ?_
      · have hq : 1 + (√(1 - x ^ 2) / (3 - x)) ^ 2 ≠ 0 := by positivity
        simp only [id, Pi.div_apply]
        generalize √(1 - x ^ 2) = s at *
        field_simp
        rw [eq_div_iff (by contrapose hd; linarith)]
        linear_combination (-324 * (3 * s ^ 2 + 3 * x ^ 2 - 14 * x + 15)) * h2
    · exact intI 0
  rw [I, key]
  simp [arccos_one, arccos_neg_one]


open PowerSeries

lemma hS : S ^ 2 = R := by
  have hu : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  rw [S, ← subst_pow hu, sq, ← binomialSeries_add,
    show (1/2+1/2:ℚ) = (1:ℕ) by norm_num, binomialSeries_nat]
  simp [← coe_substAlgHom hu, substAlgHom_X]

lemma hS0 : constantCoeff S = 1 := by
  have hf : constantCoeff (R - 1) = 0 := by simp [R]
  have hs : HasSubst (R - 1) := HasSubst.of_constantCoeff_zero' hf
  have h : PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)
      = 1 + (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1) := by ring
  rw [S, h, subst_add hs]
  have h1 : (1 : PowerSeries ℚ).subst (R - 1) = 1 := by
    rw [← map_one (C (R := ℚ)), subst_C]; rfl
  rw [h1, map_add, map_one]
  have h2 := constantCoeff_subst_eq_zero (a := R - 1) hf
    (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1) (by simp)
  have : constantCoeff ((PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1).subst (R - 1)) = 0 := h2
  rw [this, add_zero]

lemma ode : 2 * d⁄dX ℚ S - 72 * X ^ 2 * d⁄dX ℚ S + 72 * X * S = 0 := by
  have h1 : d⁄dX ℚ (S ^ 2) = 2 * S * d⁄dX ℚ S := by
    rw [pow_two, Derivation.leibniz]; simp only [smul_eq_mul]; ring
  have h2 : d⁄dX ℚ R = -72 * X := by
    have h36 : (36 : ℚ⟦X⟧) = C 36 := (map_ofNat C 36).symm
    rw [R, h36]
    simp
    rw [← h36]
    ring
  have h3 : S * d⁄dX ℚ (S ^ 2) = S * d⁄dX ℚ R := by rw [hS]
  rw [h1, h2] at h3
  have hS' : S ^ 2 = 1 - 36 * X ^ 2 := hS
  linear_combination h3 + (-2 * d⁄dX ℚ S) * hS'

lemma s_rec (n : ℕ) : ((n : ℚ) + 4) * coeff (n + 4) S = 36 * ((n : ℚ) + 1) * coeff (n + 2) S := by
  have h := congrArg (coeff (n + 3)) ode
  simp [← map_ofNat C, coeff_derivative, coeff_X_pow_mul', mul_assoc] at h
  linear_combination (1 / 2 : ℚ) * h

lemma s_low : coeff 1 S = 0 ∧ coeff 2 S = -18 ∧ coeff 3 S = 0 := by
  have h0 := congrArg (coeff 0) ode
  have h1 := congrArg (coeff 1) ode
  have h2 := congrArg (coeff 2) ode
  have c0 : coeff 0 S = 1 := by simpa using hS0
  simp [← map_ofNat C, coeff_derivative, coeff_X_pow_mul', mul_assoc] at h0 h1 h2
  have e0 : constantCoeff (d⁄dX ℚ S) = coeff 1 S := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_derivative]; simp
  rw [e0] at h0
  rw [hS0] at h1
  refine ⟨h0, by linarith, ?_⟩
  exact h2.resolve_right (by norm_num)

/-- The generating function of the former edition, shifted by two. -/
noncomputable def G : ℚ⟦X⟧ :=
  (-X + 12 * X ^ 2 - 20 * X ^ 3 + (X - 10 * X ^ 2) * S)
      * (2 - 40 * X + 200 * X ^ 2 : PowerSeries ℚ)⁻¹

lemma a_eq (n : ℕ) : a n = coeff (n + 2) G := rfl

lemma G_eq : 2 * G - 20 * (X * G) = 2 * X ^ 2 - X + X * S := by
  have hc : constantCoeff (2 - 40 * X + 200 * X ^ 2 : ℚ⟦X⟧) ≠ 0 := by simp [← map_ofNat C]
  have hG := (eq_mul_inv_iff_mul_eq hc).1 (rfl : G = _)
  have hD : (2 - 40 * X + 200 * X ^ 2 : ℚ⟦X⟧) ≠ 0 := fun h => hc (by rw [h]; simp)
  apply mul_left_cancel₀ hD
  linear_combination (2 * (1 - 10 * X)) * hG

lemma a_succ (n : ℕ) : 2 * a (n + 1) - 20 * a n = coeff (n + 2) S := by
  have h := congrArg (coeff (n + 3)) G_eq
  simp [← map_ofNat C, coeff_X_pow, coeff_X, coeff_succ_X_mul] at h
  rw [a_eq, a_eq]
  linear_combination h

lemma a_zero : a 0 = 1 := by
  have h0 := congrArg (coeff 0) G_eq
  have h1 := congrArg (coeff 1) G_eq
  have h2 := congrArg (coeff 2) G_eq
  simp [← map_ofNat C, coeff_X_pow, coeff_X, coeff_succ_X_mul] at h0 h1 h2
  have c0 : coeff 0 S = 1 := by simpa using hS0
  have c1 := s_low.1
  rw [a_eq]
  rw [hS0, h0] at h1
  rw [c1] at h2
  show coeff 2 G = 1
  linarith

lemma central3 (n : ℕ) : central 3 n = 18 / π * 6 ^ n * I n := by
  have h : ∀ x : ℝ, (1 + ((3 : ℕ) : ℝ) ^ 2 - 2 * ((3 : ℕ) : ℝ) * x) = 10 - 6 * x := by
    intro x; push_cast; ring
  simp only [central, h, I]
  push_cast
  ring

noncomputable def e (n : ℕ) : ℝ := -(18 / π) * 6 ^ n * M n

lemma c_succ (n : ℕ) : central 3 (n + 1) = 10 * central 3 n + e n := by
  rw [central3, central3, e, pow_succ]
  have := I_succ n
  linear_combination (18 / π * 6 ^ n) * this

lemma e_eq : ∀ n, e n = ((coeff (n + 2) S / 2 : ℚ) : ℝ) ∧ e (n + 1) = ((coeff (n + 3) S / 2 : ℚ) : ℝ)
  | 0 => by
    refine ⟨?_, ?_⟩
    · rw [e, M_zero, s_low.2.1]; field_simp; norm_num
    · rw [e, M_one, s_low.2.2]; simp
  | n + 1 => by
    refine ⟨(e_eq n).2, ?_⟩
    have ih := (e_eq n).1
    have hr := congrArg (Rat.cast : ℚ → ℝ) (s_rec n)
    push_cast at hr ih ⊢
    have hm := M_rec n
    have hne : (n : ℝ) + 4 ≠ 0 := by positivity
    apply mul_left_cancel₀ hne
    have : ((n : ℝ) + 4) * e (n + 2) = 36 * ((n : ℝ) + 1) * e n := by
      rw [e, e, pow_add]
      linear_combination (-(18 / π) * 6 ^ n * 36) * hm
    rw [this, ih, show n + 1 + 3 = n + 4 from rfl]
    linear_combination (-1 / 2 : ℝ) * hr

lemma central_eq : ∀ n, central 3 n = (a n : ℝ)
  | 0 => by
    rw [central3, I_zero, a_zero]; field_simp; norm_num
  | n + 1 => by
    rw [c_succ, central_eq n, (e_eq n).1]
    have h := congrArg (Rat.cast : ℚ → ℝ) (a_succ n)
    push_cast at h ⊢
    linear_combination -h / 2

end OMA.A121725C2

open OMA.A121725C2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a121725_c2.main := by
  refine ⟨part_i, central_eq, ?_⟩
  intro n hn
  rw [central_eq n, central_eq (n - 1), central_eq (n - 2), central_eq (n - 3)]
  have h := congrArg (Rat.cast : ℚ → ℝ) (part_i n hn)
  push_cast at h
  linear_combination h
