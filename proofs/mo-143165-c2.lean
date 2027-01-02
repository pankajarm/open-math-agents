import OMAStatements.S_mo_143165_c2
open PowerSeries OMA.S_mo_143165_c2

private lemma move {R : Type} [CommRing R] (f h : PowerSeries R) (hh : h ^ 2 = 0) :
    f.subst (X + h) = f + h * derivative R f := by
  have hs : HasSubst (X + h) := by
    apply HasSubst.X'.add
    exact IsNilpotent.map (show IsNilpotent h from ⟨2,hh⟩) MvPowerSeries.constantCoeff
  let D : PowerSeries R → PowerSeries R := fun g => g.subst (X + h) - g - h * derivative R g
  have step (c : R) (g : PowerSeries R) : D (X*g + C c) = (X+h)*D g := by
    unfold D
    rw [subst_add hs, subst_mul hs, subst_X hs, subst_C, map_add, derivative_C,
      Derivation.leibniz, derivative_X]
    change (X+h) * g.subst (X+h) + C c - (X * g + C c) -
      h * (X * derivative R g + g * 1 + 0) = _
    linear_combination (derivative R g) * hh
  have div (k : ℕ) (g : PowerSeries R) : (X+h)^k ∣ D g := by
    induction k generalizing g with
    | zero => rw [pow_zero]; exact one_dvd _
    | succ k ih =>
      rw [pow_succ', eq_X_mul_shift_add_const g, step]
      exact mul_dvd_mul_left _ (ih _)
  have hd : D f = 0 := by
    apply PowerSeries.ext
    intro n
    have hx : (X : PowerSeries R) ^ (n+1) ∣ (X+h) ^ (2*(n+1)) := by
      rw [pow_mul, show (X+h)^2 = X*(X+2*h) by
        linear_combination hh, mul_pow]
      exact dvd_mul_right _ _
    rw [map_zero]
    exact X_pow_dvd_iff.mp (hx.trans (div _ f)) n n.lt_succ_self
  exact (sub_eq_iff_eq_add.mp (sub_eq_zero.mp hd)).trans (add_comm _ _)

private lemma qCoeff {R : Type} [CommRing R] (f : PowerSeries R) (n : ℕ) :
    coeff n (qTheta f) = (n : R) * coeff n f := by
  cases n with
  | zero => simp [qTheta]
  | succ n =>
    rw [qTheta, coeff_succ_X_mul, coeff_derivative, Nat.cast_succ, mul_comm]

private lemma tCoeff {R : Type} [CommRing R] (f : PowerSeries R) (n : ℕ) :
    coeff n (theta f) = coeff (n+1) f * ((n : R)+1) + (n : R) * coeff n f := by
  rw [theta, add_mul, one_mul, map_add, coeff_derivative, ← qCoeff]
  rfl

variable {p : ℕ} [Fact p.Prime]

private lemma binEigen (a : ℤ_[p]) :
    theta (binomialSeries ℤ_[p] a) = C a * binomialSeries ℤ_[p] a := by
  apply PowerSeries.ext
  intro n
  rw [tCoeff, coeff_C_mul, binomialSeries_coeff, binomialSeries_coeff,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  have eq := Ring.choose_smul_choose a (n.le_succ)
  rw [Nat.choose_succ_self_right, Nat.succ_eq_add_one, Nat.add_sub_cancel_left, Ring.choose_one_right,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at eq
  linear_combination eq

private lemma eigUnique (a : ℤ_[p]) (f g : PowerSeries ℤ_[p])
    (hf : theta f = C a * f) (hg : theta g = C a * g)
    (h : constantCoeff f = constantCoeff g) : f = g := by
  apply PowerSeries.ext
  intro n
  induction n with
  | zero => simpa only [coeff_zero_eq_constantCoeff_apply] using h
  | succ n ih =>
    have e : (n : ℤ_[p]) + 1 ≠ 0 := by
      rw [← Nat.cast_succ]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    have h₁ := congrArg (coeff n) hf
    have h₂ := congrArg (coeff n) hg
    rw [tCoeff, coeff_C_mul, ih] at h₁
    rw [tCoeff, coeff_C_mul] at h₂
    exact mul_right_cancel₀ e (add_right_cancel (h₁.trans h₂.symm))

private lemma subOk (a : ℤ_[p]) : HasSubst (power a) :=
  HasSubst.of_constantCoeff_zero' (by simp [power])

private lemma pullOne (a : ℤ_[p]) : pull a 1 = 1 := by
  unfold pull
  rw [← coe_substAlgHom (subOk a), map_one]

private lemma pullC (a b : ℤ_[p]) (f : PowerSeries ℤ_[p]) :
    pull a (C b * f) = C b * pull a f := by
  unfold pull
  rw [subst_mul (subOk a), subst_C]
  rfl

private lemma covariance (a : ℤ_[p]) (f : PowerSeries ℤ_[p]) :
    theta (pull a f) = C a * pull a (theta f) := by
  have h : (1 + X) * derivative ℤ_[p] (power a) = C a * (1 + power a) := by
    rw [power, map_sub, derivative_one, sub_zero, add_sub_cancel]
    exact binEigen a
  have h1 : PowerSeries.subst (power a) (1 : PowerSeries ℤ_[p]) = 1 := pullOne a
  unfold pull theta
  rw [derivative_subst (subOk a), subst_mul (subOk a), subst_add (subOk a),
    h1, subst_X (subOk a), mul_left_comm, h]
  ring

private lemma compPower (a b : ℤ_[p]) : pull a (power b) = power (a*b) := by
  have eq : pull a (binomialSeries ℤ_[p] b) = binomialSeries ℤ_[p] (a*b) := by
    apply eigUnique (a*b) _ _ _ (binEigen _)
    · rw [binomialSeries_constantCoeff]
      have hc : MvPowerSeries.constantCoeff (power a) = 0 := by
        change constantCoeff (power a) = 0
        simp [power]
      have hb : constantCoeff (binomialSeries ℤ_[p] b - 1) = 0 := by simp
      have h := constantCoeff_subst_eq_zero hc _ hb
      rw [subst_sub (subOk a),
        show PowerSeries.subst (power a) (1 : PowerSeries ℤ_[p]) = 1 from pullOne a,
        map_sub, map_one] at h
      exact sub_eq_zero.mp h
    · rw [covariance, binEigen, pullC, map_mul, mul_assoc]
  change pull a (binomialSeries ℤ_[p] b - 1) = binomialSeries ℤ_[p] (a*b) - 1
  unfold pull at eq ⊢
  rw [subst_sub (subOk a), eq]
  exact congrArg (fun y : PowerSeries ℤ_[p] => binomialSeries ℤ_[p] (a*b) - y) (pullOne a)

private lemma compPull (a b : ℤ_[p]) (f : PowerSeries ℤ_[p]) :
    pull a (pull b f) = pull (a*b) f := by
  unfold pull
  rw [subst_comp_subst_apply (subOk b) (subOk a)]
  exact congrArg (fun g : PowerSeries ℤ_[p] => f.subst g) (compPower a b)

private lemma idPull (f : PowerSeries ℤ_[p]) : pull 1 f = f := by
  have eq : power (1 : ℤ_[p]) = X := by
    have h := binomialSeries_nat (R := ℤ_[p]) (A := ℤ_[p]) 1
    rw [Nat.cast_one, pow_one] at h
    rw [power, h]
    ring
  rw [pull, eq, X_subst]

private lemma thetaC (b : ℤ_[p]) (f : PowerSeries ℤ_[p]) :
    theta (C b * f) = C b * theta f := by
  rw [theta, Derivation.leibniz, derivative_C, smul_zero, add_zero, smul_eq_mul, theta]
  ring

set_option maxHeartbeats 1400000 in
theorem OMA.solution : type_of% @OMA.S_mo_143165_c2.main := by
  constructor
  · intro R _ f ε h
    have e : (C ε : PowerSeries R) ^ 2 = 0 := by rw [← map_pow, h, map_zero]
    refine ⟨?_, ?_, qCoeff f⟩
    · rw [show (1+X) * (1 + C ε) - 1 = X + C ε * (1 + X) from by ring,
        move f _ (by rw [mul_pow, e, zero_mul]), theta, mul_assoc]
    · rw [show X * (1 + C ε) = X + C ε * X from by ring,
        move f _ (by rw [mul_pow, e, zero_mul]), qTheta, mul_assoc]
  · intro p _
    refine ⟨fun a b f => ⟨idPull f, compPull a b f, covariance a f⟩, ?_⟩
    intro χ
    constructor
    · intro f
      refine ⟨fun b => C (χ b : ℤ_[p]) * pull ((b : ℤ_[p]) ^ 2) f, ⟨?_, ?_⟩, ?_⟩
      · intro a b
        dsimp only
        rw [map_mul, Units.val_mul, Units.val_mul, mul_pow, map_mul, pullC, compPull,
          mul_assoc]
      · simp [idPull]
      · rintro F ⟨hF,he⟩
        funext b
        simpa only [mul_one, he] using hF b 1
    · intro F hF a b
      simp only [MonoidHom.mul_apply, MonoidHom.pow_apply, MonoidHom.id_apply,
        Units.val_mul, Units.val_pow_eq_pow_val]
      rw [hF a b, thetaC, covariance, map_mul, mul_assoc]
