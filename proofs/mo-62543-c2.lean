import OMAStatements.S_mo_62543_c2
import Mathlib

namespace W4fMo62543

open OMA.S_mo_62543_c2 MvPolynomial

theorem mem_iff (R r : ℝ) (P : MvPolynomial (Fin 2) ℝ) :
    P ∈ vanishingIdeal ℝ (Set.range (hypo R r)) ↔ ∀ t, eval (hypo R r t) P = 0 := by
  rw [mem_vanishingIdeal_iff]
  simp [aeval_eq_eval]

theorem coord_an (R r : ℝ) (i : Fin 2) : AnalyticOnNhd ℝ (fun t => hypo R r t i) Set.univ := by
  intro t _
  fin_cases i
  · change AnalyticAt ℝ (fun t => (R - r) * Real.cos t + r * Real.cos ((R - r) / r * t)) t
    fun_prop
  · change AnalyticAt ℝ (fun t => (R - r) * Real.sin t - r * Real.sin ((R - r) / r * t)) t
    fun_prop

theorem eval_an (R r : ℝ) (P : MvPolynomial (Fin 2) ℝ) :
    AnalyticOnNhd ℝ (fun t => eval (hypo R r t) P) Set.univ := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact analyticOnNhd_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, eval_X]; exact hp.mul (coord_an R r i)

theorem prime (R r : ℝ) : (vanishingIdeal ℝ (Set.range (hypo R r))).IsPrime := by
  refine ⟨fun h => ?_, fun {P Q} h => ?_⟩
  · have := (mem_iff R r 1).mp (h ▸ Submodule.mem_top) 0
    simp at this
  · rw [mem_iff] at h
    have := (eval_an R r P).eq_zero_or_eq_zero_of_smul_eq_zero (eval_an R r Q)
      (fun t _ => by rw [smul_eq_mul, ← map_mul]; exact h t) isPreconnected_univ
    exact this.imp (fun h => (mem_iff _ _ _).mpr fun t => h t trivial)
      (fun h => (mem_iff _ _ _).mpr fun t => h t trivial)

/-- Irrational ratio: a vanishing polynomial vanishes for independent angles. -/
theorem indep {a b l : ℝ} (hl : Irrational l) (P : MvPolynomial (Fin 2) ℝ)
    (h : ∀ t : ℝ, eval ![a * Real.cos t + b * Real.cos (l * t), a * Real.sin t - b * Real.sin (l * t)] P = 0)
    (α β : ℝ) : eval ![a * Real.cos α + b * Real.cos β, a * Real.sin α - b * Real.sin β] P = 0 := by
  have hd : Dense (AddSubgroup.closure {2 * Real.pi * l, 2 * Real.pi} : Set ℝ) := by
    rw [dense_addSubgroupClosure_pair_iff, mul_div_cancel_left₀ _ (by positivity)]
    exact hl
  have hc : Continuous fun x : ℝ =>
      eval ![a * Real.cos α + b * Real.cos (l * α + x), a * Real.sin α - b * Real.sin (l * α + x)] P := by
    refine (MvPolynomial.continuous_eval P).comp (continuous_pi fun i => ?_)
    fin_cases i
    · change Continuous fun x => a * Real.cos α + b * Real.cos (l * α + x)
      fun_prop
    · change Continuous fun x => a * Real.sin α - b * Real.sin (l * α + x)
      fun_prop
  have h0 := hc.ext_on hd (continuous_const (y := (0 : ℝ))) fun x hx => ?_
  · have := congrFun h0 (β - l * α)
    simpa using this
  · obtain ⟨m, k, rfl⟩ := AddSubgroup.mem_closure_pair.mp hx
    have := h (α + m * (2 * Real.pi))
    rw [Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi] at this
    have e : l * α + (m • (2 * Real.pi * l) + k • (2 * Real.pi)) =
        l * (α + m * (2 * Real.pi)) + k * (2 * Real.pi) := by
      simp only [zsmul_eq_mul]; ring
    simp only [e, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    exact this

/-- The sums of two vectors of lengths `a` and `b` fill the annulus. -/
theorem annulus {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x y : ℝ) (h1 : (a - b) ^ 2 ≤ x ^ 2 + y ^ 2)
    (h2 : x ^ 2 + y ^ 2 ≤ (a + b) ^ 2) (h0 : 0 < x ^ 2 + y ^ 2) :
    ∃ α β : ℝ, a * Real.cos α + b * Real.cos β = x ∧ a * Real.sin α - b * Real.sin β = y := by
  have hab : 0 < 2 * a * b := by positivity
  obtain ⟨γ, hγ⟩ : ∃ γ, Real.cos γ = (x ^ 2 + y ^ 2 - a ^ 2 - b ^ 2) / (2 * a * b) :=
    ⟨_, Real.cos_arccos (by rw [le_div_iff₀ hab]; nlinarith) (by rw [div_le_one hab]; nlinarith)⟩
  have hγ' : 2 * a * b * Real.cos γ = x ^ 2 + y ^ 2 - a ^ 2 - b ^ 2 := by
    rw [hγ]; field_simp
  have hs := Real.sin_sq_add_cos_sq γ
  set p := a + b * Real.cos γ with hp
  set q := b * Real.sin γ with hq
  have hpq : p ^ 2 + q ^ 2 = x ^ 2 + y ^ 2 := by
    rw [hp, hq]; nlinarith
  set ρ := x ^ 2 + y ^ 2 with hρ
  let u : ℂ := ⟨(x * p + y * q) / ρ, (y * p - x * q) / ρ⟩
  have hu : ‖u‖ = 1 := by
    have : ‖u‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      change (x * p + y * q) / ρ * ((x * p + y * q) / ρ) +
        (y * p - x * q) / ρ * ((y * p - x * q) / ρ) = 1
      field_simp
      calc _ = (x ^ 2 + y ^ 2) * (p ^ 2 + q ^ 2) := by ring
        _ = ρ ^ 2 := by rw [hpq, ← hρ]; ring
    nlinarith [norm_nonneg u]
  have hu0 : u ≠ 0 := by intro h; rw [h] at hu; simp at hu
  have hc : Real.cos u.arg = (x * p + y * q) / ρ := by
    rw [Complex.cos_arg hu0, hu, div_one]
  have hsn : Real.sin u.arg = (y * p - x * q) / ρ := by
    rw [Complex.sin_arg, hu, div_one]
  refine ⟨u.arg, -(u.arg + γ), ?_, ?_⟩
  · rw [Real.cos_neg, Real.cos_add]
    calc _ = Real.cos u.arg * p - Real.sin u.arg * q := by rw [hp, hq]; ring
      _ = x * (p ^ 2 + q ^ 2) / ρ := by rw [hc, hsn]; ring
      _ = x := by rw [hpq]; field_simp
  · rw [Real.sin_neg, Real.sin_add]
    calc _ = Real.sin u.arg * p + Real.cos u.arg * q := by rw [hp, hq]; ring
      _ = y * (p ^ 2 + q ^ 2) / ρ := by rw [hc, hsn]; ring
      _ = y := by rw [hpq]; field_simp

theorem zero_of_indep {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (P : MvPolynomial (Fin 2) ℝ)
    (h : ∀ α β : ℝ, eval ![a * Real.cos α + b * Real.cos β, a * Real.sin α - b * Real.sin β] P = 0) :
    P = 0 := by
  have hs0 := abs_nonneg (a - b)
  have hsL : |a - b| < a + b := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hsq := sq_abs (a - b)
  set s := |a - b|
  refine MvPolynomial.funext_set ![Set.Ioo s ((s + (a + b)) / 2), Set.Ioo 0 ((a + b - s) / 2)] ?_ ?_
  · intro i
    fin_cases i
    · exact Set.Ioo_infinite (by linarith)
    · exact Set.Ioo_infinite (by linarith)
  · intro v hv
    have h0 : v 0 ∈ Set.Ioo s ((s + (a + b)) / 2) := hv 0 trivial
    have h1 : v 1 ∈ Set.Ioo 0 ((a + b - s) / 2) := hv 1 trivial
    obtain ⟨α, β, e1, e2⟩ := annulus ha hb (v 0) (v 1)
      (by rw [← hsq]; nlinarith [h0.1, h1.1])
      (by nlinarith [pow_le_pow_left₀ (hs0.trans h0.1.le) h0.2.le 2,
        pow_le_pow_left₀ h1.1.le h1.2.le 2, sq_nonneg (a + b - s)])
      (by nlinarith [h0.1, h1.1, pow_pos h1.1 2, sq_nonneg (v 0)])
    have := h α β
    rw [e1, e2] at this
    have ev : ![v 0, v 1] = v := by ext i; fin_cases i <;> rfl
    rw [ev] at this
    rw [this, map_zero]

/-- Rational ratio: counting dimensions gives a vanishing polynomial. -/
theorem exists_poly (N : ℕ) (hN : 0 < N) (x y : ℝ → ℝ) (A B : Polynomial ℂ)
    (hA : A.natDegree ≤ 2 * N) (hB : B.natDegree ≤ 2 * N)
    (hx : ∀ s : ℝ, (x s : ℂ) * Complex.exp (s * Complex.I) ^ N = A.eval (Complex.exp (s * Complex.I)))
    (hy : ∀ s : ℝ, (y s : ℂ) * Complex.exp (s * Complex.I) ^ N = B.eval (Complex.exp (s * Complex.I))) :
    ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ ∀ s, eval ![x s, y s] P = 0 := by
  obtain ⟨D, hD⟩ : ∃ D, D = 8 * N + 1 := ⟨_, rfl⟩
  let T (c : Fin D × Fin D → ℝ) : Polynomial ℂ :=
    ∑ k, (c k) • (A ^ (k.1 : ℕ) * B ^ (k.2 : ℕ) * Polynomial.X ^ (N * (2 * D - k.1 - k.2)))
  have hT : ∀ c, (T c).natDegree < 4 * N * D + 1 := by
    intro c
    refine Nat.lt_succ_of_le (Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => ?_)
    refine (Polynomial.natDegree_smul_le _ _).trans ?_
    refine (Polynomial.natDegree_mul_le.trans (add_le_add Polynomial.natDegree_mul_le le_rfl)).trans ?_
    have h1 := (Polynomial.natDegree_pow_le (p := A) (n := (k.1 : ℕ))).trans (Nat.mul_le_mul_left _ hA)
    have h2 := (Polynomial.natDegree_pow_le (p := B) (n := (k.2 : ℕ))).trans (Nat.mul_le_mul_left _ hB)
    rw [Polynomial.natDegree_X_pow]
    obtain ⟨e, he⟩ : ∃ e, 2 * D = k.1 + k.2 + e := ⟨2 * D - k.1 - k.2, by omega⟩
    have h3 : 2 * D - k.1 - k.2 = e := by omega
    rw [h3]
    have h4 : 4 * N * D = 2 * N * (k.1 + k.2 + e) := by rw [← he]; ring
    rw [h4]
    nlinarith
  let Φ : (Fin D × Fin D → ℝ) →ₗ[ℝ] (Fin (4 * N * D + 1) → ℂ) :=
    { toFun := fun c m => (T c).coeff m
      map_add' := fun c d => by
        funext m; simp only [T, Pi.add_apply, add_smul, Finset.sum_add_distrib, Polynomial.coeff_add]
      map_smul' := fun a c => by
        funext m
        simp only [T, Pi.smul_apply, smul_assoc, ← Finset.smul_sum, Polynomial.coeff_smul,
          RingHom.id_apply] }
  have hker : LinearMap.ker Φ ≠ ⊥ := by
    refine LinearMap.ker_ne_bot_of_finrank_lt ?_
    rw [Module.finrank_pi_fintype]
    simp only [Complex.finrank_real_complex, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Module.finrank_fintype_fun_eq_card, Fintype.card_prod, smul_eq_mul]
    rw [hD]; nlinarith
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hTc : T c = 0 := by
    ext m
    rw [Polynomial.coeff_zero]
    by_cases hm : m < 4 * N * D + 1
    · exact congrFun (LinearMap.mem_ker.mp hc) ⟨m, hm⟩
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt ((hT c).trans_le (not_lt.mp hm))
  let mon (k : Fin D × Fin D) : Fin 2 →₀ ℕ := Finsupp.single 0 (k.1 : ℕ) + Finsupp.single 1 (k.2 : ℕ)
  have hmon : Function.Injective mon := by
    intro k l hkl
    have h1 := DFunLike.congr_fun hkl 0
    have h2 := DFunLike.congr_fun hkl 1
    simp [mon] at h1 h2
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  refine ⟨∑ k, monomial (mon k) (c k), fun h => hc0 ?_, fun s => ?_⟩
  · funext l
    have := congrArg (coeff (mon l)) h
    rw [coeff_sum, Finset.sum_eq_single l] at this
    · simpa using this
    · intro k _ hk
      rw [coeff_monomial, if_neg fun e => hk (hmon e)]
    · simp
  · set z := Complex.exp (s * Complex.I) with hz
    have hz0 : z ≠ 0 := Complex.exp_ne_zero _
    have h1 : ((eval ![x s, y s] (∑ k, monomial (mon k) (c k)) : ℝ) : ℂ) * z ^ (2 * N * D) =
        (T c).eval z := by
      simp only [T, map_sum, Polynomial.eval_finsetSum, Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      have e1 : eval ![x s, y s] (monomial (mon k) (c k)) = c k * (x s ^ (k.1 : ℕ) * y s ^ (k.2 : ℕ)) := by
        rw [eval_monomial, Finsupp.prod_fintype _ _ (by simp)]
        simp [mon, Fin.prod_univ_two]
      have e2 : 2 * N * D = N * k.1 + N * k.2 + N * (2 * D - k.1 - k.2) := by
        rw [← mul_add, ← mul_add]
        have : (k.1 : ℕ) + k.2 + (2 * D - k.1 - k.2) = 2 * D := by omega
        rw [this]; ring
      rw [e1, Polynomial.eval_smul, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_pow, Polynomial.eval_pow, Polynomial.eval_X, ← hx, ← hy, e2, pow_add, pow_add,
        Complex.real_smul]
      push_cast
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      ring
    rw [hTc, Polynomial.eval_zero] at h1
    have := (mul_eq_zero.mp h1).resolve_right (pow_ne_zero _ hz0)
    exact_mod_cast this

theorem trig (d N : ℕ) (hd : d ≤ N) (s : ℝ) :
    ((Real.cos (d * s) : ℝ) : ℂ) * Complex.exp (s * Complex.I) ^ N =
      (1 / 2) * (Complex.exp (s * Complex.I) ^ (N + d) + Complex.exp (s * Complex.I) ^ (N - d)) ∧
    ((Real.sin (d * s) : ℝ) : ℂ) * Complex.exp (s * Complex.I) ^ N =
      (-Complex.I / 2) * (Complex.exp (s * Complex.I) ^ (N + d) - Complex.exp (s * Complex.I) ^ (N - d)) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hd
  have hz0 : Complex.exp (s * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have e1 : Complex.exp (((d * s : ℝ) : ℂ) * Complex.I) = Complex.exp (s * Complex.I) ^ d := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have e2 : Complex.exp (-((d * s : ℝ) : ℂ) * Complex.I) = (Complex.exp (s * Complex.I) ^ d)⁻¹ := by
    rw [← e1, ← Complex.exp_neg]; congr 1; ring
  rw [Complex.ofReal_cos, Complex.ofReal_sin, Complex.cos, Complex.sin, e1, e2, Nat.add_sub_cancel_left]
  constructor
  · field_simp; ring
  · field_simp; ring

theorem rational {a b l : ℝ} (p d : ℕ) (hd : 0 < d) (hl : l = p / d) :
    ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ ∀ t : ℝ,
      eval ![a * Real.cos t + b * Real.cos (l * t), a * Real.sin t - b * Real.sin (l * t)] P = 0 := by
  have hdeg : ∀ (c c' : ℂ) (e : ℕ), e ≤ p + d → (Polynomial.C c * Polynomial.X ^ (p + d + e) +
      Polynomial.C c' * Polynomial.X ^ (p + d - e) : Polynomial ℂ).natDegree ≤ 2 * (p + d) := by
    intro c c' e he
    refine Polynomial.natDegree_add_le_of_degree_le ?_ ?_
    · exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
    · exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  obtain ⟨P, hP, h⟩ := exists_poly (p + d) (by omega)
    (fun s => a * Real.cos (d * s) + b * Real.cos (p * s))
    (fun s => a * Real.sin (d * s) - b * Real.sin (p * s))
    ((Polynomial.C (a / 2 : ℂ) * Polynomial.X ^ (p + d + d) +
        Polynomial.C (a / 2 : ℂ) * Polynomial.X ^ (p + d - d)) +
      (Polynomial.C (b / 2 : ℂ) * Polynomial.X ^ (p + d + p) +
        Polynomial.C (b / 2 : ℂ) * Polynomial.X ^ (p + d - p)))
    ((Polynomial.C (-Complex.I * a / 2 : ℂ) * Polynomial.X ^ (p + d + d) +
        Polynomial.C (Complex.I * a / 2 : ℂ) * Polynomial.X ^ (p + d - d)) +
      (Polynomial.C (Complex.I * b / 2 : ℂ) * Polynomial.X ^ (p + d + p) +
        Polynomial.C (-Complex.I * b / 2 : ℂ) * Polynomial.X ^ (p + d - p)))
    (Polynomial.natDegree_add_le_of_degree_le (hdeg _ _ d (by omega)) (hdeg _ _ p (by omega)))
    (Polynomial.natDegree_add_le_of_degree_le (hdeg _ _ d (by omega)) (hdeg _ _ p (by omega)))
    (fun s => by
      have h1 := (trig d (p + d) (by omega) s).1
      have h2 := (trig p (p + d) (by omega) s).1
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X]
      rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul]
      linear_combination (a : ℂ) * h1 + (b : ℂ) * h2)
    (fun s => by
      have h1 := (trig d (p + d) (by omega) s).2
      have h2 := (trig p (p + d) (by omega) s).2
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X]
      rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul]
      linear_combination (a : ℂ) * h1 - (b : ℂ) * h2)
  refine ⟨P, hP, fun t => ?_⟩
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have := h (t / d)
  have e1 : (d : ℝ) * (t / d) = t := by field_simp
  have e2 : (p : ℝ) * (t / d) = l * t := by rw [hl]; ring
  simp only [e1, e2] at this
  exact this

end W4fMo62543

open W4fMo62543 OMA.S_mo_62543_c2 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_62543_c2.main := by
  intro R r hr hR
  refine ⟨prime R r, ?_⟩
  have hl : (R - r) / r = R / r - 1 := by rw [sub_div, div_self hr.ne']
  constructor
  · intro h
    by_contra hirr
    rw [irrational_iff_ne_rational] at hirr
    push Not at hirr
    have hpos : 0 < (R - r) / r := div_pos (by linarith) hr
    have hrat : ∃ q : ℚ, (q : ℝ) = (R - r) / r := by
      obtain ⟨a, b, hb, hab⟩ := hirr
      exact ⟨a / b - 1, by rw [hl, hab]; push_cast; rfl⟩
    obtain ⟨q, hq⟩ := hrat
    have hq0 : 0 < q := by rw [← hq] at hpos; exact_mod_cast hpos
    obtain ⟨P, hP, hv⟩ := rational (a := R - r) (b := r) (l := (R - r) / r) q.num.toNat q.den q.pos (by
      rw [← hq]
      have h1 : ((q.num.toNat : ℕ) : ℤ) = q.num := Int.toNat_of_nonneg (Rat.num_pos.mpr hq0).le
      have h2 : ((q.num.toNat : ℕ) : ℝ) = (q.num : ℝ) := by exact_mod_cast h1
      rw [h2]; exact Rat.cast_def q)
    have : P ∈ vanishingIdeal ℝ (Set.range (hypo R r)) := (mem_iff R r P).mpr hv
    rw [h] at this
    exact hP (by simpa using this)
  · intro hirr
    rw [eq_bot_iff]
    intro P hP
    have hv := (mem_iff R r P).mp hP
    have : Irrational ((R - r) / r) := by
      rw [hl]; simpa using hirr.sub_natCast 1
    exact (Submodule.mem_bot _).mpr
      (zero_of_indep (by linarith : 0 < R - r) hr P (indep this P hv))
