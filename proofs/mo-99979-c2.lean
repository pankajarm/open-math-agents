import OMAStatements.S_mo_99979_c2
import Mathlib

namespace P99979
open OMA.S_mo_99979_c2 Filter Topology

/-- normalised coefficient `B_n(x)/n!` -/
noncomputable def c (x : ℝ) (n : ℕ) : ℝ := bern n x / n.factorial

noncomputable def L (x s : ℝ) : ℝ :=
  (1 - (s - ⌊s⌋₊)) * c x ⌊s⌋₊ + (s - ⌊s⌋₊) * c x (⌊s⌋₊ + 1)

noncomputable def B (s x : ℝ) : ℝ := Real.Gamma (s + 1) * L x s

lemma L_eq (x s : ℝ) (n : ℕ) (h0 : (n : ℝ) ≤ s) (h1 : s ≤ n + 1) :
    L x s = (1 - (s - n)) * c x n + (s - n) * c x (n + 1) := by
  rcases h1.lt_or_eq with h | h
  · have : ⌊s⌋₊ = n := (Nat.floor_eq_iff (le_trans (by positivity) h0)).2 ⟨h0, h⟩
    simp [L, this]
  · have : ⌊s⌋₊ = n + 1 := by rw [h]; exact_mod_cast Nat.floor_natCast (n + 1)
    rw [L, this, h]; push_cast; ring

lemma L_cont (x : ℝ) (N : ℕ) : ContinuousOn (L x) (Set.Icc 0 N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h : Set.Icc (0 : ℝ) ((N + 1 : ℕ) : ℝ) = Set.Icc 0 (N : ℝ) ∪ Set.Icc (N : ℝ) (N + 1) := by
      rw [Set.Icc_union_Icc_eq_Icc (by positivity) (by linarith)]; push_cast; rfl
    rw [h]
    refine ih.union_of_isClosed ?_ isClosed_Icc isClosed_Icc
    have : ContinuousOn (fun s : ℝ => (1 - (s - N)) * c x N + (s - N) * c x (N + 1))
        (Set.Icc (N : ℝ) (N + 1)) := by fun_prop
    exact this.congr fun s hs => L_eq x s N hs.1 hs.2

lemma c_deriv (n : ℕ) (x : ℝ) : HasDerivAt (fun y => c y (n + 1)) (c x n) x := by
  have h := (hasDerivAt_bernoulliFun (n + 1) x).div_const ((n + 1).factorial : ℝ)
  convert! h using 1
  have : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [Nat.factorial_succ]; push_cast at *
  simp only [c, bern, bernoulliFun, Nat.add_sub_cancel]
  have := Nat.cast_ne_zero (R := ℝ).2 n.factorial_ne_zero
  field_simp

lemma B_deriv (s : ℝ) (hs : 1 ≤ s) (x : ℝ) : HasDerivAt (B s) (s * B (s - 1) x) x := by
  obtain ⟨n, hn⟩ : ∃ n, ⌊s⌋₊ = n + 1 := Nat.exists_eq_succ_of_ne_zero
    (by have := (Nat.one_le_floor_iff s).2 hs; omega)
  obtain ⟨h0, h1⟩ := (Nat.floor_eq_iff (by linarith)).1 hn
  push_cast at h0 h1
  have e : L x (s - 1) = (1 - (s - 1 - n)) * c x n + (s - 1 - n) * c x (n + 1) :=
    L_eq x (s - 1) n (by linarith) (by linarith)
  have e2 : B s = fun y => Real.Gamma (s + 1) *
      ((1 - (s - 1 - n)) * c y (n + 1) + (s - 1 - n) * c y (n + 1 + 1)) := by
    funext y; rw [B, L_eq y s (n + 1) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  rw [e2, B, e, Real.Gamma_add_one (by linarith : s ≠ 0), sub_add_cancel]
  convert! ((((c_deriv n x).const_mul (1 - (s - 1 - n))).add
    ((c_deriv (n + 1) x).const_mul (s - 1 - n))).const_mul (s * Real.Gamma s)) using 1
  ring

lemma B_poly (s : ℝ) : ∃ p : Polynomial ℝ, ∀ x, B s x = p.eval x := by
  refine ⟨Polynomial.C (Real.Gamma (s + 1)) *
    (Polynomial.C ((1 - (s - ⌊s⌋₊)) / (⌊s⌋₊).factorial) *
        (Polynomial.bernoulli ⌊s⌋₊).map (algebraMap ℚ ℝ) +
      Polynomial.C ((s - ⌊s⌋₊) / (⌊s⌋₊ + 1).factorial) *
        (Polynomial.bernoulli (⌊s⌋₊ + 1)).map (algebraMap ℚ ℝ)), fun x => ?_⟩
  simp only [B, L, c, bern, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C]
  ring

lemma c_int (n : ℕ) : ∫ x in (0 : ℝ)..1, c x (n + 1) = 0 := by
  have h := integral_bernoulliFun_eq_zero (k := n + 1) (by omega)
  simp only [c, intervalIntegral.integral_div]
  simp only [bernoulliFun] at h
  simp only [bern, h, zero_div]

lemma c_cont (n : ℕ) : Continuous fun x => c x n := by
  unfold c bern; exact (Polynomial.continuous _).div_const _

lemma B_int (s : ℝ) (hs : 1 ≤ s) : ∫ x in (0 : ℝ)..1, B s x = 0 := by
  obtain ⟨n, hn⟩ : ∃ n, ⌊s⌋₊ = n + 1 := Nat.exists_eq_succ_of_ne_zero
    (by have := (Nat.one_le_floor_iff s).2 hs; omega)
  simp only [B, L, hn, intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_add
    (((c_cont _).intervalIntegrable _ _).const_mul _) (((c_cont _).intervalIntegrable _ _).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, c_int, c_int]
  simp

/-- A real power that is eventually a quotient of polynomials has an integer exponent. -/
lemma rat_pow (P Q : Polynomial ℝ) (hQ : Q ≠ 0) (k a : ℝ) (hk : k ≠ 0)
    (h : ∀ᶠ x in atTop, P.eval x = k * x ^ a * Q.eval x) : ∃ m : ℤ, a = m := by
  have hP : P ≠ 0 := by
    rintro rfl
    have h1 : ∀ᶠ x in atTop, Q.eval x = 0 := by
      filter_upwards [h, eventually_gt_atTop 0] with x hx h0
      have : x ^ a ≠ 0 := (Real.rpow_pos_of_pos h0 a).ne'
      simpa [hk, this] using hx.symm
    obtain ⟨M, hM⟩ := eventually_atTop.1 h1
    exact hQ (Polynomial.eq_zero_of_infinite_isRoot Q
      ((Set.Ici_infinite M).mono fun x hx => hM x hx))
  have eP := P.isEquivalent_atTop_lead
  have eQ := Q.isEquivalent_atTop_lead
  have lP := Polynomial.leadingCoeff_ne_zero.2 hP
  have lQ := Polynomial.leadingCoeff_ne_zero.2 hQ
  have e := eP.symm.trans (((Asymptotics.IsEquivalent.refl (u := fun x : ℝ => k * x ^ a)).mul
    eQ).congr_left (h.mono fun x hx => by simp [hx]))
  have hne : ∀ᶠ x : ℝ in atTop, ((fun x : ℝ => k * x ^ a) * fun x => Q.leadingCoeff * x ^ Q.natDegree) x ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with x h0
    have := (Real.rpow_pos_of_pos h0 a).ne'
    simp [hk, this, lQ, h0.ne']
  have t := (Asymptotics.isEquivalent_iff_tendsto_one hne).1 e
  set r : ℝ := (P.natDegree : ℝ) - a - Q.natDegree with hr
  have t2 : Tendsto (fun x : ℝ => x ^ r) atTop (𝓝 (k * Q.leadingCoeff / P.leadingCoeff)) := by
    have := t.const_mul (k * Q.leadingCoeff / P.leadingCoeff)
    rw [mul_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x h0
    have h2 := (Real.rpow_pos_of_pos h0 a).ne'
    have h3 := h0.ne'
    rw [hr, Real.rpow_sub h0, Real.rpow_sub h0, Real.rpow_natCast, Real.rpow_natCast]
    simp only [Pi.div_apply, Pi.mul_apply]
    field_simp
  rcases lt_trichotomy r 0 with h0 | h0 | h0
  · have := tendsto_rpow_neg_atTop (y := -r) (by linarith)
    rw [neg_neg] at this
    have := tendsto_nhds_unique t2 this
    exact absurd this (by positivity)
  · exact ⟨(P.natDegree : ℤ) - Q.natDegree, by push_cast; linarith⟩
  · exact absurd t2 (not_tendsto_nhds_of_tendsto_atTop (tendsto_rpow_atTop h0) _)

lemma no_rat (s : ℝ) (hs : ∀ m : ℤ, s ≠ m) (p q : Polynomial ℝ) (M : ℝ) (hq : q ≠ 0) :
    ¬ ∀ x : ℝ, M < x → 0 < x →
      p.eval (x + 1) / q.eval (x + 1) - p.eval x / q.eval x = s * x ^ (s - 1) := by
  intro h
  set p1 := p.comp (Polynomial.X + Polynomial.C 1)
  set q1 := q.comp (Polynomial.X + Polynomial.C 1)
  have hq1 : q1 ≠ 0 := by
    intro h0
    apply hq
    have := congrArg (fun r => r.comp (Polynomial.X - Polynomial.C 1)) h0
    simpa [q1, Polynomial.comp_assoc] using this
  have nz : ∀ r : Polynomial ℝ, r ≠ 0 → ∀ᶠ x in atTop, r.eval x ≠ 0 := by
    intro r hr
    have := r.roots.toFinset.finite_toSet.bddAbove
    obtain ⟨b, hb⟩ := this
    filter_upwards [eventually_gt_atTop b] with x hx h0
    exact absurd (hb (by simpa [hr] using h0 : x ∈ (r.roots.toFinset : Set ℝ))) (not_le.2 hx)
  obtain ⟨m, hm⟩ := rat_pow (p1 * q - p * q1) (q * q1) (mul_ne_zero hq hq1) s (s - 1)
    (by simpa using hs 0) (by
      filter_upwards [nz q hq, nz q1 hq1, eventually_gt_atTop 0, eventually_gt_atTop M] with x a b h0 hM
      rw [← h x hM h0]
      have b' : q.eval (x + 1) ≠ 0 := by simpa [q1] using b
      simp only [p1, q1, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_comp,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      field_simp)
  exact hs (m + 1) (by push_cast; linarith)

end P99979

open P99979 in
theorem OMA.solution : type_of% @OMA.S_mo_99979_c2.main := by
  refine ⟨⟨B, fun n x => ?_, fun s _ => B_poly s, fun x => ?_, B_deriv, B_int⟩, no_rat⟩
  · rw [B, L_eq x n n le_rfl (by linarith), Real.Gamma_nat_eq_factorial, c]
    have := Nat.cast_ne_zero (R := ℝ).2 n.factorial_ne_zero
    field_simp; ring
  · intro s hs
    have hs' : (0 : ℝ) ≤ s := hs
    have h1 : ContinuousWithinAt (L x) (Set.Ici 0) s := by
      refine ((L_cont x (⌊s⌋₊ + 1)) s ⟨hs, ?_⟩).mono_of_mem_nhdsWithin ?_
      · push_cast; exact (Nat.lt_floor_add_one s).le
      · rw [← Set.Ici_inter_Iic]
        refine inter_mem_nhdsWithin _ (Iic_mem_nhds ?_)
        push_cast; exact Nat.lt_floor_add_one s
    have h2 : ContinuousAt (fun s : ℝ => Real.Gamma (s + 1)) s := by
      have : DifferentiableAt ℝ Real.Gamma (s + 1) := Real.differentiableAt_Gamma fun m => by
        have : (0 : ℝ) ≤ m := by positivity
        linarith
      exact ContinuousAt.comp (f := fun s : ℝ => s + 1) this.continuousAt (by fun_prop)
    exact h2.continuousWithinAt.mul h1
