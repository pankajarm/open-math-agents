import OMAStatements.S_oeis_a354253_c2
import Mathlib

open OMA.S_oeis_a354253_c2 Nat Finset

namespace A354253c2Proof

/-! Part (i): the merged proof of the parent (proofs/oeis-a354253.lean, @grp06, PR #28434),
copied with its lemmas inside this namespace. -/

-- The power congruence and Stirling expansion follow the proof of A052895.
lemma P : ∀ n k d, k ≤ n → φ k ∣ d → ∀ a, a ^ (n + d) ≡ a ^ n [MOD k]
  | 0, _, _, _, _, _ => by simp_all
  | n + 1, k, _, _, ⟨t, rfl⟩, a => by
    by_cases h : a.Coprime k
    simpa [pow_add, pow_mul] using ((ModEq.pow_totient h).pow t).mul_left _
    obtain ⟨p, q, ⟨b, e⟩, c, rfl⟩ := Prime.not_coprime_iff_dvd.1 h
    have := ((P n c _ (by nlinarith [q.two_le])
      ((totient_dvd_of_dvd ⟨p, mul_comm ..⟩).mul_right t) a).mul_left b).mul_left' p
    grind

lemma Q k : ∀ n j, stirlingSecond n j * j ! =
    ∑ i ∈ range (j + 1), (-1 : ZMod k) ^ (i + j) * choose j i * i ^ n
  | n, 0 => by cases n <;> simp!
  | 0, j + 1 => by simpa! using sub_pow (1 : ZMod k) 1 (j + 1)
  | n + 1, j + 1 => by
    have g := Q k n (j + 1)
    simp! at *
    rw [add_mul, mul_assoc, g, mul_left_comm, Q]
    simp [sum_range_succ _ (j + 1), mul_add, mul_sum]
    rw [add_right_comm, ← sum_add_distrib]
    congr! 2 with i
    have := congr(($(choose_mul_succ_eq j i) : ZMod k))
    simp_all [le_of_lt]
    grind
    ring

theorem parent_main :
    ∀ k : ℕ, 0 < k →
      ∃ d : ℕ, 0 < d ∧ d ∣ k.totient ∧
        ∃ N : ℕ, ∀ n : ℕ, N ≤ n → a (n + d) % k = a n % k := by
  intro k hk
  refine ⟨φ k,totient_pos.mpr hk,dvd_rfl,k,fun n hn => ?_⟩
  have t (m j : ℕ) : 2^j * (2*j).factorial * stirlingSecond m j / j.factorial =
      (stirlingSecond m j * j.factorial) * (2^j * (2*j).choose j) := by
    rw [two_mul,← add_choose_mul_factorial_mul_factorial j j]
    apply Nat.div_eq_of_eq_mul_left (factorial_pos _)
    ring
  change a _ ≡ a n [MOD k]
  have := P n k _ hn dvd_rfl
  simp_all [← ZMod.natCast_eq_natCast_iff,a,Q]
  apply eventually_constant_sum
  · intro j _
    cases @dvd_factorial k j hk (by lia)
    simp_all [← Q]
  lia

/-! Part (ii): the e.g.f. of `a` is `1 / sqrt(9 - 8 * exp x)`. -/

open PowerSeries

/-- A linear first-order equation `f' = c * (f + w)` has at most one solution with a given
constant term. -/
lemma ode_unique {U V W : ℚ⟦X⟧} (c : ℚ)
    (hU : d⁄dX ℚ U = C c * (U + W)) (hV : d⁄dX ℚ V = C c * (V + W))
    (h0 : constantCoeff U = constantCoeff V) : U = V := by
  have key : ∀ m, coeff m U = coeff m V := by
    intro m
    induction m with
    | zero => simpa using h0
    | succ m ih =>
      have h1 := congr_arg (coeff m) hU
      have h2 := congr_arg (coeff m) hV
      rw [coeff_derivative, coeff_C_mul, map_add] at h1 h2
      have hne : (m : ℚ) + 1 ≠ 0 := by positivity
      apply mul_right_cancel₀ hne
      rw [h1, h2, ih]
  ext m
  exact key m

lemma derivative_exp : d⁄dX ℚ (exp ℚ) = exp ℚ := by
  ext n
  rw [coeff_derivative, coeff_exp, coeff_exp]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, Nat.factorial_succ]
  push_cast
  have h1 : (n : ℚ) + 1 ≠ 0 := by positivity
  have h2 : (n ! : ℚ) ≠ 0 := by positivity
  field_simp

/-- The e.g.f. of the column `j` of `S(n, j) * j!`. -/
noncomputable def Sg (j : ℕ) : ℚ⟦X⟧ :=
  mk fun n => (stirlingSecond n j * j ! : ℚ) / (n ! : ℚ)

lemma Sg_zero : Sg 0 = 1 := by
  ext n
  cases n <;> simp [Sg, coeff_one]

lemma Sg_deriv (j : ℕ) : d⁄dX ℚ (Sg (j + 1)) = C ((j : ℚ) + 1) * (Sg (j + 1) + Sg j) := by
  ext m
  rw [coeff_derivative, coeff_C_mul, map_add]
  simp only [Sg, coeff_mk, stirlingSecond_succ_succ, Nat.factorial_succ]
  push_cast
  have h1 : (m : ℚ) + 1 ≠ 0 := by positivity
  have h2 : (m ! : ℚ) ≠ 0 := by positivity
  field_simp

lemma Sg_eq : ∀ j : ℕ, Sg j = (exp ℚ - 1) ^ j
  | 0 => by simp [Sg_zero]
  | j + 1 => by
    apply ode_unique ((j : ℚ) + 1) (Sg_deriv j)
    · rw [derivative_pow, map_sub, derivative_exp, derivative_one, sub_zero, Sg_eq j,
        Nat.add_sub_cancel]
      rw [show (((j + 1 : ℕ) : ℚ⟦X⟧)) = C ((j : ℚ) + 1) by
        rw [map_add, map_one, map_natCast]; push_cast; rfl]
      ring
    · simp [Sg, constantCoeff_exp]

/-- The coefficients `2^j * C(2j, j)` of `1 / sqrt(1 - 8 y)`. -/
noncomputable def F : ℚ⟦X⟧ := mk fun j => (2 ^ j * centralBinom j : ℚ)

lemma F_ode : (1 - 8 * X) * d⁄dX ℚ F = 4 * F := by
  ext m
  cases m with
  | zero =>
    rw [sub_mul, map_sub, one_mul, mul_assoc, show (8 : ℚ⟦X⟧) = C 8 from (map_ofNat C 8).symm,
      coeff_C_mul, coeff_zero_X_mul, show (4 : ℚ⟦X⟧) = C 4 from (map_ofNat C 4).symm,
      coeff_C_mul, coeff_derivative]
    simp [F, centralBinom]
    norm_num
  | succ m =>
    have hc := succ_mul_centralBinom_succ (m + 1)
    have hq : ((m + 1 + 1 : ℕ) : ℚ) * (centralBinom (m + 1 + 1) : ℚ) =
        2 * (2 * ((m + 1 : ℕ) : ℚ) + 1) * (centralBinom (m + 1) : ℚ) := by exact_mod_cast hc
    rw [sub_mul, map_sub, one_mul, mul_assoc, show (8 : ℚ⟦X⟧) = C 8 from (map_ofNat C 8).symm,
      coeff_C_mul, coeff_succ_X_mul, show (4 : ℚ⟦X⟧) = C 4 from (map_ofNat C 4).symm,
      coeff_C_mul, coeff_derivative, coeff_derivative]
    simp only [F, coeff_mk]
    push_cast at hq ⊢
    rw [pow_succ 2 (m + 1)]
    linear_combination (2 : ℚ) ^ (m + 1) * 2 * hq

lemma F_sq : F ^ 2 * (1 - 8 * X) = 1 := by
  apply derivative.ext
  · rw [Derivation.leibniz, derivative_pow, derivative_one]
    have h8 : d⁄dX ℚ (1 - 8 * X : ℚ⟦X⟧) = -8 := by
      rw [map_sub, derivative_one, ← map_ofNat C, Derivation.leibniz, derivative_C, derivative_X]
      simp
    rw [h8]
    simp only [smul_eq_mul]
    have := F_ode
    simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]
    linear_combination (2 * F) * this
  · simp [F]

lemma hasSubst_exp : HasSubst (exp ℚ - 1) :=
  HasSubst.of_constantCoeff_zero' (by simp [constantCoeff_exp])

lemma egf_eq : mk (fun n => (a n : ℚ) / (n ! : ℚ)) = F.subst (exp ℚ - 1) := by
  have t (m j : ℕ) : 2^j * (2*j).factorial * stirlingSecond m j / j.factorial =
      (stirlingSecond m j * j.factorial) * (2^j * centralBinom j) := by
    rw [centralBinom_eq_two_mul_choose, two_mul, ← add_choose_mul_factorial_mul_factorial j j]
    apply Nat.div_eq_of_eq_mul_left (factorial_pos _)
    ring
  ext n
  rw [coeff_mk, coeff_subst' hasSubst_exp]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
  · simp only [a, t, ← Sg_eq, Sg, F, coeff_mk, smul_eq_mul]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  · intro j hj
    simp only [Function.mem_support, ne_eq] at hj
    by_contra hnot
    simp only [Finset.coe_range, Set.mem_Iio, not_lt] at hnot
    apply hj
    rw [← Sg_eq, Sg, coeff_mk, stirlingSecond_eq_zero_of_lt (by omega)]
    simp

theorem egf_main :
    (PowerSeries.mk (fun n => (a n : ℚ) / (n.factorial : ℚ))) ^ 2 *
      (9 - 8 * PowerSeries.exp ℚ) = 1 := by
  rw [egf_eq]
  have h9 : (9 - 8 * exp ℚ : ℚ⟦X⟧) = substAlgHom hasSubst_exp (1 - 8 * X : ℚ⟦X⟧) := by
    rw [map_sub, map_one, map_mul, substAlgHom_X, map_ofNat]
    ring
  rw [h9, ← coe_substAlgHom hasSubst_exp, ← map_pow, ← map_mul, F_sq, map_one]

end A354253c2Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a354253_c2.main :=
  ⟨A354253c2Proof.parent_main, A354253c2Proof.egf_main⟩
