import OMAStatements.S_oeis_a094822_c2
import Mathlib

/-! Proof of `OMA.S_oeis_a094822_c2.main`.
Conjunct (i) is proved by the merged proof of oeis-a094822 on upstream main by @justusklocke-cloud
(PR #9726), copied below with its namespace renamed and its final theorem turned into
`parent_main`; its own header comment follows unchanged. Conjuncts (ii) and (iii) are proved
after it, from the series `B0` with coefficients q(i)/i!. -/

/-!
Proof. For f : ℕ → ℤ let S f n = ∑_{i+j=n} C(n,i) 3^j f(i), so a n = S q n. Pascal's rule gives
S f (n+1) = 3 S f n + S (f(·+1)) n (`h1`), absorption gives S (i f(i)) (m+1) = (m+1) S (f(·+1)) m
(`h3`), and q(i+1) = (3 i + 1) q(i). Together: a(m+2) = (3 m + 7) a(m+1) - 9 (m+1) a(m) (`r`).
Periodicity mod k: the triples (n, a n, a (n+1)) mod k take finitely many values, and by `r`
each triple determines the next one.
-/

namespace OMA.P_oeis_a094822_c2

open OMA.S_oeis_a094822_c2 Finset

private lemma step (m : ℕ) :
    a (m+1+1) = (3*m+7)*a (m+1)-9*(m+1)*a m := by
  let b (n : ℕ) := ∑ ij ∈ antidiagonal n, (n.choose ij.1 : ℤ)*(3^ij.2*q (ij.1+1))
  have e (n : ℕ) : a (n+1) = 3*a n + b n := by
    unfold a weight b
    rw [sum_antidiagonal_choose_succ_mul (fun i j => (3:ℤ)^j*q i),mul_sum]
    congr 1
    · exact sum_congr rfl fun _ _ => by ring
    · exact sum_congr rfl fun ij h => by
        rw [Nat.choose_symm_of_eq_add (mem_antidiagonal.mp h).symm]
  have f : b (m+1)-a (m+1) = 3*(m+1)*b m := by
    unfold b a weight
    rw [← sum_sub_distrib,Nat.sum_antidiagonal_succ,mul_sum]
    simp only [q,prod_range_succ,Nat.cast_zero,mul_zero,zero_add,mul_one,sub_self]
    refine sum_congr rfl fun ij _ => ?_
    have h := congrArg (Nat.cast (R := ℤ)) (Nat.add_one_mul_choose_eq m ij.1)
    push_cast at h ⊢
    grind
  linear_combination e (m+1) + f - 3*(m+1)*e m

theorem parent_main :
    (∀ n : ℕ, 2 ≤ n → a n-(3*(n:ℤ)+1)*a (n-1)+9*((n:ℤ)-1)*a (n-2)=0) ∧
    (∀ k : ℕ, 0<k → ∃ N p : ℕ, 0<p ∧ ∀ n, N ≤ n →
      Int.ModEq (k:ℤ) (a (n+p)) (a n)) := by
  constructor
  · rintro (_|_|m) h <;> try omega
    simp only [Nat.add_sub_cancel,step]
    push_cast
    ring
  intro k hk
  have : NeZero k := ⟨hk.ne'⟩
  let t (i : ℕ) : ZMod k × ZMod k × ZMod k := (i,a i,a (i+1))
  obtain ⟨x,y,h,e⟩ := Set.finite_univ.exists_lt_map_eq_of_forall_mem (f := t)
    (fun _ => Set.mem_univ _)
  refine ⟨x,y-x,by omega,fun n hn => ?_⟩
  suffices t (n+(y-x)) = t n from (ZMod.intCast_eq_intCast_iff ..).mp
    (congrArg (fun v => v.2.1) this)
  induction n, hn using Nat.le_induction with
  | base => rwa [Nat.add_sub_of_le h.le,eq_comm]
  | succ n hn ih =>
    rw [Nat.succ_add]
    simp only [t,Prod.mk.injEq] at ih
    simp only [t,Nat.succ_eq_add_one,step]
    push_cast at ih ⊢
    rw [ih.1,ih.2.1,ih.2.2]

/-! The e.g.f. part. -/

open PowerSeries

/-- The binomial series of (1-3x)^(-1/3): coefficient q(i)/i!. -/
noncomputable def B0 : ℚ⟦X⟧ := PowerSeries.mk fun i => (q i : ℚ) / i.factorial

lemma q_succ (i : ℕ) : q (i+1) = (3*i+1) * q i := by
  simp [q, Finset.prod_range_succ]; ring

lemma three_eq : (3 : ℚ⟦X⟧) = C (3 : ℚ) := (map_ofNat C 3).symm

lemma cc_B0 : constantCoeff B0 = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, B0, coeff_mk]; norm_num [q]

lemma B0_ode : (1 - 3 * X) * d⁄dX ℚ B0 = B0 := by
  ext n
  rw [sub_mul, one_mul, map_sub, three_eq, mul_assoc, coeff_C_mul]
  rcases n with _ | n
  · simp [coeff_derivative, B0, q]
  · rw [coeff_succ_X_mul, coeff_derivative, coeff_derivative]
    simp only [B0, coeff_mk]
    rw [q_succ (n+1), q_succ n, Nat.factorial_succ (n+1), Nat.factorial_succ n]
    push_cast
    field_simp
    ring

lemma deriv_zero_eq (F : ℚ⟦X⟧) (h : d⁄dX ℚ F = 0) : F = C (constantCoeff F) := by
  ext n
  rcases n with _ | n
  · simp
  · have := congrArg (coeff n) h
    rw [coeff_derivative, map_zero] at this
    rw [coeff_C, if_neg (by omega)]
    have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
    exact (mul_eq_zero.mp this).resolve_right hn

lemma B0_cube : B0 ^ 3 * (1 - 3 * X) = 1 := by
  have hd : d⁄dX ℚ (B0 ^ 3 * (1 - 3 * X)) = 0 := by
    have h1 : d⁄dX ℚ (1 - 3 * X : ℚ⟦X⟧) = -3 := by
      rw [three_eq, map_sub, Derivation.leibniz, derivative_C, derivative_X]; simp
    rw [Derivation.leibniz, Derivation.leibniz_pow, h1]
    simp only [smul_eq_mul, nsmul_eq_mul]
    have := B0_ode
    linear_combination (3 * B0 ^ 2) * this
  rw [deriv_zero_eq _ hd]
  simp [cc_B0]

lemma unique_B (B : ℚ⟦X⟧) (h0 : constantCoeff B = 1) (h : B ^ 3 * (1 - 3 * X) = 1) :
    B = B0 := by
  have hne : (1 - 3 * X : ℚ⟦X⟧) ≠ 0 := by
    intro h'; have := congrArg constantCoeff h'; simp at this
  have h3 : (B ^ 3 - B0 ^ 3) * (1 - 3 * X) = 0 := by rw [sub_mul, h, B0_cube, sub_self]
  have h3' : (B - B0) * (B ^ 2 + B * B0 + B0 ^ 2) = 0 := by
    have := (mul_eq_zero.mp h3).resolve_right hne
    linear_combination this
  have hne2 : B ^ 2 + B * B0 + B0 ^ 2 ≠ 0 := by
    intro h'; have := congrArg constantCoeff h'; simp [h0, cc_B0] at this; norm_num at this
  exact sub_eq_zero.mp ((mul_eq_zero.mp h3').resolve_right hne2)

lemma coeff_E (n : ℕ) : coeff n (rescale (3 : ℚ) (exp ℚ)) = (3 : ℚ) ^ n / n.factorial := by
  rw [coeff_rescale, coeff_exp]; simp [div_eq_mul_inv]

lemma egf_coeff (n : ℕ) : (a n : ℚ) = n.factorial * coeff n (rescale (3 : ℚ) (exp ℚ) * B0) := by
  rw [mul_comm (rescale (3 : ℚ) (exp ℚ)) B0, coeff_mul, Finset.mul_sum, a]
  push_cast
  refine Finset.sum_congr rfl fun ij hij => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hij
  rw [weight, B0, coeff_mk, coeff_E, ← hij]
  have hc := Nat.add_choose_mul_factorial_mul_factorial ij.1 ij.2
  have h1 : (ij.1.factorial : ℚ) ≠ 0 := by positivity
  have h2 : (ij.2.factorial : ℚ) ≠ 0 := by positivity
  rw [← hc]
  push_cast
  field_simp
  rw [Nat.choose_symm_add]
  ring

lemma dE : d⁄dX ℚ (rescale (3 : ℚ) (exp ℚ)) = 3 * rescale (3 : ℚ) (exp ℚ) := by
  ext n
  rw [coeff_derivative, three_eq, coeff_C_mul, coeff_E, coeff_E, Nat.factorial_succ]
  push_cast
  field_simp
  ring

lemma egf_ode : (1 - 3 * X) * d⁄dX ℚ (rescale (3 : ℚ) (exp ℚ) * B0) =
    (4 - 9 * X) * (rescale (3 : ℚ) (exp ℚ) * B0) := by
  rw [Derivation.leibniz, dE]
  simp only [smul_eq_mul]
  have := B0_ode
  linear_combination (rescale (3 : ℚ) (exp ℚ)) * this

end OMA.P_oeis_a094822_c2

open OMA.P_oeis_a094822_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a094822_c2.main :=
  ⟨parent_main, ⟨B0, cc_B0, B0_cube⟩, fun B h0 h => by
    rw [unique_B B h0 h]; exact ⟨egf_coeff, egf_ode⟩⟩
