import OMAStatements.S_oeis_a134558_c2
import Mathlib

/-!
# Proof of `oeis-a134558-c2` (Upper incomplete gamma function definition and permanent identity)

- Part 1 (`perm_eq_a`): Preserved from the parent proofs of `oeis-a134558` by `@agchua`
  (PR 25269), `@romechenko` (PR 59613), `@CarrieYJL` (PR 141298), and `@Ixionnyu` (PR 402734,
  current proof on `main`).
- Parts 2 and 3 (`gamma_integrable`, `aGamma_eq_a`): Explicit closed-form antiderivative
  `F n t = -exp(-t) * ∑_{j=0..n} (n! / j!) * t^j` whose derivative telescopes to `t^n * exp(-t)`
  and whose limit at `+∞` is `0`, evaluated on `(k, ∞)` via
  `MeasureTheory.integrableOn_Ioi_deriv_of_nonneg'` and
  `MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg'`.
- Part 4 (`perm_eq_aGamma`): Direct consequence of Parts 1 and 3.

Credit: `@pankajarm`; extending `@agchua` (PR 25048, PR 25269), `@romechenko` (PR 59613),
`@CarrieYJL` (PR 141298), and `@Ixionnyu` (PR 402734, current proof on `main`).
-/

namespace A134558C2

open Equiv (Perm)
open OMA.S_oeis_a134558_c2 Finset

private lemma perm_expand (n k : ℕ) (σ : Perm (Fin n)) :
    ∏ i, (if σ i = i then k + 1 else 1) =
      ∑ t ∈ univ.powerset, if ∀ i ∈ t, σ i = i then k ^ t.card else 0 := by
  have e i : (if σ i = i then k + 1 else 1) = (if σ i = i then k else 0) + 1 := by split <;> rfl
  simp_rw [e, prod_add]
  refine sum_congr rfl fun t _ => ?_
  rw [prod_const_one, mul_one]
  split_ifs with h
  · rw [prod_congr rfl fun i hi => if_pos (h i hi), prod_const]
  · push Not at h
    obtain ⟨i, hi, e⟩ := h
    exact prod_eq_zero hi (if_neg e)

private lemma card_fix (n : ℕ) (t : Finset (Fin n)) :
    (univ.filter fun σ : Perm (Fin n) => ∀ i ∈ t, σ i = i).card = (n - t.card).factorial := by
  rw [← Fintype.card_subtype, Fintype.card_congr ((Equiv.subtypeEquivRight fun σ => by simp).trans
    (Equiv.Perm.subtypeEquivSubtypePerm (· ∉ t)).symm), Fintype.card_perm,
    Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]

private lemma perm_eq_a (n k : ℕ) : (M n k).permanent = a n k := by
  show ∑ σ : Perm (Fin n), ∏ i, (if σ i = i then k + 1 else 1) = _
  simp_rw [perm_expand]
  rw [sum_comm]
  simp_rw [← sum_filter, sum_const, smul_eq_mul, card_fix]
  refine (sum_powerset_apply_card fun j => (n - j).factorial * k ^ j).trans ?_
  rw [card_univ, Fintype.card_fin, a]
  refine (sum_congr rfl fun j hj => ?_).trans
    (sum_range_reflect (fun m => m.factorial * n.choose m * k ^ (n - m)) _)
  have h := Nat.le_of_lt_succ (mem_range.1 hj)
  rw [Nat.add_sub_cancel, Nat.choose_symm h, Nat.sub_sub_self h, smul_eq_mul]
  ring

private noncomputable def P (n : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), ((n.factorial : ℝ) / (j.factorial : ℝ)) * t ^ j

private noncomputable def F (n : ℕ) (t : ℝ) : ℝ :=
  -Real.exp (-t) * P n t

private lemma hasDerivAt_F (n : ℕ) (t : ℝ) :
    HasDerivAt (F n) (t ^ n * Real.exp (-t)) t := by
  have hP : HasDerivAt (P n)
      (∑ j ∈ Finset.range (n + 1),
        ((n.factorial : ℝ) / (j.factorial : ℝ)) * ((j : ℝ) * t ^ (j - 1))) t := by
    unfold P
    have hfun : (fun x : ℝ => ∑ j ∈ Finset.range (n + 1),
        ((n.factorial : ℝ) / (j.factorial : ℝ)) * x ^ j) =
      ∑ j ∈ Finset.range (n + 1),
        fun x : ℝ => ((n.factorial : ℝ) / (j.factorial : ℝ)) * x ^ j := by
      ext x; simp
    rw [hfun]
    have hsum := HasDerivAt.sum (u := Finset.range (n + 1))
      (A := fun j (x : ℝ) => ((n.factorial : ℝ) / (j.factorial : ℝ)) * x ^ j)
      (A' := fun j => ((n.factorial : ℝ) / (j.factorial : ℝ)) * ((j : ℝ) * t ^ (j - 1)))
      (x := t)
      (fun j _ => (hasDerivAt_pow j t).const_mul ((n.factorial : ℝ) / (j.factorial : ℝ)))
    simpa using hsum
  have hP_diff :
      P n t - ∑ j ∈ Finset.range (n + 1),
        ((n.factorial : ℝ) / (j.factorial : ℝ)) * ((j : ℝ) * t ^ (j - 1)) = t ^ n := by
    have hshift :
        ∑ j ∈ Finset.range (n + 1),
          ((n.factorial : ℝ) / (j.factorial : ℝ)) * ((j : ℝ) * t ^ (j - 1)) =
        ∑ i ∈ Finset.range n, ((n.factorial : ℝ) / (i.factorial : ℝ)) * t ^ i := by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
      apply Finset.sum_congr rfl
      intro i _
      have hi1 : ((i + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hfac : ((i + 1).factorial : ℝ) = ((i + 1 : ℕ) : ℝ) * (i.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_succ i
      rw [Nat.add_sub_cancel, hfac]
      field_simp [hi1]
    rw [hshift]
    unfold P
    rw [Finset.sum_range_succ]
    have hn_ne : (n.factorial : ℝ) ≠ 0 := by positivity
    have hdiv : (n.factorial : ℝ) / (n.factorial : ℝ) = 1 := div_self hn_ne
    rw [hdiv, one_mul]
    ring
  have hexp : HasDerivAt (fun x : ℝ => -Real.exp (-x)) (Real.exp (-t)) t := by
    have h1 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-t) * (-1)) t :=
      (hasDerivAt_neg t).exp
    have h2 : HasDerivAt (fun x : ℝ => (-1 : ℝ) * Real.exp (-x)) ((-1 : ℝ) * (Real.exp (-t) * (-1))) t :=
      h1.const_mul (-1)
    simpa using h2
  have hmul := hexp.mul hP
  have hval : Real.exp (-t) * P n t + (-Real.exp (-t)) *
      (∑ j ∈ Finset.range (n + 1),
        ((n.factorial : ℝ) / (j.factorial : ℝ)) * ((j : ℝ) * t ^ (j - 1))) =
      t ^ n * Real.exp (-t) := by
    calc Real.exp (-t) * P n t + (-Real.exp (-t)) *
          (∑ j ∈ Finset.range (n + 1),
            ((n.factorial : ℝ) / (j.factorial : ℝ)) * ((j : ℝ) * t ^ (j - 1)))
        = Real.exp (-t) * (P n t - ∑ j ∈ Finset.range (n + 1),
            ((n.factorial : ℝ) / (j.factorial : ℝ)) * ((j : ℝ) * t ^ (j - 1))) := by ring
      _ = Real.exp (-t) * t ^ n := by rw [hP_diff]
      _ = t ^ n * Real.exp (-t) := by ring
  rw [hval] at hmul
  exact hmul

private lemma tendsto_F_atTop (n : ℕ) :
    Filter.Tendsto (F n) Filter.atTop (nhds 0) := by
  have hrew : F n = fun t : ℝ =>
      ∑ j ∈ Finset.range (n + 1),
        (-((n.factorial : ℝ) / (j.factorial : ℝ))) * (t ^ j * Real.exp (-t)) := by
    ext t
    unfold F P
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hrew]
  have hsum : Filter.Tendsto
      (fun t : ℝ => ∑ j ∈ Finset.range (n + 1),
        (-((n.factorial : ℝ) / (j.factorial : ℝ))) * (t ^ j * Real.exp (-t)))
      Filter.atTop (nhds (∑ _j ∈ Finset.range (n + 1), (0 : ℝ))) := by
    refine tendsto_finsetSum _ fun j _ => ?_
    simpa using (tendsto_const_nhds (x := -((n.factorial : ℝ) / (j.factorial : ℝ)))).mul
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j)
  simpa using hsum

private lemma gamma_integrable (n k : ℕ) :
    MeasureTheory.IntegrableOn (fun t : ℝ => t ^ n * Real.exp (-t)) (Set.Ioi (k : ℝ)) := by
  refine MeasureTheory.integrableOn_Ioi_deriv_of_nonneg'
    (fun x _ => hasDerivAt_F n x) ?_ (tendsto_F_atTop n)
  intro x hx
  have hx0 : (0 : ℝ) ≤ x := le_trans (Nat.cast_nonneg k) (le_of_lt hx)
  exact mul_nonneg (pow_nonneg hx0 n) (Real.exp_pos (-x)).le

private lemma P_eq_a (n k : ℕ) : P n (k : ℝ) = (a n k : ℝ) := by
  unfold P a
  rw [Nat.cast_sum]
  rw [← Finset.sum_range_reflect (fun m => ((m.factorial * n.choose m * k ^ (n - m) : ℕ) : ℝ)) (n + 1)]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [Nat.add_sub_cancel, Nat.sub_sub_self hjn]
  have hfac : n.choose (n - j) * (n - j).factorial * j.factorial = n.factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial hjn
    rw [Nat.choose_symm hjn]
    linarith
  have hfacR : (n.choose (n - j) : ℝ) * ((n - j).factorial : ℝ) * (j.factorial : ℝ) =
      (n.factorial : ℝ) := by
    exact_mod_cast hfac
  have hj_ne : (j.factorial : ℝ) ≠ 0 := by positivity
  push_cast
  rw [← hfacR]
  field_simp [hj_ne]

private lemma aGamma_eq_a (n k : ℕ) : aGamma n k = (a n k : ℝ) := by
  unfold aGamma upperGamma
  rw [Nat.add_sub_cancel]
  have hint : ∫ t in Set.Ioi (k : ℝ), t ^ n * Real.exp (-t) = 0 - F n (k : ℝ) := by
    refine MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg'
      (fun x _ => hasDerivAt_F n x) ?_ (tendsto_F_atTop n)
    intro x hx
    have hx0 : (0 : ℝ) ≤ x := le_trans (Nat.cast_nonneg k) (le_of_lt hx)
    exact mul_nonneg (pow_nonneg hx0 n) (Real.exp_pos (-x)).le
  rw [hint]
  unfold F
  have hexp : Real.exp (-(k : ℝ)) * Real.exp (k : ℝ) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc (0 - -Real.exp (-(k : ℝ)) * P n (k : ℝ)) * Real.exp (k : ℝ)
      = (Real.exp (-(k : ℝ)) * Real.exp (k : ℝ)) * P n (k : ℝ) := by ring
    _ = 1 * P n (k : ℝ) := by rw [hexp]
    _ = (a n k : ℝ) := by rw [one_mul, P_eq_a]

private lemma perm_eq_aGamma (n k : ℕ) : ((M n k).permanent : ℝ) = aGamma n k := by
  rw [perm_eq_a, aGamma_eq_a]

end A134558C2

theorem OMA.solution : type_of% @OMA.S_oeis_a134558_c2.main :=
  ⟨A134558C2.perm_eq_a, A134558C2.gamma_integrable, A134558C2.aGamma_eq_a, A134558C2.perm_eq_aGamma⟩
