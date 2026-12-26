import OMAStatements.S_mo_338244
import Mathlib

open Polynomial
namespace OMA_H_S

lemma cb {ι : Type*} (z : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) (s : Finset ι) :
    ∀ j, ‖(∏ i ∈ s, C (1/2 : ℂ) * (X - C (z i))).coeff j‖ ≤ 1 := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro j
    rw [Finset.prod_empty, coeff_one]
    split <;> simp
  | insert x s hx ih =>
    intro j
    rw [Finset.prod_insert hx, mul_assoc, coeff_C_mul, sub_mul, coeff_sub, coeff_C_mul, norm_mul]
    have h1 : ‖(X * ∏ i ∈ s, C (1/2 : ℂ) * (X - C (z i))).coeff j‖ ≤ 1 := by
      cases j with
      | zero => simp
      | succ j => rw [coeff_X_mul]; exact ih j
    have h2 : ‖z x * (∏ i ∈ s, C (1/2 : ℂ) * (X - C (z i))).coeff j‖ ≤ 1 := by
      rw [norm_mul]
      exact mul_le_one₀ (hz x) (norm_nonneg _) (ih j)
    have h3 := (norm_sub_le _ _).trans (add_le_add h1 h2)
    have : ‖(1/2 : ℂ)‖ = 1/2 := by norm_num
    rw [this]; linarith

end OMA_H_S

open OMA.S_mo_338244 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_338244.main := by
  intro n
  constructor
  · intro a f ha hf r δ hr hr1 hδ ζ hζ y hy
    have nz : ‖ζ‖ = 1 := hζ.norm'_eq_one (Nat.succ_ne_zero n)
    have nr : ‖(r:ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr.le]
    have inner : ∀ k, (∑ j ∈ Finset.range (n+1), (ζ^(k+1))^j)
        = if n+1 ∣ k+1 then ((n+1 : ℕ) : ℂ) else 0 := by
      intro k
      split
      · rename_i h
        rw [(hζ.pow_eq_one_iff_dvd _).2 h]
        simp
      · rename_i h
        have h1 : ζ^(k+1) ≠ 1 := fun e => h ((hζ.pow_eq_one_iff_dvd _).1 e)
        rw [geom_sum_eq h1, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one]
        simp
    set g : ℕ → ℂ := fun k => if n+1 ∣ k+1 then a k * (r:ℂ)^k else 0 with hg
    have S : HasSum (fun k => ((n+1 : ℕ) : ℂ) * g k)
        (∑ j ∈ Finset.range (n+1), ζ^j * f (r * ζ^j)) := by
      have : HasSum (fun k => ∑ j ∈ Finset.range (n+1), ζ^j * (a k * (r * ζ^j)^k))
          (∑ j ∈ Finset.range (n+1), ζ^j * f (r * ζ^j)) := by
        refine hasSum_sum fun j _ => (hf _ ?_).mul_left _
        rw [norm_mul, norm_pow, nz, one_pow, mul_one, nr]; exact hr1
      refine this.congr_fun fun k => ?_
      have : (∑ j ∈ Finset.range (n+1), ζ^j * (a k * (r * ζ^j)^k))
          = a k * (r:ℂ)^k * ∑ j ∈ Finset.range (n+1), (ζ^(k+1))^j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_pow, ← pow_mul, ← pow_mul, show (k+1)*j = j + j*k by ring, pow_add]
        ring
      rw [this, inner]
      simp only [hg]
      split <;> ring
    set T := (∑ j ∈ Finset.range (n+1), ζ^j * f (r * ζ^j)) / ((n+1 : ℕ) : ℂ) with hT
    have n0 : ((n+1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
    have S' : HasSum g T := by
      have := S.div_const ((n+1 : ℕ) : ℂ)
      refine this.congr_fun fun k => ?_
      rw [mul_div_cancel_left₀ _ n0]
    set F : ℕ → ℂ := fun k => g k - if k = n then a n * (r:ℂ)^n else 0 with hF
    have SF : HasSum F (T - a n * (r:ℂ)^n) := S'.sub (hasSum_ite_eq n _)
    have F0 : ∑ i ∈ Finset.range (n+1), F i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_range] at hi
      simp only [hF, hg]
      by_cases h : i = n
      · subst h; simp
      · rw [if_neg h, if_neg, sub_zero]
        intro d
        have := Nat.le_of_dvd (Nat.succ_pos i) d
        omega
    have S2 := (hasSum_nat_add_iff' (n+1)).2 SF
    rw [F0, sub_zero] at S2
    have geo : HasSum (fun k => r^(k+(n+1))) (r^(n+1) * (1-r)⁻¹) := by
      have := (hasSum_geometric_of_lt_one hr.le hr1).mul_left (r^(n+1))
      refine this.congr_fun fun k => ?_
      rw [pow_add, mul_comm]
    have B : ‖T - a n * (r:ℂ)^n‖ ≤ r^(n+1) * (1-r)⁻¹ := by
      rw [← S2.tsum_eq]
      refine tsum_of_norm_bounded geo fun k => ?_
      simp only [hF, hg]
      rw [if_neg (show k+(n+1) ≠ n by omega), sub_zero]
      split
      · rw [norm_mul, norm_pow, nr]
        exact mul_le_of_le_one_left (pow_nonneg hr.le _) (ha _)
      · rw [norm_zero]; exact pow_nonneg hr.le _
    have E : ‖∑ j ∈ Finset.range (n+1), ζ^j * (y j - f (r * ζ^j))‖ ≤ ((n+1 : ℕ) : ℝ) * δ := by
      refine (norm_sum_le _ _).trans ?_
      have : ∀ j ∈ Finset.range (n+1), ‖ζ^j * (y j - f (r * ζ^j))‖ ≤ δ := by
        intro j hj
        rw [norm_mul, norm_pow, nz, one_pow, one_mul]
        exact hy j (Finset.mem_range.1 hj)
      refine (Finset.sum_le_sum this).trans ?_
      simp
    have rn : (r:ℂ)^n ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.2 hr.ne')
    have split : extract n r ζ y - a n
        = (∑ j ∈ Finset.range (n+1), ζ^j * (y j - f (r * ζ^j))) / (((n+1 : ℕ) : ℂ) * (r:ℂ)^n)
          + (T - a n * (r:ℂ)^n) / (r:ℂ)^n := by
      have : (∑ j ∈ Finset.range (n+1), ζ^j * (y j - f (r * ζ^j)))
          = (∑ j ∈ Finset.range (n+1), ζ^j * y j) - ∑ j ∈ Finset.range (n+1), ζ^j * f (r * ζ^j) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [this, hT]
      unfold extract
      field_simp
      ring
    rw [split]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_div, norm_mul, norm_pow, nr, Complex.norm_natCast]
      have p : (0:ℝ) < ((n+1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos n)
      rw [div_le_iff₀ (mul_pos p (pow_pos hr n))]
      refine E.trans (le_of_eq ?_)
      have := (pow_pos hr n).ne'
      field_simp
    · rw [norm_div, norm_pow, nr, div_le_iff₀ (pow_pos hr n)]
      refine B.trans (le_of_eq ?_)
      rw [pow_succ]; ring
  · intro z hz
    refine ⟨∏ i, C (1/2 : ℂ) * (X - C (z i)), cb z hz _, ?_, fun i => ?_⟩
    · rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← map_pow, coeff_C_mul]
      have m : (∏ i, (X - C (z i))).Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
      have d : (∏ i, (X - C (z i))).natDegree = n := by
        rw [natDegree_finset_prod_X_sub_C_eq_card]; simp
      have := m.coeff_natDegree
      rw [d] at this
      rw [this, mul_one, div_pow, one_pow]
    · rw [eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
