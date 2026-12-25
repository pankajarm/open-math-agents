import OMAStatements.S_mo_395428
import Mathlib

namespace OMA_H_S

noncomputable def w (α : ℕ → ℂ) (n : ℕ →₀ ℕ) : ℂ :=
  n.prod (fun j k => α j ^ k / (Real.sqrt (k.factorial) : ℂ))

lemma w_step (α : ℕ → ℂ) (n : ℕ →₀ ℕ) (j : ℕ) :
    (Real.sqrt (n j + 1) : ℂ) * w α (n + Finsupp.single j 1) = α j * w α n := by
  classical
  set s := insert j n.support with hs
  have h1 : n.support ⊆ s := Finset.subset_insert _ _
  have h2 : (n + Finsupp.single j 1).support ⊆ s := by
    intro i hi
    by_cases h : i = j
    · simp [hs, h]
    · apply h1
      simpa [Finsupp.single_apply, Ne.symm h] using hi
  have hj : j ∈ s := Finset.mem_insert_self _ _
  unfold w
  rw [Finsupp.prod_of_support_subset _ h1 _ (by simp),
    Finsupp.prod_of_support_subset _ h2 _ (by simp),
    ← Finset.mul_prod_erase s _ hj, ← Finset.mul_prod_erase s _ hj]
  have he : ∏ i ∈ s.erase j, α i ^ ((n + Finsupp.single j 1 : ℕ →₀ ℕ) i) /
        (Real.sqrt (((n + Finsupp.single j 1 : ℕ →₀ ℕ) i).factorial) : ℂ)
      = ∏ i ∈ s.erase j, α i ^ (n i) / (Real.sqrt ((n i).factorial) : ℂ) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    have : j ≠ i := (Finset.ne_of_mem_erase hi).symm
    simp [Finsupp.single_apply, this]
  rw [he]
  have hv : (n + Finsupp.single j 1 : ℕ →₀ ℕ) j = n j + 1 := by simp
  rw [hv, Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), pow_succ]
  have a : (Real.sqrt (n j + 1) : ℂ) ≠ 0 := by
    have : 0 < Real.sqrt (n j + 1) := Real.sqrt_pos.2 (by positivity)
    exact_mod_cast this.ne'
  have b : (Real.sqrt ((n j).factorial) : ℂ) ≠ 0 := by
    have : 0 < Real.sqrt ((n j).factorial) :=
      Real.sqrt_pos.2 (by exact_mod_cast Nat.factorial_pos _)
    exact_mod_cast this.ne'
  push_cast
  field_simp

lemma norm_w (α : ℕ → ℂ) (n : ℕ →₀ ℕ) (s : Finset ℕ) (h : n.support ⊆ s) :
    ‖w α n‖ ^ 2 = ∏ j ∈ s, (‖α j‖ ^ 2) ^ (n j) / ((n j).factorial : ℝ) := by
  unfold w
  rw [Finsupp.prod_of_support_subset _ h _ (by simp), norm_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [norm_div, norm_pow, div_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (Nat.cast_nonneg _), ← pow_mul, ← pow_mul, mul_comm]

lemma summ (α : ℕ → ℂ) (hα : Summable (fun j => ‖α j‖ ^ 2)) :
    Summable (fun n => ‖w α n‖ ^ 2) := by
  refine summable_of_sum_le (c := Real.exp (∑' j, ‖α j‖ ^ 2)) (fun _ => sq_nonneg _) fun u => ?_
  set s := u.biUnion (fun n => n.support) with hs
  set N := (u.sup fun n => s.sup fun j => n j) + 1 with hN
  have hsub : u ⊆ s.finsupp (fun _ => Finset.range N) := by
    intro n hn
    rw [Finset.mem_finsupp_iff]
    refine ⟨Finset.subset_biUnion_of_mem (fun n : ℕ →₀ ℕ => n.support) hn, fun j hj => ?_⟩
    rw [Finset.mem_range, hN]
    apply Nat.lt_succ_of_le
    exact le_trans (Finset.le_sup (f := fun j => n j) hj)
      (Finset.le_sup (f := fun n : ℕ →₀ ℕ => s.sup fun j => n j) hn)
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)) ?_
  have key : ∑ n ∈ s.finsupp (fun _ => Finset.range N), ‖w α n‖ ^ 2
      = ∏ j ∈ s, ∑ k ∈ Finset.range N, (‖α j‖ ^ 2) ^ k / (k.factorial : ℝ) := by
    rw [Finset.prod_sum]
    unfold Finset.finsupp
    rw [Finset.sum_map]
    refine Finset.sum_congr (by congr; exact Subsingleton.elim _ _) fun p _ => ?_
    simp only [Function.Embedding.coeFn_mk]
    rw [norm_w α _ s (Finsupp.support_indicator_subset _ _), ← Finset.prod_attach s]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [Finsupp.indicator_of_mem x.2]
  rw [key]
  calc ∏ j ∈ s, ∑ k ∈ Finset.range N, (‖α j‖ ^ 2) ^ k / (k.factorial : ℝ)
      ≤ ∏ j ∈ s, Real.exp (‖α j‖ ^ 2) := by
        refine Finset.prod_le_prod (fun j _ => Finset.sum_nonneg fun k _ => by positivity)
          (fun j _ => Real.sum_le_exp_of_nonneg (sq_nonneg _) _)
    _ = Real.exp (∑ j ∈ s, ‖α j‖ ^ 2) := (Real.exp_sum _ _).symm
    _ ≤ _ := Real.exp_le_exp.2 (hα.sum_le_tsum _ (fun _ _ => sq_nonneg _))

end OMA_H_S

open OMA.S_mo_395428 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_395428.main := by
  intro α
  constructor
  · rintro ⟨ψ, hs, hne, hv⟩
    have step : ∀ n j, ψ (n + Finsupp.single j 1) = α j * ψ n / (Real.sqrt (n j + 1) : ℂ) := by
      intro n j
      have a : (Real.sqrt (n j + 1) : ℂ) ≠ 0 := by
        have : 0 < Real.sqrt (n j + 1) := Real.sqrt_pos.2 (by positivity)
        exact_mod_cast this.ne'
      rw [eq_div_iff a, mul_comm]
      exact hv j n
    have h0 : ψ 0 ≠ 0 := by
      intro h0
      apply hne
      funext n
      show ψ n = 0
      induction n using Finsupp.induction with
      | zero => exact h0
      | single_add a b f _ _ ih =>
        have : ∀ m, ψ (f + Finsupp.single a m) = 0 := by
          intro m
          induction m with
          | zero => simpa using ih
          | succ m ihm =>
            rw [Finsupp.single_add, ← add_assoc, step, ihm]
            simp
        rw [add_comm]
        exact this b
    have h1 : Summable (fun j => ‖ψ (Finsupp.single j 1)‖ ^ 2) :=
      hs.comp_injective (Finsupp.single_left_injective one_ne_zero)
    have h2 : ∀ j, ‖ψ (Finsupp.single j 1)‖ ^ 2 = ‖α j‖ ^ 2 * ‖ψ 0‖ ^ 2 := by
      intro j
      have := step 0 j
      simp at this
      rw [this, norm_mul, mul_pow]
    have h3 : ‖ψ 0‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 h0)
    refine (summable_mul_right_iff h3).1 ?_
    exact h1.congr h2
  · intro hα
    refine ⟨w α, summ α hα, ?_, fun j n => w_step α n j⟩
    intro h
    have := congrFun h 0
    simp [w] at this
