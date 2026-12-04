import OMAStatements.S_arxiv_2311_13071
import Mathlib

namespace OMA.W277

open Finset OMA.S_arxiv_2311_13071

theorem hx (n : ℕ) (t x : ℝ) : HasDerivAt (fun y => h n t y)
    (∑ k ∈ range (n + 1), (n.descFactorial (2 * k) : ℝ) / (k.factorial : ℝ) * (-t / 2) ^ k *
      (((n - 2 * k : ℕ) : ℝ) * x ^ (n - 2 * k - 1))) x := by
  unfold h
  apply HasDerivAt.fun_sum
  intro k _
  exact (hasDerivAt_pow (n - 2 * k) x).const_mul _

theorem hxx (n : ℕ) (t x : ℝ) : HasDerivAt (fun y => ∑ k ∈ range (n + 1),
    (n.descFactorial (2 * k) : ℝ) / (k.factorial : ℝ) * (-t / 2) ^ k *
      (((n - 2 * k : ℕ) : ℝ) * y ^ (n - 2 * k - 1)))
    (∑ k ∈ range (n + 1), (n.descFactorial (2 * k) : ℝ) / (k.factorial : ℝ) * (-t / 2) ^ k *
      (((n - 2 * k : ℕ) : ℝ) * (((n - 2 * k - 1 : ℕ) : ℝ) * x ^ (n - 2 * k - 1 - 1)))) x := by
  apply HasDerivAt.fun_sum
  intro k _
  exact ((hasDerivAt_pow (n - 2 * k - 1) x).const_mul _).const_mul _

theorem ht (n : ℕ) (t x : ℝ) : HasDerivAt (fun s => h n s x)
    (∑ k ∈ range (n + 1), (n.descFactorial (2 * k) : ℝ) / (k.factorial : ℝ) *
      ((k : ℝ) * (-t / 2) ^ (k - 1) * (-1 / 2)) * x ^ (n - 2 * k)) t := by
  unfold h
  apply HasDerivAt.fun_sum
  intro k _
  have h1 : HasDerivAt (fun s : ℝ => -s / 2) (-1 / 2) t := by
    simpa using ((hasDerivAt_id t).neg.div_const 2)
  exact ((h1.pow k).const_mul _).mul_const _

theorem part4 (n : ℕ) (t x : ℝ) (hn : 1 ≤ n) :
    deriv (fun y => h n t y) x = n * h (n - 1) t x := by
  rw [(hx n t x).deriv]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [sum_range_succ]
  have hz : (m + 1).descFactorial (2 * (m + 1)) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
  rw [hz, Nat.cast_zero, zero_div, zero_mul, zero_mul, add_zero, show m + 1 - 1 = m by omega]
  unfold h
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have hnat : (m + 1).descFactorial (2 * k) * (m + 1 - 2 * k) = (m + 1) * m.descFactorial (2 * k) := by
    rw [mul_comm, ← Nat.descFactorial_succ, Nat.succ_descFactorial_succ]
  have hk : ((m + 1).descFactorial (2 * k) : ℝ) * ((m + 1 - 2 * k : ℕ) : ℝ) =
      ((m + 1 : ℕ) : ℝ) * (m.descFactorial (2 * k) : ℝ) := by exact_mod_cast hnat
  rw [show m + 1 - 2 * k - 1 = m - 2 * k by omega]
  linear_combination ((-t / 2) ^ k * x ^ (m - 2 * k) / (k.factorial : ℝ)) * hk

theorem part3 (n : ℕ) (t x : ℝ) :
    deriv (fun s => h n s x) t + 1 / 2 * deriv (fun y => deriv (fun z => h n t z) y) x = 0 := by
  have hf : deriv (fun z => h n t z) = fun y => ∑ k ∈ range (n + 1),
      (n.descFactorial (2 * k) : ℝ) / (k.factorial : ℝ) * (-t / 2) ^ k *
      (((n - 2 * k : ℕ) : ℝ) * y ^ (n - 2 * k - 1)) := by
    funext y; exact (hx n t y).deriv
  rw [hf, (hxx n t x).deriv, (ht n t x).deriv]
  rw [sum_range_succ', sum_range_succ]
  have hz : ((n - 2 * n : ℕ) : ℝ) = 0 := by rw [show n - 2 * n = 0 by omega]; simp
  rw [hz]
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, zero_add]
  rw [mul_sum, ← sum_add_distrib]
  refine sum_eq_zero fun j _ => ?_
  have hnat : n.descFactorial (2 * j) * (n - 2 * j) * (n - 2 * j - 1) = n.descFactorial (2 * (j + 1)) := by
    rw [show 2 * (j + 1) = (2 * j + 1) + 1 by ring, Nat.descFactorial_succ, Nat.descFactorial_succ]
    rw [show n - (2 * j + 1) = n - 2 * j - 1 by omega]; ring
  have hk : (n.descFactorial (2 * j) : ℝ) * ((n - 2 * j : ℕ) : ℝ) * ((n - 2 * j - 1 : ℕ) : ℝ) =
      (n.descFactorial (2 * (j + 1)) : ℝ) := by exact_mod_cast hnat
  rw [← hk, show n - 2 * (j + 1) = n - 2 * j - 1 - 1 by omega, Nat.factorial_succ,
    show j + 1 - 1 = j by omega]
  push_cast
  have : (j.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem term (α t x : ℝ) (n : ℕ) :
    α ^ n / (n.factorial : ℝ) * h n t x = ∑ j ∈ range (n + 1),
      (if Even j then (α ^ 2 * (-t / 2)) ^ (j / 2) / ((j / 2).factorial : ℝ) else 0) *
        ((α * x) ^ (n - j) / ((n - j).factorial : ℝ)) := by
  unfold h
  rw [mul_sum]
  simp only [ite_mul, zero_mul]
  rw [← sum_filter]
  rw [← sum_filter_of_ne (p := fun k => 2 * k ≤ n)]
  · refine sum_nbij' (fun k => 2 * k) (fun j => j / 2) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      simp only [mem_filter, mem_range] at hk ⊢
      exact ⟨by omega, even_two_mul k⟩
    · intro j hj
      simp only [mem_filter, mem_range] at hj ⊢
      obtain ⟨r, hr⟩ := hj.2
      omega
    · intro k _
      show 2 * k / 2 = k
      omega
    · intro j hj
      simp only [mem_filter, mem_range] at hj
      obtain ⟨r, hr⟩ := hj.2
      show 2 * (j / 2) = j
      omega
    · intro k hk
      simp only [mem_filter, mem_range] at hk
      have hk2 : 2 * k / 2 = k := by omega
      rw [hk2]
      obtain ⟨N, hN⟩ : ∃ N, n = 2 * k + N := ⟨n - 2 * k, by omega⟩
      have hNN : n - 2 * k = N := by omega
      rw [hNN]
      have hfac := Nat.factorial_mul_descFactorial hk.2
      rw [hNN] at hfac
      have hfacR : (n.factorial : ℝ) = (N.factorial : ℝ) * (n.descFactorial (2 * k) : ℝ) := by
        exact_mod_cast hfac.symm
      have hd : (n.descFactorial (2 * k) : ℝ) ≠ 0 := by
        have : n.descFactorial (2 * k) ≠ 0 := by
          intro h0; rw [Nat.descFactorial_eq_zero_iff_lt] at h0; omega
        exact_mod_cast this
      have h1 : (N.factorial : ℝ) ≠ 0 := by positivity
      have h2 : (k.factorial : ℝ) ≠ 0 := by positivity
      rw [hfacR, hN, pow_add, mul_pow, mul_pow, pow_mul]
      field_simp
  · intro k _ hne
    by_contra hlt
    apply hne
    have : n.descFactorial (2 * k) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    simp [this]

theorem part1 (α t x : ℝ) : HasSum (fun n : ℕ => α ^ n / (n.factorial : ℝ) * h n t x)
      (Real.exp (α * x - α ^ 2 * t / 2)) := by
  set c := α ^ 2 * (-t / 2) with hc
  let B : ℕ → ℝ := fun j => if Even j then c ^ (j / 2) / ((j / 2).factorial : ℝ) else 0
  let A : ℕ → ℝ := fun m => (α * x) ^ m / (m.factorial : ℝ)
  have hinj : Function.Injective (fun k : ℕ => 2 * k) := by
    intro a b hab; simp only at hab; omega
  have hout : ∀ j, j ∉ Set.range (fun k : ℕ => 2 * k) → B j = 0 := by
    intro j hj
    have : ¬ Even j := by
      rintro ⟨r, hr⟩; exact hj ⟨r, by simp only; omega⟩
    simp [B, this]
  have hcomp : B ∘ (fun k : ℕ => 2 * k) = fun k => c ^ k / (k.factorial : ℝ) := by
    funext k
    simp [B, Nat.mul_div_cancel_left k (by norm_num : 0 < 2)]
  have hC : HasSum (fun k : ℕ => c ^ k / (k.factorial : ℝ)) (Real.exp c) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp c
  have hB : HasSum B (Real.exp c) := by
    rw [← hinj.hasSum_iff hout, hcomp]; exact hC
  have hA : HasSum A (Real.exp (α * x)) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (α * x)
  have hAn : Summable fun m => ‖A m‖ := NormedSpace.norm_expSeries_div_summable (α * x)
  have hBn : Summable fun j => ‖B j‖ := by
    rw [← hinj.summable_iff (f := fun j => ‖B j‖) (fun j hj => by simp [hout j hj])]
    have : ((fun j => ‖B j‖) ∘ fun k : ℕ => 2 * k) = fun k => ‖c ^ k / (k.factorial : ℝ)‖ := by
      funext k
      have := congrFun hcomp k
      simp only [Function.comp_apply] at this ⊢
      rw [this]
    rw [this]
    exact NormedSpace.norm_expSeries_div_summable c
  have key := hasSum_sum_range_mul_of_summable_norm hBn hAn
  rw [hB.tsum_eq, hA.tsum_eq, ← Real.exp_add] at key
  have hfun : (fun n : ℕ => α ^ n / (n.factorial : ℝ) * h n t x) =
      fun n => ∑ k ∈ range (n + 1), B k * A (n - k) := funext (term α t x)
  have hval : Real.exp (α * x - α ^ 2 * t / 2) = Real.exp (c + α * x) := by
    congr 1; simp only [hc]; ring
  rw [hfun, hval]
  exact key

end OMA.W277

open Finset OMA.S_arxiv_2311_13071 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2311_13071.main := by
  refine ⟨?_, ?_, OMA.W277.part3, fun n t x hn => OMA.W277.part4 n t x hn, ?_⟩
  · exact OMA.W277.part1
  · intro t x
    constructor
    · simp [h]
    · simp [h, sum_range_succ]
  · intro n hn
    unfold h
    refine sum_eq_zero fun k _ => ?_
    rcases k with _ | k
    · simp; omega
    · simp
