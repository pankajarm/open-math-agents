import OMAStatements.S_arxiv_2302_10044_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2302_10044_c2

private lemma geom0 (x : ℂ) (p : ℕ) (hx : x ≠ 1) (hp : x ^ p = 1) :
    (∑ i ∈ Finset.range p, x ^ i) = 0 := by
  have eq : ∀ n : ℕ, (x-1) * (∑ i ∈ Finset.range n, x ^ i) = x ^ n - 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n h => rw [Finset.sum_range_succ,mul_add,h,pow_succ]; ring
  exact (mul_eq_zero.mp ((eq p).trans (by rw [hp,sub_self]))).resolve_left (sub_ne_zero.mpr hx)

set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2302_10044_c2.main := by
  intro R M _ _ _ e z p A b s he hp hz zp root _
  have roots : ∀ i : ℕ, (z ^ i) ^ p = 1 := by
    intro i
    rw [← pow_mul,Nat.mul_comm,pow_mul,zp,one_pow]
  have invert : ∀ (a : ℕ → R) (j : ℕ), j < p →
      (∑ k ∈ Finset.range p, twist e z p a k / (z ^ j) ^ k) = e (a j) * p := by
    intro a j hj
    simp only [twist,Finset.sum_div,mul_div_assoc,← div_pow]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj)]
    · simp [div_self (pow_ne_zero j hz),mul_comm]
    · intro i hi ij
      rw [← Finset.mul_sum]
      have ne : z ^ i / z ^ j ≠ 1 :=
        fun h => ij (root i j (Finset.mem_range.mp hi) hj
          ((div_eq_one_iff_eq (pow_ne_zero j hz)).mp h))
      rw [geom0 _ _ ne (by rw [div_pow,roots,roots,div_one]),mul_zero]
  have classify : ∀ θ, lifts e z p A b θ → ∃ t : R,
      A = (∑ i ∈ Finset.range p, b i) + p*t ∧ ∀ j, j < p → θ j = b j + t := by
    intro θ h
    let t := θ 0 - b 0
    have nz : (p : ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
    have diff : ∀ j, j < p → e (θ j - b j) * p =
        twist e z p θ 0 - twist e z p b 0 := by
      intro j hj
      rw [map_sub,sub_mul,← invert θ j hj,← invert b j hj,← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
      · simp
      · intro k hk hne
        rw [h.2 k (by omega) (Finset.mem_range.mp hk),sub_self]
    have d : ∀ j, j < p → θ j = b j + t := by
      intro j hj
      have v : θ j - b j = t :=
        he (mul_right_cancel₀ nz ((diff j hj).trans (diff 0 (by omega)).symm))
      rw [add_comm]
      exact sub_eq_iff_eq_add.mp v
    refine ⟨t, ?_, d⟩
    calc
      A = _ := h.1.symm
      _ = ∑ j ∈ Finset.range p, (b j + t) :=
        Finset.sum_congr rfl (fun j m => d j (Finset.mem_range.mp m))
      _ = _ := by simp [Finset.sum_add_distrib,nsmul_eq_mul]
  have lift : ∀ t : R, A = (∑ i ∈ Finset.range p, b i) + p*t →
      lifts e z p A b (fun j => b j + t) := by
    intro t h
    constructor
    · simp [Finset.sum_add_distrib,nsmul_eq_mul,h]
    intro k hk lt
    have n : z ^ k ≠ 1 := by
      intro c
      have r := root k 0 lt (by omega) (by simpa using c)
      omega
    have r : ∀ i : ℕ, (z ^ i) ^ k = (z ^ k) ^ i := by
      intro i
      rw [← pow_mul,← pow_mul,Nat.mul_comm]
    simp only [twist,map_add,add_mul,Finset.sum_add_distrib,r]
    rw [← Finset.mul_sum,geom0 _ _ n (roots k),mul_zero,add_zero]
  have action : ∀ (θ : ℕ → R) (t : R), (∀ j, j < p → θ j = b j + t) → ∀ m,
      acts p s θ m = acts p s b m + t • (∑ i ∈ Finset.range p, s^[i] m) := by
    intro θ t ht m
    unfold acts
    have aux : ∀ n : ℕ, t • (∑ i ∈ Finset.range n, s^[i] m) = ∑ i ∈ Finset.range n, t • s^[i] m := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ,smul_add,ih,Finset.sum_range_succ]
    rw [aux p,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i hi => by rw [ht i (Finset.mem_range.mp hi),add_smul])
  constructor
  · constructor
    · rintro ⟨θ,h⟩
      obtain ⟨t,ht,_⟩ := classify θ h
      exact ⟨t, by rw [ht,add_sub_cancel_left]⟩
    · rintro ⟨t,ht⟩
      rw [sub_eq_iff_eq_add,add_comm] at ht
      exact ⟨_, lift t ht⟩
  · constructor
    · rintro ⟨θ,h,c⟩
      obtain ⟨t,ht,d⟩ := classify θ h
      exact ⟨t,ht,fun m => (action θ t d m).symm.trans (c m)⟩
    · rintro ⟨t,h,c⟩
      exact ⟨_,lift t h,fun m => (action _ t (fun _ _ => rfl) m).trans (c m)⟩
