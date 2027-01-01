import OMAStatements.S_arxiv_2611_01260_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2611_01260_c2

open Finset

private theorem waveScale (n : ℕ) (t a : ℂ) (k : ℕ) :
    wave n (t*a) k = t^(2*k) * wave n a k := by
  unfold wave
  rw [mul_pow]
  ring

private theorem denScale (n : ℕ) (t a b : ℂ) (j : ℕ) :
    den n (t*a) (t*b) j = t^(2*j) * den n a b j := by
  unfold den
  rw [mul_sum]
  apply sum_congr rfl
  intro k hk
  rw [mem_range] at hk
  have e : t^(2*k) * t^(2*(j-k)) = t^(2*j) := by
    rw [← pow_add,show 2*k+2*(j-k) = 2*j by omega]
  rw [waveScale,waveScale,← e]
  ring

private theorem invUnique {D A B : ℕ → ℂ} (d : D 0 = 1)
    (a : inverseOf D A) (b : inverseOf D B) (j : ℕ) : A j = B j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have h := (a j).trans (b j).symm
    rw [sum_range_succ,sum_range_succ,Nat.sub_self,d,one_mul,one_mul] at h
    have s : (∑ k ∈ range j, D (j-k) * A k) =
        ∑ k ∈ range j, D (j-k) * B k := by
      apply sum_congr rfl
      intro k hk
      rw [ih k (mem_range.mp hk)]
    rw [s] at h
    exact add_left_cancel h

private theorem invScale (n : ℕ) (t a b : ℂ) {A : ℕ → ℂ}
    (h : inverseOf (den n a b) A) :
    inverseOf (den n (t*a) (t*b)) (fun k => t^(2*k) * A k) := by
  intro j
  calc
    _ = t^(2*j) * ∑ k ∈ range (j+1), den n a b (j-k) * A k := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k hk
      rw [mem_range] at hk
      have e : t^(2*(j-k)) * t^(2*k) = t^(2*j) := by
        rw [← pow_add,show 2*(j-k)+2*k = 2*j by omega]
      rw [denScale,← e]
      ring
    _ = _ := by rw [h]; by_cases z : j = 0 <;> simp [z]

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_01260_c2.main := by
  intro P _ n a b A _ _ h g hg d hd
  have scale (p : P) : A p d g = (d:ℂ)^(2*g) * A p 1 g := by
    have one := h p 1 (by decide)
    simp only [Nat.cast_one,one_mul] at one
    have zero : den n ((d:ℂ)*a p) ((d:ℂ)*b p) 0 = 1 := by
      simp [den,wave]
    exact invUnique zero (h p d hd) (invScale n d _ _ one) g
  have scaled : (∑ p, A p d g/(a p*b p)) =
      (d:ℂ)^(2*g) * ∑ p, A p 1 g/(a p*b p) := by
    rw [mul_sum]
    exact sum_congr rfl (fun p _ => by rw [scale,mul_div_assoc])
  refine ⟨scale,?_⟩
  have dn : (d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have pow : (d:ℂ)^(2*g) = (d:ℂ)^(2*g-3) * (d:ℂ)^3 := by
    rw [← pow_add,show 2*g-3+3=2*g by omega]
  rw [scaled, pow, pow_mul, pow_succ]
  apply (div_eq_iff (pow_ne_zero 3 dn)).mpr
  ring
