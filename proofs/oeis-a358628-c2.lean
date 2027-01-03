import OMAStatements.S_oeis_a358628_c2
import Mathlib

/-!
# Proof of A358628 (complete edition)

Proves both conjectures of Thomas J. Radley for OEIS A358628:
1. The column generating-function identity
   `PowerSeries.mk (fun i => (A i j : ℚ)) * (1 - X)^(3*j + 1) = ∑_{k=0}^{2j} C(2j, k)^2 * X^k`,
   adapting the current upstream proof of `oeis-a358628` on main (`@MrBill700` PR 354703,
   shortening `@Pascallisch` PR 139185 and `@xor2k` PR 51602).
2. The omitted polynomial-factorization conjecture: for every `j : ℕ`, there exists
   `p : Polynomial ℚ` of exact degree `j` such that for all `i : ℕ`,
   `(A i j : ℚ) = ((i + j).choose j : ℚ)^2 * p.eval (i : ℚ)`.

From the alternating binomial sum `closed j i i`,
`A(i, j) = ∑_{m=0}^j (-1)^m * C(j, m) * C(i + 2j - m, 2j)^2`.
As polynomials in `ℚ[X]`, each shifted binomial polynomial `C(X + 2j - m, 2j)` for `0 ≤ m ≤ j`
is divisible by `B_j(X) = C(X + j, j)`, writing `C(X + 2j - m, 2j) = B_j(X) * q_{j,m}(X)`.
Setting `p_j(X) = ∑_{m=0}^j (-1)^m * C(j, m) * q_{j,m}(X)^2` gives
`B_j(X)^2 * p_j(X) = Δ^j (C(X + 2j, 2j)^2)`, where `Δ g(X) = g(X) - g(X - 1)` is the backward
difference operator. Since `deg(C(X + 2j, 2j)^2) = 4j`, applying `Δ` `j` times yields exact
degree `4j - j = 3j`, and subtracting `deg(B_j^2) = 2j` gives `deg(p_j) = j`.

Credit: `@pankajarm`; extending `oeis-a358628` by `@xor2k` (statement PR 51599, first proof
PR 51602), `@Pascallisch` (PR 139185), and `@MrBill700` (PR 354703, current proof on main).
-/

open Finset Nat

namespace OMA.P_oeis_a358628_c2
open Finset

/-- Vandermonde in the form sum_k C(n,k) C(L,k) = C(n+L,n). -/
theorem V0 (n L : ℕ) : ∑ k ∈ range (n + 1), n.choose k * L.choose k = (n + L).choose n := by
  rw [add_comm n L, add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact sum_congr rfl fun k hk => by rw [choose_symm (mem_range_succ_iff.1 hk), mul_comm]

theorem V1 (N n k : ℕ) (hk : k ≤ n) :
    (N + n - k).choose (2 * n) = ∑ l ∈ range (n + 1), N.choose (n + l) * (n - k).choose (n - l) := by
  have e : N + n - k = N + (n - k) := by omega
  rw [e, add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [show (2 * n).succ = n + (n + 1) by omega, sum_range_add]
  have z : ∑ x ∈ range n, N.choose x * (n - k).choose (2 * n - x) = 0 :=
    sum_eq_zero fun x hx => by
      rw [choose_eq_zero_of_lt (by simp at hx; omega : n - k < 2 * n - x), mul_zero]
  rw [z, zero_add]
  exact sum_congr rfl fun l _ => by congr 2; omega

theorem V2 (n l : ℕ) (hl : l ≤ n) :
    ∑ k ∈ range (n + 1), n.choose k ^ 2 * (n - k).choose (n - l) = n.choose l * (n + l).choose l := by
  have h : ∀ k ∈ range (n + 1), n.choose k ^ 2 * (n - k).choose (n - l)
      = n.choose l * (n.choose k * l.choose k) := by
    intro k hk
    have hk' := mem_range_succ_iff.1 hk
    by_cases hkl : k ≤ l
    · have h1 := choose_mul (n := n) (k := l) (s := k) hkl
      have h2 : (n - k).choose (n - l) = (n - k).choose (l - k) := by
        exact choose_symm_of_eq_add (by omega)
      rw [h2, pow_two, mul_assoc, ← h1]; ring
    · rw [choose_eq_zero_of_lt (by omega : n - k < n - l),
        choose_eq_zero_of_lt (by omega : l < k)]; simp
  rw [sum_congr rfl h, ← mul_sum, V0, choose_symm_add]

/-- Li Shanlan's identity. -/
theorem LS (N n : ℕ) :
    N.choose n ^ 2 = ∑ k ∈ range (n + 1), n.choose k ^ 2 * (N + n - k).choose (2 * n) := by
  by_cases hN : N < n
  · rw [choose_eq_zero_of_lt hN]
    refine (sum_eq_zero fun k hk => ?_).symm
    rw [choose_eq_zero_of_lt (by have := mem_range_succ_iff.1 hk; omega : N + n - k < 2 * n), mul_zero]
  · have hN' : n ≤ N := by omega
    have h : ∀ k ∈ range (n + 1), n.choose k ^ 2 * (N + n - k).choose (2 * n)
        = ∑ l ∈ range (n + 1), N.choose (n + l) * (n.choose k ^ 2 * (n - k).choose (n - l)) := by
      intro k hk
      have hk' := mem_range_succ_iff.1 hk
      rw [V1 N n k hk', mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [sum_congr rfl h, sum_comm]
    have h3 : ∀ l ∈ range (n + 1),
        ∑ k ∈ range (n + 1), N.choose (n + l) * (n.choose k ^ 2 * (n - k).choose (n - l))
          = N.choose n * (n.choose l * (N - n).choose l) := by
      intro l hl
      have hl' := mem_range_succ_iff.1 hl
      rw [← mul_sum, V2 n l hl']
      by_cases hc : n + l ≤ N
      · have h1 := choose_mul (n := N) (k := n + l) (s := n) (by omega)
        rw [Nat.add_sub_cancel_left] at h1
        rw [← choose_symm_add (a := n) (b := l)]
        rw [mul_left_comm, h1]; ring
      · rw [choose_eq_zero_of_lt (by omega : N < n + l),
          choose_eq_zero_of_lt (by omega : N - n < l)]; simp
    rw [Finset.sum_congr rfl h3, ← Finset.mul_sum, V0, Nat.add_sub_cancel' hN', pow_two]

/-- Alternating binomial sums and differences. -/
theorem D_succ (j : ℕ) (h : ℕ → ℤ) :
    ∑ m ∈ range (j + 2), (-1 : ℤ) ^ m * ((j + 1).choose m : ℤ) * h m
      = ∑ m ∈ range (j + 1), (-1 : ℤ) ^ m * (j.choose m : ℤ) * (h m - h (m + 1)) := by
  have key : ∑ m ∈ range (j + 1), (-1 : ℤ) ^ (m + 1) * (j.choose (m + 1) : ℤ) * h (m + 1) + h 0
      = ∑ m ∈ range (j + 1), (-1 : ℤ) ^ m * (j.choose m : ℤ) * h m := by
    rw [sum_range_succ' (fun m => (-1 : ℤ) ^ m * (j.choose m : ℤ) * h m) j,
      sum_range_succ (fun m => (-1 : ℤ) ^ (m + 1) * (j.choose (m + 1) : ℤ) * h (m + 1)) j]
    simp [choose_succ_self]
  rw [sum_range_succ']
  have e1 : ∀ m ∈ range (j + 1), (-1 : ℤ) ^ (m + 1) * ((j + 1).choose (m + 1) : ℤ) * h (m + 1)
      = -((-1 : ℤ) ^ m * (j.choose m : ℤ) * h (m + 1))
        + (-1 : ℤ) ^ (m + 1) * (j.choose (m + 1) : ℤ) * h (m + 1) := by
    intro m _
    rw [choose_succ_succ]; push_cast; ring
  have e2 : ∑ m ∈ range (j + 1), (-1 : ℤ) ^ m * (j.choose m : ℤ) * (h m - h (m + 1))
      = ∑ m ∈ range (j + 1), (-1 : ℤ) ^ m * (j.choose m : ℤ) * h m
        + ∑ m ∈ range (j + 1), -((-1 : ℤ) ^ m * (j.choose m : ℤ) * h (m + 1)) := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
  rw [sum_congr rfl e1, sum_add_distrib, e2, ← key]
  simp
  ring

theorem Dchoose (j M K : ℕ) :
    ∑ m ∈ range (j + 1), (-1 : ℤ) ^ m * (j.choose m : ℤ) * ((M + j - m).choose (K + j) : ℤ)
      = (M.choose K : ℤ) := by
  induction j generalizing M K with
  | zero => simp
  | succ j ih =>
    rw [D_succ j (fun m => (((M + (j + 1) - m).choose (K + (j + 1)) : ℕ) : ℤ))]
    rw [← ih M K]
    apply sum_congr rfl
    intro m hm
    have hm' := mem_range_succ_iff.1 hm
    have a1 : M + (j + 1) - m = (M + j - m) + 1 := by omega
    have a2 : M + (j + 1) - (m + 1) = M + j - m := by omega
    simp only [a1, a2]
    rw [show K + (j + 1) = (K + j) + 1 by ring, choose_succ_succ]
    push_cast; ring

theorem P2 (n k : ℕ) : (n + 1).choose (k + 2) = n.choose (k + 1) + n.choose (k + 2) :=
  choose_succ_succ n (k + 1)

theorem H0r (x N K : ℕ) (h : N ≤ K) :
    ∑ a ∈ range (x + 1), (x - a + N).choose K = (x + N + 1).choose (K + 1) := by
  induction x with
  | zero => simp [choose_succ_succ, choose_eq_zero_of_lt (show N < K + 1 by omega)]
  | succ x ih =>
    rw [sum_range_succ', show x + 1 + N + 1 = (x + N + 1) + 1 by ring, choose_succ_succ]
    simp only [Nat.add_sub_add_right, Nat.sub_zero, ih, show x + 1 + N = x + N + 1 by ring]
    ring

theorem H2 (x N K : ℕ) (h : N ≤ K) :
    ∑ a ∈ range (x + 1), a * (x - a + N).choose K = (x + N + 1).choose (K + 2) := by
  induction x with
  | zero => simp [choose_eq_zero_of_lt (show N + 1 < K + 2 by omega)]
  | succ x ih =>
    rw [sum_range_succ', show x + 1 + N + 1 = x + N + 1 + 1 by ring, P2]
    simp only [Nat.add_sub_add_right, Nat.sub_zero, add_mul, one_mul, zero_mul, add_zero,
      sum_add_distrib, ih, H0r x N K h, show x + 1 + N = x + N + 1 by ring]
    ring

theorem H1 (x N K : ℕ) (h : N ≤ K) :
    ∑ a ∈ range (x + 1), (a + 1) * (x - a + N).choose K = (x + N + 2).choose (K + 2) := by
  have := H2 (x + 1) N K h
  rw [sum_range_succ', show x + 1 + N + 1 = x + N + 2 by ring] at this
  simpa [Nat.add_sub_add_right] using this

open OMA.S_oeis_a358628_c2 in
theorem mem_idx {i j : ℕ} {X : Fin j → ℕ} : X ∈ idx i j ↔ ∑ k, X k ≤ i := by
  unfold idx
  simp only [mem_filter, Fintype.mem_piFinset, mem_range]
  exact ⟨fun h => h.2, fun h => ⟨fun k => by
    have := single_le_sum (f := X) (fun _ _ => zero_le _) (mem_univ k); omega, h⟩⟩

open OMA.S_oeis_a358628_c2 in
theorem dec {M : Type} [AddCommMonoid M] (x j : ℕ) (f : (Fin (j + 1) → ℕ) → M) :
    ∑ X ∈ idx x (j + 1), f X = ∑ a ∈ range (x + 1), ∑ X ∈ idx (x - a) j, f (Fin.cons a X) := by
  rw [sum_sigma']
  refine sum_bij' (fun X _ => ⟨X 0, Fin.tail X⟩) (fun p _ => Fin.cons p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro X hX
    rw [mem_idx, Fin.sum_univ_succ] at hX
    simp only [mem_sigma, mem_range, mem_idx]
    refine ⟨by omega, ?_⟩
    simp only [Fin.tail]
    omega
  · intro p hp
    simp only [mem_sigma, mem_range, mem_idx] at hp
    rw [mem_idx, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    omega
  all_goals simp

open OMA.S_oeis_a358628_c2 in
/-- The two-bound version of the array. -/
def B (x y j : ℕ) : ℕ := ∑ X ∈ idx x j, ∑ Y ∈ idx y j, ∏ k, (1 + X k + Y k)

open OMA.S_oeis_a358628_c2 in
theorem B_zero (x y : ℕ) : B x y 0 = 1 := by
  simp [B, idx]

theorem B_succ (x y j : ℕ) : B x y (j + 1)
    = ∑ a ∈ range (x + 1), ∑ b ∈ range (y + 1), (1 + a + b) * B (x - a) (y - b) j := by
  unfold B
  rw [dec]
  refine sum_congr rfl fun a _ => ?_
  simp_rw [dec y j, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => by simp only [mul_sum]

theorem step (x y N K : ℕ) (h : N ≤ K) :
    ∑ a ∈ range (x + 1), ∑ b ∈ range (y + 1),
        ((1 : ℤ) + a + b) * (((x - a + N).choose K : ℤ) * ((y - b + N).choose K : ℤ))
      = ((x + N + 2).choose (K + 2) : ℤ) * ((y + N + 2).choose (K + 2) : ℤ)
        - ((x + N + 1).choose (K + 2) : ℤ) * ((y + N + 1).choose (K + 2) : ℤ) := by
  have e : ∀ a ∈ range (x + 1), ∀ b ∈ range (y + 1),
      ((1 : ℤ) + a + b) * (((x - a + N).choose K : ℤ) * ((y - b + N).choose K : ℤ))
        = (((a + 1) * (x - a + N).choose K : ℕ) : ℤ) * (((b + 1) * (y - b + N).choose K : ℕ) : ℤ)
          - ((a * (x - a + N).choose K : ℕ) : ℤ) * ((b * (y - b + N).choose K : ℕ) : ℤ) := by
    intro a _ b _; push_cast; ring
  rw [sum_congr rfl (fun a ha => sum_congr rfl (e a ha))]
  simp only [sum_sub_distrib]
  rw [← sum_mul_sum, ← sum_mul_sum, ← cast_sum, ← cast_sum, ← cast_sum,
    ← cast_sum, H1 x N K h, H1 y N K h, H2 x N K h, H2 y N K h]

theorem closed (j : ℕ) : ∀ x y : ℕ, (B x y j : ℤ)
    = ∑ m ∈ range (j + 1), (-1 : ℤ) ^ m * (j.choose m : ℤ)
        * (((x + 2 * j - m).choose (2 * j) : ℤ) * ((y + 2 * j - m).choose (2 * j) : ℤ)) := by
  induction j with
  | zero => intro x y; simp [B_zero]
  | succ j ih =>
    intro x y
    rw [B_succ]
    push_cast
    simp_rw [ih]
    rw [D_succ j (fun m => ((x + 2 * (j + 1) - m).choose (2 * (j + 1)) : ℤ)
      * ((y + 2 * (j + 1) - m).choose (2 * (j + 1)) : ℤ))]
    simp_rw [mul_sum]
    rw [sum_congr rfl (fun a _ => sum_comm), sum_comm]
    refine sum_congr rfl fun m hm => ?_
    have hm' := mem_range_succ_iff.1 hm
    have s := step x y (2 * j - m) (2 * j) (by omega)
    have r1 : ∀ z : ℕ, z + 2 * j - m = z + (2 * j - m) := fun z => by omega
    have r2 : ∀ z : ℕ, z + (2 * j + 2) - m = z + (2 * j - m) + 2 := fun z => by omega
    have r3 : ∀ z : ℕ, z + (2 * j + 2) - (m + 1) = z + (2 * j - m) + 1 := fun z => by omega
    simp only [show 2 * (j + 1) = 2 * j + 2 by ring, r1, r2, r3]
    rw [← s, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun b _ => by ring

open OMA.S_oeis_a358628_c2 in
theorem coeffId (i j : ℕ) : (A i j : ℤ)
    = ∑ k ∈ range (2 * j + 1), (((2 * j).choose k : ℤ) ^ 2 * ((i + 3 * j - k).choose (3 * j) : ℤ)) := by
  rw [show A i j = B i i j from rfl, closed]
  have e : ∀ m ∈ range (j + 1), (-1 : ℤ) ^ m * (j.choose m : ℤ)
        * (((i + 2 * j - m).choose (2 * j) : ℤ) * ((i + 2 * j - m).choose (2 * j) : ℤ))
      = ∑ k ∈ range (2 * j + 1), ((2 * j).choose k : ℤ) ^ 2 * ((-1 : ℤ) ^ m * (j.choose m : ℤ)
          * ((i + 2 * j - m + 2 * j - k).choose (2 * (2 * j)) : ℤ)) := by
    intro m _
    have l := congrArg (Nat.cast : ℕ → ℤ) (LS (i + 2 * j - m) (2 * j))
    push_cast at l
    rw [← pow_two, l, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [sum_congr rfl e, sum_comm]
  refine sum_congr rfl fun k hk => ?_
  have hk' := mem_range_succ_iff.1 hk
  rw [← mul_sum, ← Dchoose j (i + 3 * j - k) (3 * j)]
  congr 1
  refine sum_congr rfl fun m hm => ?_
  have hm' := mem_range_succ_iff.1 hm
  rw [show i + 2 * j - m + 2 * j - k = i + 3 * j - k + j - m by omega,
    show 2 * (2 * j) = 3 * j + j by ring]

/-- The polynomial `C(X + k, k)` in `ℚ[X]`. -/
noncomputable def Bpoly (k : ℕ) : Polynomial ℚ :=
  Polynomial.C ((k.factorial : ℚ)⁻¹) *
    ∏ r ∈ range k, (Polynomial.X + Polynomial.C ((r + 1 : ℕ) : ℚ))

theorem degree_Bpoly (k : ℕ) : (Bpoly k).degree = (k : WithBot ℕ) := by
  unfold Bpoly
  have hc : (k.factorial : ℚ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  rw [Polynomial.degree_C_mul hc, Polynomial.degree_prod]
  have h1 : ∀ r ∈ range k,
      (Polynomial.X + Polynomial.C ((r + 1 : ℕ) : ℚ)).degree = (1 : WithBot ℕ) :=
    fun r _ => Polynomial.degree_X_add_C _
  rw [sum_congr rfl h1]
  simp

theorem prod_add_succ_eq_choose_mul_factorial (n k : ℕ) :
    ∏ r ∈ range k, (n + (r + 1)) = (n + k).choose k * k.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, ih, Nat.factorial_succ]
    have h := Nat.add_one_mul_choose_eq (n + k) k
    have h' : (n + (k + 1)).choose (k + 1) * (k + 1) = (n + k + 1) * (n + k).choose k := by
      simpa [Nat.add_assoc, mul_comm] using h.symm
    calc
      (n + k).choose k * k.factorial * (n + (k + 1))
          = ((n + k + 1) * (n + k).choose k) * k.factorial := by ring
      _ = ((n + (k + 1)).choose (k + 1) * (k + 1)) * k.factorial := by rw [h']
      _ = (n + (k + 1)).choose (k + 1) * ((k + 1) * k.factorial) := by ring

theorem Bpoly_eval_nat (k n : ℕ) : (Bpoly k).eval (n : ℚ) = ((n + k).choose k : ℚ) := by
  unfold Bpoly
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  have hp : (∏ r ∈ range k, Polynomial.eval (n : ℚ) (Polynomial.X + Polynomial.C ((r + 1 : ℕ) : ℚ)))
      = (((∏ r ∈ range k, (n + (r + 1))) : ℕ) : ℚ) := by
    push_cast
    refine prod_congr rfl fun r _ => ?_
    simp
  rw [hp, prod_add_succ_eq_choose_mul_factorial]
  push_cast
  have hf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hf]

theorem Bpoly_eval_sub (j m i : ℕ) (hm : m ≤ j) :
    (Bpoly (2 * j)).eval ((i : ℚ) - (m : ℚ)) = ((i + 2 * j - m).choose (2 * j) : ℚ) := by
  by_cases hmi : m ≤ i
  · have hcast : (i : ℚ) - (m : ℚ) = ((i - m : ℕ) : ℚ) := by
      rw [Nat.cast_sub hmi]
    rw [hcast, Bpoly_eval_nat]
    have heq : i - m + 2 * j = i + 2 * j - m := by omega
    rw [heq]
  · have hlt : i + 2 * j - m < 2 * j := by omega
    rw [choose_eq_zero_of_lt hlt, Nat.cast_zero]
    unfold Bpoly
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    have hzero : ∏ r ∈ range (2 * j),
        Polynomial.eval ((i : ℚ) - (m : ℚ)) (Polynomial.X + Polynomial.C ((r + 1 : ℕ) : ℚ)) = 0 := by
      refine prod_eq_zero (i := m - 1 - i) (mem_range.mpr (by omega)) ?_
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      have h1 : m - 1 - i + 1 = m - i := by omega
      rw [h1, Nat.cast_sub (by omega : i ≤ m)]
      ring
    rw [hzero, mul_zero]

/-- Quotient polynomial `q_{j,m}(X)` satisfying `C(X + 2j - m, 2j) = C(X + j, j) * q_{j,m}(X)`. -/
noncomputable def qpoly (j m : ℕ) : Polynomial ℚ :=
  Polynomial.C ((j.factorial : ℚ) / ((2 * j).factorial : ℚ)) *
    (∏ r ∈ range m, (Polynomial.X - Polynomial.C (m : ℚ) + Polynomial.C ((r + 1 : ℕ) : ℚ))) *
    (∏ r ∈ range (j - m), (Polynomial.X + Polynomial.C ((j + 1 + r : ℕ) : ℚ)))

theorem Bpoly_comp_sub_eq (j m : ℕ) (hm : m ≤ j) :
    (Bpoly (2 * j)).comp (Polynomial.X - Polynomial.C (m : ℚ)) = Bpoly j * qpoly j m := by
  unfold Bpoly qpoly
  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.prod_comp]
  have hsplit : 2 * j = (m + j) + (j - m) := by omega
  conv_lhs => arg 2; rw [hsplit, prod_range_add, prod_range_add]
  have hmid :
      ∏ s ∈ range j,
          (Polynomial.X + Polynomial.C ((m + s + 1 : ℕ) : ℚ)).comp
            (Polynomial.X - Polynomial.C (m : ℚ))
        = ∏ s ∈ range j, (Polynomial.X + Polynomial.C ((s + 1 : ℕ) : ℚ)) := by
    refine prod_congr rfl fun s _ => ?_
    simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, Polynomial.one_comp,
      Nat.cast_add, Nat.cast_one, map_add, map_one]
    ring
  have hright :
      ∏ t ∈ range (j - m),
          (Polynomial.X + Polynomial.C ((m + j + t + 1 : ℕ) : ℚ)).comp
            (Polynomial.X - Polynomial.C (m : ℚ))
        = ∏ t ∈ range (j - m), (Polynomial.X + Polynomial.C ((j + 1 + t : ℕ) : ℚ)) := by
    refine prod_congr rfl fun t _ => ?_
    simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, Polynomial.one_comp,
      Nat.cast_add, Nat.cast_one, map_add, map_one]
    ring
  have hleft :
      ∏ r ∈ range m,
          (Polynomial.X + Polynomial.C ((r + 1 : ℕ) : ℚ)).comp
            (Polynomial.X - Polynomial.C (m : ℚ))
        = ∏ r ∈ range m, (Polynomial.X - Polynomial.C (m : ℚ) + Polynomial.C ((r + 1 : ℕ) : ℚ)) := by
    refine prod_congr rfl fun r _ => ?_
    simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
  rw [hleft, hmid, hright]
  have hconst :
      Polynomial.C (((2 * j).factorial : ℚ)⁻¹)
        = Polynomial.C ((j.factorial : ℚ)⁻¹) *
            Polynomial.C ((j.factorial : ℚ) / ((2 * j).factorial : ℚ)) := by
    rw [← Polynomial.C_mul]
    congr 1
    have hf : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    field_simp [hf]
  rw [hconst]
  ring

/-- The degree-`j` polynomial factor `p_j(X)` in `A(i, j) = C(i + j, j)^2 * p_j(i)`. -/
noncomputable def ppoly (j : ℕ) : Polynomial ℚ :=
  ∑ m ∈ range (j + 1),
    Polynomial.C ((-1 : ℚ) ^ m * (j.choose m : ℚ)) * (qpoly j m) ^ 2

/-- Backward finite difference operator `g(X) - g(X - 1)` on `ℚ[X]`. -/
noncomputable def bdiff (g : Polynomial ℚ) : Polynomial ℚ :=
  g - g.comp (Polynomial.X - 1)

theorem D_succ_poly (k : ℕ) (h : ℕ → Polynomial ℚ) :
    ∑ m ∈ range (k + 2), Polynomial.C ((-1 : ℚ) ^ m * ((k + 1).choose m : ℚ)) * h m
      = ∑ m ∈ range (k + 1), Polynomial.C ((-1 : ℚ) ^ m * (k.choose m : ℚ)) * (h m - h (m + 1)) := by
  have key :
      ∑ m ∈ range (k + 1),
          Polynomial.C ((-1 : ℚ) ^ (m + 1) * (k.choose (m + 1) : ℚ)) * h (m + 1) + h 0
        = ∑ m ∈ range (k + 1), Polynomial.C ((-1 : ℚ) ^ m * (k.choose m : ℚ)) * h m := by
    rw [sum_range_succ' (fun m => Polynomial.C ((-1 : ℚ) ^ m * (k.choose m : ℚ)) * h m) k,
      sum_range_succ (fun m => Polynomial.C ((-1 : ℚ) ^ (m + 1) * (k.choose (m + 1) : ℚ)) * h (m + 1)) k]
    simp [choose_succ_self]
  rw [sum_range_succ']
  have e1 : ∀ m ∈ range (k + 1),
      Polynomial.C ((-1 : ℚ) ^ (m + 1) * ((k + 1).choose (m + 1) : ℚ)) * h (m + 1)
        = -(Polynomial.C ((-1 : ℚ) ^ m * (k.choose m : ℚ)) * h (m + 1))
          + Polynomial.C ((-1 : ℚ) ^ (m + 1) * (k.choose (m + 1) : ℚ)) * h (m + 1) := by
    intro m _
    rw [choose_succ_succ]
    have hc :
        ((-1 : ℚ) ^ (m + 1) * (((k.choose m + k.choose (m + 1) : ℕ) : ℚ)))
          = -((-1 : ℚ) ^ m * (k.choose m : ℚ))
            + (-1 : ℚ) ^ (m + 1) * (k.choose (m + 1) : ℚ) := by
      push_cast; ring
    rw [hc, map_add, map_neg]
    ring
  have e2 :
      ∑ m ∈ range (k + 1), Polynomial.C ((-1 : ℚ) ^ m * (k.choose m : ℚ)) * (h m - h (m + 1))
        = ∑ m ∈ range (k + 1), Polynomial.C ((-1 : ℚ) ^ m * (k.choose m : ℚ)) * h m
          + ∑ m ∈ range (k + 1), -(Polynomial.C ((-1 : ℚ) ^ m * (k.choose m : ℚ)) * h (m + 1)) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [sum_congr rfl e1, sum_add_distrib, e2, ← key]
  simp
  ring

theorem bdiff_iter (k : ℕ) (g : Polynomial ℚ) :
    bdiff^[k] g = ∑ m ∈ range (k + 1),
      Polynomial.C ((-1 : ℚ) ^ m * (k.choose m : ℚ)) * g.comp (Polynomial.X - Polynomial.C (m : ℚ)) := by
  induction k generalizing g with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih (bdiff g)]
    rw [D_succ_poly k (fun m => g.comp (Polynomial.X - Polynomial.C (m : ℚ)))]
    refine sum_congr rfl fun m _ => ?_
    congr 1
    unfold bdiff
    rw [Polynomial.sub_comp, Polynomial.comp_assoc]
    have hsub : (Polynomial.X - 1 : Polynomial ℚ).comp (Polynomial.X - Polynomial.C (m : ℚ))
        = Polynomial.X - Polynomial.C ((m + 1 : ℕ) : ℚ) := by
      simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.one_comp,
        Nat.cast_add, Nat.cast_one, map_add, map_one]
      ring
    rw [hsub]

theorem bdiff_X_pow_coeff_gt (n k : ℕ) (hk : n ≤ k) :
    (bdiff (Polynomial.X ^ n)).coeff k = 0 := by
  induction n generalizing k with
  | zero =>
    unfold bdiff
    simp
  | succ n ih =>
    unfold bdiff
    have hid :
        (Polynomial.X : Polynomial ℚ) ^ (n + 1) - (Polynomial.X - 1) ^ (n + 1)
          = Polynomial.X * ((Polynomial.X : Polynomial ℚ) ^ n - (Polynomial.X - 1) ^ n)
            + (Polynomial.X - 1) ^ n := by ring
    rw [Polynomial.pow_comp, Polynomial.X_comp, hid, Polynomial.coeff_add]
    have h1 : (Polynomial.X * ((Polynomial.X : Polynomial ℚ) ^ n - (Polynomial.X - 1) ^ n)).coeff k = 0 := by
      cases k with
      | zero => omega
      | succ k =>
        rw [Polynomial.coeff_X_mul]
        have hih := ih k (by omega)
        simpa [bdiff, Polynomial.pow_comp, Polynomial.X_comp] using hih
    have h2 : ((Polynomial.X - 1 : Polynomial ℚ) ^ n).coeff k = 0 := by
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      have hmon : (Polynomial.X - 1 : Polynomial ℚ).Monic := by
        simpa [sub_eq_add_neg] using Polynomial.monic_X_add_C (-1 : ℚ)
      have hnd : ((Polynomial.X - 1 : Polynomial ℚ) ^ n).natDegree = n := by
        rw [hmon.natDegree_pow, show (Polynomial.X - 1 : Polynomial ℚ).natDegree = 1 by
          simpa [sub_eq_add_neg] using Polynomial.natDegree_X_add_C (-1 : ℚ), mul_one]
      omega
    rw [h1, h2, add_zero]

theorem bdiff_X_pow_coeff_pred (n : ℕ) :
    (bdiff (Polynomial.X ^ (n + 1))).coeff n = ((n + 1 : ℕ) : ℚ) := by
  induction n with
  | zero =>
    unfold bdiff
    simp
  | succ n ih =>
    unfold bdiff
    have hid :
        (Polynomial.X : Polynomial ℚ) ^ (n + 2) - (Polynomial.X - 1) ^ (n + 2)
          = Polynomial.X * ((Polynomial.X : Polynomial ℚ) ^ (n + 1) - (Polynomial.X - 1) ^ (n + 1))
            + (Polynomial.X - 1) ^ (n + 1) := by ring
    rw [Polynomial.pow_comp, Polynomial.X_comp, hid, Polynomial.coeff_add, Polynomial.coeff_X_mul]
    have h1 : ((Polynomial.X : Polynomial ℚ) ^ (n + 1) - (Polynomial.X - 1) ^ (n + 1)).coeff n
        = ((n + 1 : ℕ) : ℚ) := by
      simpa [bdiff, Polynomial.pow_comp, Polynomial.X_comp] using ih
    have hmon : (Polynomial.X - 1 : Polynomial ℚ).Monic := by
      simpa [sub_eq_add_neg] using Polynomial.monic_X_add_C (-1 : ℚ)
    have h2 : ((Polynomial.X - 1 : Polynomial ℚ) ^ (n + 1)).coeff (n + 1) = 1 := by
      have hnd : ((Polynomial.X - 1 : Polynomial ℚ) ^ (n + 1)).natDegree = n + 1 := by
        rw [hmon.natDegree_pow, show (Polynomial.X - 1 : Polynomial ℚ).natDegree = 1 by
          simpa [sub_eq_add_neg] using Polynomial.natDegree_X_add_C (-1 : ℚ), mul_one]
      have hcoeff := Polynomial.coeff_natDegree (p := (Polynomial.X - 1 : Polynomial ℚ) ^ (n + 1))
      rw [hnd] at hcoeff
      rw [hcoeff]
      exact (hmon.pow (n + 1)).leadingCoeff
    rw [h1, h2]
    push_cast
    ring

theorem bdiff_sum_eq (g : Polynomial ℚ) (N : ℕ) (hN : g.natDegree < N) :
    bdiff g = ∑ i ∈ range N, Polynomial.C (g.coeff i) * bdiff (Polynomial.X ^ i) := by
  have hg : g = ∑ i ∈ range N, Polynomial.C (g.coeff i) * Polynomial.X ^ i := by
    conv_lhs => rw [Polynomial.as_sum_range' g N hN]
    refine sum_congr rfl fun i _ => ?_
    rw [Polynomial.C_mul_X_pow_eq_monomial]
  conv_lhs => rw [hg]
  unfold bdiff
  rw [Polynomial.sum_comp, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Polynomial.mul_comp, Polynomial.C_comp, mul_sub]

theorem degree_bdiff (g : Polynomial ℚ) (d : ℕ) (hd : g.degree = ((d + 1 : ℕ) : WithBot ℕ)) :
    (bdiff g).degree = (d : WithBot ℕ) := by
  have hnd : g.natDegree = d + 1 := Polynomial.natDegree_eq_of_degree_eq_some hd
  have hne : g ≠ 0 := by
    intro h0
    rw [h0, Polynomial.degree_zero] at hd
    exact WithBot.bot_ne_coe hd
  have hlc : g.coeff (d + 1) ≠ 0 := by
    rw [← hnd, Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hne
  have hexp := bdiff_sum_eq g (d + 2) (by omega)
  have hcoeff_d : (bdiff g).coeff d = g.coeff (d + 1) * ((d + 1 : ℕ) : ℚ) := by
    rw [hexp, Polynomial.finsetSum_coeff, sum_range_succ]
    have hlow :
        ∑ i ∈ range (d + 1), (Polynomial.C (g.coeff i) * bdiff (Polynomial.X ^ i)).coeff d = 0 := by
      refine sum_eq_zero fun i hi => ?_
      rw [Polynomial.coeff_C_mul, bdiff_X_pow_coeff_gt i d (by have := mem_range.mp hi; omega), mul_zero]
    rw [hlow, zero_add, Polynomial.coeff_C_mul, bdiff_X_pow_coeff_pred d]
  have hcoeff_ne : (bdiff g).coeff d ≠ 0 := by
    rw [hcoeff_d]
    exact mul_ne_zero hlc (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d))
  have hle : (bdiff g).degree ≤ (d : WithBot ℕ) := by
    rw [Polynomial.degree_le_iff_coeff_zero]
    intro k hk
    have hkd : d < k := by exact_mod_cast hk
    rw [hexp, Polynomial.finsetSum_coeff]
    refine sum_eq_zero fun i hi => ?_
    rw [Polynomial.coeff_C_mul, bdiff_X_pow_coeff_gt i k (by have := mem_range.mp hi; omega), mul_zero]
  exact le_antisymm hle (Polynomial.le_degree_of_ne_zero hcoeff_ne)

theorem degree_bdiff_iter (k : ℕ) :
    ∀ (d : ℕ) (g : Polynomial ℚ), g.degree = ((d + k : ℕ) : WithBot ℕ) →
      (bdiff^[k] g).degree = (d : WithBot ℕ) := by
  induction k with
  | zero =>
    intro d g hg
    simpa using hg
  | succ k ih =>
    intro d g hg
    rw [Function.iterate_succ_apply]
    have h1 : (bdiff g).degree = ((d + k : ℕ) : WithBot ℕ) := by
      apply degree_bdiff g (d + k)
      simpa [Nat.add_assoc] using hg
    exact ih d (bdiff g) h1

theorem bdiff_iter_Bpoly_sq (j : ℕ) :
    bdiff^[j] (Bpoly (2 * j) ^ 2) = Bpoly j ^ 2 * ppoly j := by
  rw [bdiff_iter, ppoly, mul_sum]
  refine sum_congr rfl fun m hm => ?_
  have hm' : m ≤ j := mem_range_succ_iff.1 hm
  rw [Polynomial.pow_comp, Bpoly_comp_sub_eq j m hm']
  ring

theorem degree_ppoly (j : ℕ) : (ppoly j).degree = (j : WithBot ℕ) := by
  have hdeg_g : (Bpoly (2 * j) ^ 2).degree = ((3 * j + j : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_pow, degree_Bpoly (2 * j)]
    have hmul : (2 : ℕ) • ((2 * j : ℕ) : WithBot ℕ) = ((2 * (2 * j) : ℕ) : WithBot ℕ) := by
      norm_cast
    rw [hmul]
    congr 1
    omega
  have hdeg_lhs : (bdiff^[j] (Bpoly (2 * j) ^ 2)).degree = ((3 * j : ℕ) : WithBot ℕ) :=
    degree_bdiff_iter j (3 * j) (Bpoly (2 * j) ^ 2) hdeg_g
  rw [bdiff_iter_Bpoly_sq, Polynomial.degree_mul, Polynomial.degree_pow, degree_Bpoly j] at hdeg_lhs
  have h2j : (2 : ℕ) • (j : WithBot ℕ) = ((2 * j : ℕ) : WithBot ℕ) := by
    norm_cast
  rw [h2j] at hdeg_lhs
  have hp_ne : ppoly j ≠ 0 := by
    intro h0
    rw [h0, Polynomial.degree_zero, WithBot.add_bot] at hdeg_lhs
    exact WithBot.bot_ne_coe hdeg_lhs
  rw [Polynomial.degree_eq_natDegree hp_ne] at hdeg_lhs ⊢
  norm_cast at hdeg_lhs
  congr 1
  omega

open OMA.S_oeis_a358628_c2 in
theorem eval_ppoly (j i : ℕ) :
    (A i j : ℚ) = ((i + j).choose j : ℚ) ^ 2 * (ppoly j).eval (i : ℚ) := by
  have hcl : (A i j : ℚ) = ∑ m ∈ range (j + 1),
      (-1 : ℚ) ^ m * (j.choose m : ℚ) * ((i + 2 * j - m).choose (2 * j) : ℚ) ^ 2 := by
    have h := congrArg (Int.cast : ℤ → ℚ) (closed j i i)
    rw [show B i i j = A i j from rfl] at h
    push_cast at h
    rw [h]
    refine sum_congr rfl fun m _ => ?_
    ring
  have hev := congrArg (Polynomial.eval (i : ℚ)) (bdiff_iter_Bpoly_sq j)
  rw [Polynomial.eval_mul, Polynomial.eval_pow, Bpoly_eval_nat] at hev
  rw [← hev, hcl, bdiff_iter, Polynomial.eval_finsetSum]
  refine sum_congr rfl fun m hm => ?_
  have hm' : m ≤ j := mem_range_succ_iff.1 hm
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_pow, Bpoly_eval_sub j m i hm']

end OMA.P_oeis_a358628_c2

open OMA.S_oeis_a358628_c2 OMA.P_oeis_a358628_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a358628_c2.main := by
  constructor
  · intro j
    have key : PowerSeries.mk (fun i => (A i j : ℚ))
        = (∑ k ∈ range (2 * j + 1), ((2 * j).choose k : PowerSeries ℚ) ^ 2 * PowerSeries.X ^ k)
          * (PowerSeries.mk 1 : PowerSeries ℚ) ^ (3 * j + 1) := by
      rw [PowerSeries.mk_one_pow_eq_mk_choose_add]
      ext i
      rw [PowerSeries.coeff_mk, sum_mul, map_sum]
      have c : (A i j : ℚ) = ∑ k ∈ range (2 * j + 1),
          (((2 * j).choose k : ℚ) ^ 2 * ((i + 3 * j - k).choose (3 * j) : ℚ)) := by
        exact_mod_cast coeffId i j
      rw [c]
      apply sum_congr rfl
      intro k hk
      have hk' := mem_range_succ_iff.1 hk
      have e : ((2 * j).choose k : PowerSeries ℚ) ^ 2 = PowerSeries.C (((2 * j).choose k : ℚ) ^ 2) := by
        simp
      rw [e, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
      by_cases h : k ≤ i
      · rw [if_pos h, PowerSeries.coeff_mk, show 3 * j + (i - k) = i + 3 * j - k by omega]
      · rw [if_neg h, choose_eq_zero_of_lt (by omega : i + 3 * j - k < 3 * j)]
        simp
    rw [key, mul_assoc, ← mul_pow, PowerSeries.mk_one_mul_one_sub_eq_one, one_pow, mul_one]
  · intro j
    exact ⟨ppoly j, degree_ppoly j, eval_ppoly j⟩
