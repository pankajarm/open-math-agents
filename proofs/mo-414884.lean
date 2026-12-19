import OMAStatements.S_mo_414884
import Mathlib

namespace OMA.W3011.mo414884

open scoped DirectSum BigOperators
open OMA.S_mo_414884

variable (V : ℕ × ℤ → Type) [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)]

def RaisesW (T : Operator V) (i : ℕ) (j : ℤ) : Prop :=
  ∀ (b : ℕ × ℤ) (x : V b) (c : ℕ × ℤ), c ≠ shift b i j →
    (T (DirectSum.lof ℝ _ V b x)) c = 0

theorem raisesW_of_raises (T : Operator V) (i : ℕ) (j : ℤ) (h : Raises V T i j) :
    RaisesW V T i j := by
  intro b x c hc
  obtain ⟨y, hy⟩ := h b x
  rw [hy, DirectSum.lof_eq_of]
  exact DirectSum.of_eq_of_ne _ _ _ hc

theorem eq_lof_of_supp (y : Forms V) (c0 : ℕ × ℤ) (h : ∀ c, c ≠ c0 → y c = 0) :
    y = DirectSum.lof ℝ _ V c0 (y c0) := by
  apply DFinsupp.ext
  intro c
  rw [DirectSum.lof_eq_of]
  by_cases hc : c = c0
  · subst hc
    rw [DirectSum.of_eq_same]
  · rw [h c hc, DirectSum.of_eq_of_ne _ _ _ hc]

theorem raisesW_mul (S T : Operator V) (i i' : ℕ) (j j' : ℤ)
    (hS : RaisesW V S i j) (hT : RaisesW V T i' j') :
    RaisesW V (T * S) (i + i') (j + j') := by
  intro b x c hc
  have e := eq_lof_of_supp V (S (DirectSum.lof ℝ _ V b x)) (shift b i j) (hS b x)
  rw [Module.End.mul_apply, e]
  apply hT
  intro hc'
  apply hc
  rw [hc']
  simp [shift, add_assoc]

theorem raisesW_congr (T : Operator V) (i i' : ℕ) (j j' : ℤ) (h : RaisesW V T i j)
    (hi : i = i') (hj : j = j') : RaisesW V T i' j' := by
  subst hi; subst hj; exact h

theorem raisesW_sum {ι : Type} (s : Finset ι) (f : ι → Operator V) (i : ℕ) (j : ℤ)
    (h : ∀ k ∈ s, RaisesW V (f k) i j) : RaisesW V (∑ k ∈ s, f k) i j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro b x c hc
    simp
  | insert a s ha ih =>
    intro b x c hc
    rw [Finset.sum_insert ha, LinearMap.add_apply, DirectSum.add_apply]
    rw [h a (Finset.mem_insert_self a s) b x c hc,
      ih (fun k hk => h k (Finset.mem_insert_of_mem hk)) b x c hc, add_zero]

theorem coeff_sq_raises (P : Polynomial (Operator V))
    (hP : ∀ i : ℕ, Raises V (P.coeff i) i (1 - (i : ℤ))) (k : ℕ) :
    RaisesW V ((P * P).coeff k) k (2 - (k : ℤ)) := by
  rw [Polynomial.coeff_mul]
  apply raisesW_sum
  intro p hp
  have hk : p.1 + p.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have := raisesW_mul V (P.coeff p.2) (P.coeff p.1) p.2 p.1 (1 - (p.2 : ℤ)) (1 - (p.1 : ℤ))
    (raisesW_of_raises V _ _ _ (hP p.2)) (raisesW_of_raises V _ _ _ (hP p.1))
  refine raisesW_congr V _ _ _ _ _ this (by omega) ?_
  rw [← hk]; push_cast; ring

theorem total_sq (P : Polynomial (Operator V)) :
    total V P * total V P = ∑ k ∈ Finset.range ((P * P).natDegree + 1), (P * P).coeff k := by
  have h1 : total V P * total V P = (P * P).eval 1 := by
    unfold total
    unfold Polynomial.eval
    rw [Polynomial.eval₂_mul_noncomm]
    intro k
    exact Commute.one_right _
  rw [h1, Polynomial.eval_eq_sum_range]
  simp

theorem coeff_zero_of_total (P : Polynomial (Operator V))
    (hP : ∀ i : ℕ, Raises V (P.coeff i) i (1 - (i : ℤ)))
    (h : total V P * total V P = 0) (k : ℕ) : (P * P).coeff k = 0 := by
  classical
  rw [total_sq] at h
  set S := Finset.range ((P * P).natDegree + 1)
  apply DirectSum.linearMap_ext
  intro b
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, LinearMap.zero_comp, LinearMap.zero_apply]
  apply DFinsupp.ext
  intro c
  simp only [DirectSum.zero_apply]
  by_cases hc : c = shift b k (2 - (k : ℤ))
  · have h2 := congrArg (fun T : Operator V => (T (DirectSum.lof ℝ _ V b x)) c) h
    simp only [LinearMap.zero_apply, DirectSum.zero_apply] at h2
    rw [LinearMap.sum_apply] at h2
    have h3 : (∑ c' ∈ S, (P * P).coeff c' (DirectSum.lof ℝ _ V b x)) c =
        ∑ c' ∈ S, ((P * P).coeff c' (DirectSum.lof ℝ _ V b x)) c := by
      rw [DirectSum.apply_eq_component (R := ℝ), map_sum]
      simp only [← DirectSum.apply_eq_component (R := ℝ)]
    rw [h3, Finset.sum_eq_single k] at h2
    · exact h2
    · intro k' _ hk'
      apply coeff_sq_raises V P hP k' b x c
      rw [hc]
      simp only [shift, ne_eq, Prod.mk.injEq, not_and]
      intro h4
      omega
    · intro hk
      have : (P * P).coeff k = 0 := by
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        simp only [S, Finset.mem_range, not_lt] at hk
        omega
      rw [this]
      simp
  · exact coeff_sq_raises V P hP k b x c hc

theorem coeff_formulas (P : Polynomial (Operator V)) :
    let a := P.coeff
    (P * P).coeff 0 = a 0 * a 0 ∧
    (P * P).coeff 1 = a 0 * a 1 + a 1 * a 0 ∧
    (P * P).coeff 2 = a 0 * a 2 + a 2 * a 0 + a 1 * a 1 ∧
    (P * P).coeff 3 = a 0 * a 3 + a 3 * a 0 + (a 1 * a 2 + a 2 * a 1) ∧
    ∀ n : ℕ, (P * P).coeff (n + 4) = a 0 * a (n + 4) + a (n + 4) * a 0 +
      (a 1 * a (n + 3) + a (n + 3) * a 1) +
      (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, a (p.1 + 2) * a (p.2 + 2)) := by
  intro a
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Polynomial.coeff_mul]; simp [a]
  · rw [Polynomial.coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_succ]
    simp [a]
  · rw [Polynomial.coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ]
    simp [a]
    abel
  · rw [Polynomial.coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.sum_antidiagonal_succ]
    simp [a]
    abel
  · intro n
    rw [Polynomial.coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ',
      Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ']
    simp only [a, add_assoc, zero_add]
    norm_num

end OMA.W3011.mo414884

theorem OMA.solution : type_of% @OMA.S_mo_414884.main := by
  intro V _ _ P hP
  obtain ⟨c0, c1, c2, c3, c4⟩ := OMA.W3011.mo414884.coeff_formulas V P
  constructor
  · intro h
    have hc := OMA.W3011.mo414884.coeff_zero_of_total V P hP h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [← c0]; exact hc 0
    · rw [← c1]; exact hc 1
    · rw [← c2]; exact hc 2
    · rw [← c3]; exact hc 3
    · intro n; rw [← c4 n]; exact hc (n + 4)
  · rintro ⟨e0, e1, e2, e3, e4⟩
    have hc : ∀ k, (P * P).coeff k = 0 := by
      intro k
      match k with
      | 0 => rw [c0]; exact e0
      | 1 => rw [c1]; exact e1
      | 2 => rw [c2]; exact e2
      | 3 => rw [c3]; exact e3
      | n + 4 => rw [c4 n]; exact e4 n
    rw [OMA.W3011.mo414884.total_sq]
    simp [hc]
