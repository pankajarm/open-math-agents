import OMAStatements.S_mo_295924_c2
import Mathlib

namespace W5P295924

open ArithmeticFunction OMA.S_mo_295924_c2

lemma key (D : Multiset ℕ) (m : ℕ) (hm : 0 < m) :
    pointCount D m = ∑ d ∈ m.divisors, (d : ℤ) * (D.count d : ℤ) := by
  unfold pointCount
  induction D using Multiset.induction_on with
  | empty => simp
  | cons a D ih =>
    rw [Multiset.filter_cons]
    simp only [Multiset.count_cons, Nat.cast_add, mul_add, Finset.sum_add_distrib, ← ih]
    have h2 : ∑ d ∈ m.divisors, (d : ℤ) * ((if d = a then 1 else 0 : ℕ) : ℤ)
        = if a ∣ m then (a : ℤ) else 0 := by
      have : ∀ d ∈ m.divisors, (d : ℤ) * ((if d = a then 1 else 0 : ℕ) : ℤ)
          = if d = a then (a : ℤ) else 0 := by
        intro d _
        split_ifs with h <;> simp [h]
      rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
      simp [Nat.mem_divisors, hm.ne']
    rw [h2]
    split_ifs with h
    · simp [Multiset.sum_cons]
      ring
    · simp

lemma inv_fwd (N f : ℕ → ℤ) (h : ∀ m, 0 < m → ∑ d ∈ m.divisors, f d = N m) :
    ∀ m, 0 < m → mob N m = f m := by
  have := (sum_eq_iff_sum_mul_moebius_eq (R := ℤ) (f := f) (g := N)).1 (fun n hn => h n hn)
  intro m hm
  unfold mob
  exact this m hm

lemma inv_bwd (N f : ℕ → ℤ) (h : ∀ m, 0 < m → mob N m = f m) :
    ∀ m, 0 < m → ∑ d ∈ m.divisors, f d = N m :=
  (sum_eq_iff_sum_mul_moebius_eq (R := ℤ) (f := f) (g := N)).2 (fun n hn => by
    have := h n hn; unfold mob at this; exact this)

end W5P295924

open W5P295924 ArithmeticFunction OMA.S_mo_295924_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_295924_c2.main := by
  intro N
  constructor
  · rintro ⟨D, hpos, hN⟩
    have hsum : ∀ m : ℕ, 0 < m → ∑ d ∈ m.divisors, ((d : ℕ) : ℤ) * ((D.count d : ℕ) : ℤ) = N m := by
      intro m hm
      rw [hN m hm, key D m hm]
    have hmob := inv_fwd N (fun d : ℕ => ((d : ℕ) : ℤ) * ((D.count d : ℕ) : ℤ)) hsum
    refine ⟨fun m hm => ?_, ⟨D.sum, fun m hm => ?_⟩⟩
    · rw [hmob m hm]
      exact ⟨by positivity, dvd_mul_right _ _⟩
    · rw [hmob m (by omega)]
      have : D.count m = 0 := by
        rw [Multiset.count_eq_zero]
        intro hmem
        have := Multiset.le_sum_of_mem hmem
        omega
      simp [this]
  · rintro ⟨hdiv, M, hM⟩
    let c : ℕ → ℕ := fun m => (mob N m / m).toNat
    let D : Multiset ℕ := ∑ m ∈ Finset.Icc 1 M, Multiset.replicate (c m) m
    have hcount : ∀ d, D.count d = if d ∈ Finset.Icc 1 M then c d else 0 := by
      intro d
      simp only [D, Multiset.count_sum', Multiset.count_replicate]
      rw [Finset.sum_ite_eq']
    have hf : ∀ m, 0 < m → mob N m = (m : ℤ) * (D.count m : ℤ) := by
      intro m hm
      rw [hcount m]
      split_ifs with hmem
      · obtain ⟨h0, hd⟩ := hdiv m hm
        simp only [c]
        rw [Int.toNat_of_nonneg (Int.ediv_nonneg h0 (by positivity)), Int.mul_ediv_cancel' hd]
      · have : M < m := by
          simp only [Finset.mem_Icc, not_and_or, not_le] at hmem
          omega
        simp [hM m this]
    refine ⟨D, fun d hd => ?_, fun m hm => ?_⟩
    · simp only [D, Multiset.mem_sum, Multiset.mem_replicate] at hd
      obtain ⟨x, hx, _, rfl⟩ := hd
      exact (Finset.mem_Icc.1 hx).1
    · rw [key D m hm]
      exact (inv_bwd N _ hf m hm).symm
