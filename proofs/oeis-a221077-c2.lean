import OMAStatements.S_oeis_a221077_c2

/-!
Proof outline. Work in ZMod p. For n ≥ 1 every x satisfies x^(n+p-1) = x^n, so the
sums j! S(n, j) have period p - 1 in n, and they vanish for j > n (an iterated
difference of a power of lower degree). For p odd, 2^(p-1) = 1. Hence each
coefficient n! [x^n] tanh(x)^m has period p - 1 modulo p (the extra terms j > n
vanish), and so does a(n) (the extra terms m > n vanish).
-/

namespace OMA.P_oeis_a221077_c2

open OMA.S_oeis_a221077_c2 Finset

theorem s2_zero {n j : ℕ} (h : n < j) : stirling2Fact n j = 0 := by
  have h1 := congr_fun (fwdDiff_iter_pow_eq_zero_of_lt (R := ℤ) h) 0
  rw [fwdDiff_iter_eq_sum_shift] at h1
  unfold stirling2Fact
  simpa [smul_eq_mul] using h1

theorem tanh_zero {m n : ℕ} (h : n < m) : tanhPowCoeff m n = 0 := by
  unfold tanhPowCoeff
  rw [if_neg (by omega), Finset.Icc_eq_empty (by omega), sum_empty]

variable {p : ℕ} [Fact p.Prime]

theorem pow_per (x : ZMod p) {n : ℕ} (hn : 1 ≤ n) : x ^ (n + (p - 1)) = x ^ n := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).pos
  have e : n + (p - 1) = (n - 1) + p := by omega
  rw [e, pow_add, ZMod.pow_card, ← pow_succ]
  congr 1
  omega

theorem s2_cast (n j : ℕ) : ((stirling2Fact n j : ℤ) : ZMod p)
    = ∑ r ∈ range (j + 1), (-1 : ZMod p) ^ (j - r) * (Nat.choose j r : ZMod p) * (r : ZMod p) ^ n := by
  unfold stirling2Fact
  push_cast
  rfl

theorem s2_per {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    ((stirling2Fact (n + (p - 1)) j : ℤ) : ZMod p) = ((stirling2Fact n j : ℤ) : ZMod p) := by
  rw [s2_cast, s2_cast]
  apply sum_congr rfl
  intro r _
  rw [pow_per _ hn]

theorem two_pow (hp2 : p ≠ 2) : (2 : ZMod p) ^ (p - 1) = 1 := by
  apply ZMod.pow_card_sub_one_eq_one
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h'
  have h1 := Nat.le_of_dvd (by norm_num) hd
  have h2 := (Fact.out : p.Prime).two_le
  omega

theorem tanh_per (hp2 : p ≠ 2) {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    ((tanhPowCoeff m (n + (p - 1)) : ℤ) : ZMod p) = ((tanhPowCoeff m n : ℤ) : ZMod p) := by
  unfold tanhPowCoeff
  by_cases hm : m = 0
  · rw [if_pos hm, if_pos hm, if_neg (by omega), if_neg (by omega)]
  · rw [if_neg hm, if_neg hm]
    push_cast
    have hsub : Icc m n ⊆ Icc m (n + (p - 1)) := by
      intro j hj
      have := mem_Icc.mp hj
      exact mem_Icc.mpr ⟨this.1, by omega⟩
    rw [← sum_subset hsub]
    · apply sum_congr rfl
      intro j hj
      have hj' := (mem_Icc.mp hj).2
      rw [s2_per hn, show n + (p - 1) - j = (n - j) + (p - 1) from by omega, pow_add,
        two_pow hp2, mul_one]
    · intro j _ hj
      have hlt : n < j := by
        by_contra hc
        apply hj
        rename_i hj1
        exact mem_Icc.mpr ⟨(mem_Icc.mp hj1).1, by omega⟩
      rw [s2_per hn, s2_zero hlt]
      simp

theorem a_per (hp2 : p ≠ 2) {n : ℕ} (hn : 1 ≤ n) :
    ((a (n + (p - 1)) : ℤ) : ZMod p) = ((a n : ℤ) : ZMod p) := by
  unfold a
  push_cast
  have hsub : range (n + 1) ⊆ range (n + (p - 1) + 1) := by
    intro m hm
    have := mem_range.mp hm
    exact mem_range.mpr (by omega)
  rw [← sum_subset hsub]
  · apply sum_congr rfl
    intro m _
    rw [pow_per _ hn, tanh_per hp2 hn]
  · intro m _ hm
    have hlt : n < m := by
      by_contra hc
      exact hm (mem_range.mpr (by omega))
    rw [tanh_per hp2 hn, tanh_zero hlt]
    simp

theorem main' :
    ∀ p n : ℕ, p.Prime → p ≠ 2 → 1 ≤ n → a (n + (p - 1)) ≡ a n [ZMOD p] := by
  intro p n hp hp2 hn
  haveI : Fact p.Prime := ⟨hp⟩
  exact (ZMod.intCast_eq_intCast_iff _ _ p).mp (a_per hp2 hn)

end OMA.P_oeis_a221077_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a221077_c2.main := OMA.P_oeis_a221077_c2.main'
