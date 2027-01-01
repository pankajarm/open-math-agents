import OMAStatements.S_mo_156128_c2
import Mathlib

namespace W156128
open OMA.S_mo_156128_c2 ArithmeticFunction
open scoped ArithmeticFunction.Moebius

lemma musum (g : ℕ) (hg : g ≠ 0) : (∑ d ∈ g.divisors, (μ d : ℤ)) = if g = 1 then 1 else 0 := by
  have := congrArg (fun f : ArithmeticFunction ℤ => f g) moebius_mul_coe_zeta
  simp only [coe_mul_zeta_apply, one_apply] at this
  exact this

lemma cntFormula (n x : ℕ) (hn : 1 ≤ n) :
    (cnt n x : ℤ) = ∑ d ∈ n.divisors, (μ d : ℤ) * ((x / d : ℕ) : ℤ) := by
  classical
  have h1 : (cnt n x : ℤ) = ∑ t ∈ Finset.Icc 1 x, ∑ d ∈ n.divisors, if d ∣ t then (μ d : ℤ) else 0 := by
    rw [cnt, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht0 : t ≠ 0 := by have := (Finset.mem_Icc.1 ht).1; omega
    have hg : Nat.gcd t n ≠ 0 := Nat.gcd_ne_zero_left ht0
    rw [show (if t.Coprime n then (1:ℤ) else 0) = if Nat.gcd t n = 1 then 1 else 0 from rfl,
      ← Finset.sum_filter, ← musum _ hg]
    apply Finset.sum_congr
    · ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      exact ⟨fun h => ⟨⟨h.1.2, by omega⟩, h.1.1⟩, fun h => ⟨⟨h.2, h.1.1⟩, hg⟩⟩
    · intros; rfl
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 2
  have : Finset.Icc 1 x = Finset.Ioc 0 x := by ext t; simp; omega
  rw [this, Nat.Ioc_filter_dvd_card_eq_div]

lemma phiFormula (n : ℕ) (hn : 1 ≤ n) :
    (Nat.totient n : ℤ) = ∑ d ∈ n.divisors, (μ d : ℤ) * ((n / d : ℕ) : ℤ) := by
  rw [← cntFormula n n hn]
  congr 1
  rw [cnt, ← Nat.filter_coprime_Ico_eq_totient n 1]
  have : Finset.Icc 1 n = Finset.Ico 1 (1 + n) := by ext t; simp; omega
  rw [this]
  congr 1
  ext t
  simp [Nat.coprime_comm]

lemma formula (n x : ℕ) (hn : 1 ≤ n) :
    dev n x = -∑ d ∈ n.divisors, (μ d : ℤ) * ((n / d : ℕ) : ℤ) * ((x % d : ℕ) : ℤ) := by
  rw [dev, cntFormula n x hn, phiFormula n hn, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
  have e1 : ((d * (n / d) : ℕ) : ℤ) = n := by rw [Nat.mul_div_cancel' hdn]
  have e2 : ((d * (x / d) + x % d : ℕ) : ℤ) = x := by rw [Nat.div_add_mod]
  rw [Nat.cast_mul] at e1
  rw [Nat.cast_add, Nat.cast_mul] at e2
  linear_combination (-(μ d : ℤ) * ((x / d : ℕ) : ℤ)) * e1 + (μ d : ℤ) * ((n / d : ℕ) : ℤ) * e2

lemma term_lt (n x d : ℕ) (hd : d ∈ n.divisors) : ((n / d : ℕ) : ℤ) * ((x % d : ℕ) : ℤ) < n := by
  have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hn : n ≠ 0 := (Nat.mem_divisors.1 hd).2
  have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
  have h1 : x % d < d := Nat.mod_lt _ hd0
  have h2 : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdn) hd0
  have : (n / d) * (x % d) < n := by
    calc (n / d) * (x % d) < (n / d) * d := Nat.mul_lt_mul_of_pos_left h1 h2
      _ = n := Nat.div_mul_cancel hdn
  exact_mod_cast this

lemma upper (n x : ℕ) (hn : 2 ≤ n) : dev n x < n * ((n.divisors.filter (fun d => μ d = -1)).card : ℤ) := by
  classical
  rw [formula n x (by omega), ← Finset.sum_neg_distrib]
  have hne : (n.divisors.filter (fun d => μ d = -1)).Nonempty := by
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    exact ⟨p, Finset.mem_filter.2 ⟨Nat.mem_divisors.2 ⟨hpn, by omega⟩, moebius_apply_prime hp⟩⟩
  calc _ ≤ ∑ d ∈ n.divisors, if μ d = -1 then ((n / d : ℕ) : ℤ) * ((x % d : ℕ) : ℤ) else 0 := by
        refine Finset.sum_le_sum fun d _ => ?_
        have h0 : 0 ≤ ((n / d : ℕ) : ℤ) * ((x % d : ℕ) : ℤ) := by positivity
        rw [mul_assoc]
        generalize ((n / d : ℕ) : ℤ) * ((x % d : ℕ) : ℤ) = a at h0 ⊢
        rcases moebius_eq_or d with h | h | h <;> simp [h] <;> linarith
    _ = ∑ d ∈ n.divisors.filter (fun d => μ d = -1), ((n / d : ℕ) : ℤ) * ((x % d : ℕ) : ℤ) := by
        rw [Finset.sum_filter]
    _ < ∑ d ∈ n.divisors.filter (fun d => μ d = -1), (n : ℤ) :=
        Finset.sum_lt_sum_of_nonempty hne fun d hd => term_lt n x d (Finset.mem_filter.1 hd).1
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

lemma lower (n x : ℕ) (hn : 1 ≤ n) : -(n * ((n.divisors.filter (fun d => μ d = 1)).card : ℤ)) < dev n x := by
  classical
  rw [formula n x hn, neg_lt_neg_iff]
  have hne : (n.divisors.filter (fun d => μ d = 1)).Nonempty :=
    ⟨1, Finset.mem_filter.2 ⟨Nat.mem_divisors.2 ⟨one_dvd n, by omega⟩, moebius_apply_one⟩⟩
  calc _ ≤ ∑ d ∈ n.divisors, if μ d = 1 then ((n / d : ℕ) : ℤ) * ((x % d : ℕ) : ℤ) else 0 := by
        refine Finset.sum_le_sum fun d _ => ?_
        have h0 : 0 ≤ ((n / d : ℕ) : ℤ) * ((x % d : ℕ) : ℤ) := by positivity
        rw [mul_assoc]
        generalize ((n / d : ℕ) : ℤ) * ((x % d : ℕ) : ℤ) = a at h0 ⊢
        rcases moebius_eq_or d with h | h | h <;> simp [h] <;> linarith
    _ = ∑ d ∈ n.divisors.filter (fun d => μ d = 1), ((n / d : ℕ) : ℤ) * ((x % d : ℕ) : ℤ) := by
        rw [Finset.sum_filter]
    _ < ∑ d ∈ n.divisors.filter (fun d => μ d = 1), (n : ℤ) :=
        Finset.sum_lt_sum_of_nonempty hne fun d hd => term_lt n x d (Finset.mem_filter.1 hd).1
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

end W156128

theorem OMA.solution : type_of% @OMA.S_mo_156128_c2.main :=
  ⟨W156128.formula, W156128.upper, W156128.lower⟩
