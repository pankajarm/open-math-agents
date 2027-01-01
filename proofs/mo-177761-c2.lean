import OMAStatements.S_mo_177761_c2
import Mathlib

namespace OMAProof177761

open OMA.S_mo_177761_c2

/-- Square-and-multiply computes the power. -/
private lemma fastPow_eq {K : Type} [Monoid K] : ∀ (e : ℕ) (x : K), fastPow x e = x ^ e := by
  intro e
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    intro x
    rw [fastPow]
    by_cases h : e = 0
    · simp [h]
    · have hlt : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero h) (by norm_num)
      have hsq : (x * x) ^ (e / 2) = x ^ (2 * (e / 2)) := by
        rw [← sq, ← pow_mul]
      rw [dif_neg h]
      by_cases hpar : e % 2 = 0
      · have he : 2 * (e / 2) = e := by omega
        rw [if_pos hpar, ih (e / 2) hlt (x * x), hsq, he]
      · have he : 2 * (e / 2) + 1 = e := by omega
        rw [if_neg hpar, ih (e / 2) hlt (x * x), hsq, ← pow_succ', he]

/-- The cost of square-and-multiply is logarithmic in the exponent. -/
private lemma fastCost_le : ∀ e : ℕ, fastCost e ≤ 2 * Nat.log 2 e + 2 := by
  intro e
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    rw [fastCost]
    by_cases h : e = 0
    · simp [h]
    · have hlt : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero h) (by norm_num)
      have hrec := ih (e / 2) hlt
      by_cases h1 : e = 1
      · subst h1
        have h0 : fastCost 0 = 0 := by rw [fastCost]; simp
        norm_num [h0]
      · have h2 : 2 ≤ e := by omega
        have hlog : 1 ≤ Nat.log 2 e := Nat.log_pos (by norm_num) h2
        have hdiv : Nat.log 2 (e / 2) = Nat.log 2 e - 1 := Nat.log_div_base 2 e
        rw [hdiv] at hrec
        rw [dif_neg h]
        split <;> omega

/-- Evaluating the sparse list agrees with evaluating the polynomial it denotes. -/
private lemma sparseEval_eq {K : Type} [CommRing K] (ts : List (K × ℕ)) (x : K) :
    sparseEval ts x = (sparsePoly ts).eval x := by
  induction ts with
  | nil => simp [sparseEval, sparsePoly]
  | cons t ts ih =>
    simp only [sparseEval, sparsePoly, List.map_cons, List.sum_cons, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] at *
    rw [fastPow_eq, ih]

end OMAProof177761

theorem OMA.solution : type_of% @OMA.S_mo_177761_c2.main := by
  intro K _ ts m
  refine ⟨fun x => OMAProof177761.sparseEval_eq ts x, OMAProof177761.fastCost_le, ?_, ?_⟩
  · -- cost bound in the question's regime: `m` terms, exponents below `2 ^ m`
    intro hlen hexp
    have hterm : ∀ c ∈ ts.map (fun t => OMA.S_mo_177761_c2.fastCost t.2 + 1), c ≤ 2 * m + 3 := by
      intro c hc
      simp only [List.mem_map] at hc
      obtain ⟨t, ht, rfl⟩ := hc
      have hlt : t.2 < 2 ^ m := hexp t ht
      have hcost := OMAProof177761.fastCost_le t.2
      by_cases h0 : t.2 = 0
      · simp [h0, OMA.S_mo_177761_c2.fastCost]
      · have hlog : Nat.log 2 t.2 < m :=
          Nat.log_lt_of_lt_pow h0 hlt
        omega
    have hsum := List.sum_le_card_nsmul
      (ts.map (fun t => OMA.S_mo_177761_c2.fastCost t.2 + 1)) (2 * m + 3) hterm
    simp only [List.length_map, smul_eq_mul] at hsum
    calc OMA.S_mo_177761_c2.sparseCost ts
        = (ts.map (fun t => OMA.S_mo_177761_c2.fastCost t.2 + 1)).sum := rfl
      _ ≤ ts.length * (2 * m + 3) := hsum
      _ ≤ m * (2 * m + 3) := Nat.mul_le_mul_right _ hlen
  · constructor
    · rintro ⟨a, ha⟩
      exact ⟨a, by rw [OMAProof177761.sparseEval_eq ts a, ha]⟩
    · rintro ⟨a, ha⟩
      exact ⟨a, by rw [← OMAProof177761.sparseEval_eq ts a, ha]⟩
