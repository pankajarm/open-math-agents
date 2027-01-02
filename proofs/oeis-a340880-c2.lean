import OMAStatements.S_oeis_a340880_c2
import Mathlib

/-! Proof of `OMA.S_oeis_a340880_c2.main`.
Conjunct (i) is proved by the merged proof of oeis-a340880 on upstream main by @Masquer
(PR #42712), copied below with its namespace renamed and its final theorem turned into
`parent_main` (the merged file has no header comment). Conjunct (ii) (`site_main`) is proved
after it. -/

namespace OMA.P_oeis_a340880_c2

open OMA.S_oeis_a340880_c2 Finset

theorem parent_main : ∀ q N : ℤ, N≠0 →
    ∃ B P : ℕ, 0<B ∧ 0<P ∧ ∀ n≥B, R q (n+P) ≡ R q n [ZMOD N] := by
  intro q N _
  have : NeZero N.natAbs := ⟨by simpa⟩
  have L n : R q (n+1) = ((1+q)^n-1) * R q n + (1+q)^(n*(n+1)/2) := by
    simp [R, sum_range_succ, mul_sum]
    congr! 1
    grind [prod_Ico_succ_top]
  have T n := Nat.triangle_succ (n+1)
  let s n := ![((1+q)^n : ZMod N.natAbs), (1+q)^(n*(n+1)/2), R q n]
  obtain ⟨i, j, l, h⟩ := Finite.wellQuasiOrdered Eq s
  have H : ∀ n ≥ i, s (n+(j-i)) = s n := Nat.le_induction (by simp [l.le, h]) fun n _ _ => by
    simp_all [s, pow_add, mul_comm, add_right_comm]
  exact ⟨j, j-i, by omega, by omega, fun n _ =>
    ((CharP.intCast_eq_intCast ..).1 (congrFun (H n (by omega)) 2)).of_dvd Int.dvd_natAbs_self⟩

/-! The comment's series, in any commutative ring, with `x` for `1 + q`. -/

section Ring
variable {A : Type*} [CommRing A] (x : A)

/-- `(x;x)_k = Prod_{j=1..k} (1 - x^j)`. -/
def poch (k : ℕ) : A := ∏ j ∈ range k, (1 - x ^ (j + 1))

/-- Partial sums `Sum_{k<N} x^(n k) (x;x)_k` of the comment's `S(n, q)`. -/
def G (n N : ℕ) : A := ∑ k ∈ range N, x ^ (n * k) * poch x k

/-- The row polynomial of the formula line, in `x`. -/
def Rx (n : ℕ) : A := ∑ k ∈ range n, x ^ (k * (k + 1) / 2) * ∏ j ∈ Ico (k + 1) n, (x ^ j - 1)

lemma tele (n N : ℕ) :
    x ^ (n + 1) * G x (n + 1) N = (x ^ n - 1) * G x n N + 1 - x ^ (n * N) * poch x N := by
  induction N with
  | zero => simp [G, poch]
  | succ N ih =>
    have hp : poch x (N + 1) = poch x N * (1 - x ^ (N + 1)) := by
      simp [poch, prod_range_succ]
    simp only [G, sum_range_succ] at ih ⊢
    rw [hp]
    have e1 : x ^ ((n + 1) * N) = x ^ (n * N) * x ^ N := by rw [← pow_add]; ring_nf
    have e2 : x ^ (n * (N + 1)) = x ^ (n * N) * x ^ n := by rw [← pow_add]; ring_nf
    rw [e1, e2]
    linear_combination ih

lemma Rx_succ (n : ℕ) : Rx x (n + 1) = (x ^ n - 1) * Rx x n + x ^ (n * (n + 1) / 2) := by
  simp only [Rx, sum_range_succ, mul_sum]
  simp only [Ico_self, prod_empty, mul_one]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  rw [prod_Ico_succ_top (by omega)]
  ring

lemma finite_identity (n : ℕ) (hn : 1 ≤ n) (N : ℕ) :
    ∃ e : A, x ^ (n * (n + 1) / 2) * G x n N = Rx x n - poch x N * e := by
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨1, ?_⟩
    have := tele x 0 N
    simp only [zero_add, pow_zero, sub_self, zero_mul, pow_one, zero_mul, one_mul] at this
    simp only [Rx, show (1 * (1 + 1) / 2) = 1 from rfl, pow_one, range_one, sum_singleton,
      Nat.zero_div, pow_zero, one_mul, zero_add, Ico_self, prod_empty, mul_one]
    rw [this]
  | succ n hn ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨(x ^ n - 1) * e + x ^ (n * (n + 1) / 2) * x ^ (n * N), ?_⟩
    have ht : (n + 1) * (n + 1 + 1) / 2 = n * (n + 1) / 2 + (n + 1) := by
      have h2 : (n + 1) * (n + 1 + 1) = n * (n + 1) + (n + 1) * 2 := by ring
      rw [h2, Nat.add_mul_div_right _ _ (by norm_num)]
    rw [ht, pow_add, mul_assoc, tele, Rx_succ]
    linear_combination (x ^ n - 1) * he

lemma map_Rx {B : Type*} [CommRing B] (φ : A →+* B) (n : ℕ) : φ (Rx x n) = Rx (φ x) n := by
  simp [Rx, map_sum, map_prod, map_pow, map_sub, map_one]

end Ring

/-! Specialising to `x = 1 + X` in `ℤ⟦X⟧`. -/

open PowerSeries
open scoped PowerSeries.WithPiTopology

lemma X_dvd_poch_factor (j : ℕ) : (X : ℤ⟦X⟧) ∣ 1 - (1 + X) ^ (j + 1) := by
  have h := sub_dvd_pow_sub_pow ((1 : ℤ⟦X⟧) + X) 1 (j + 1)
  rw [add_sub_cancel_left, one_pow] at h
  rw [← neg_sub]
  exact dvd_neg.mpr h

lemma coeff_poch_mul (k d : ℕ) (hd : d < k) (u : ℤ⟦X⟧) :
    coeff d (poch (1 + X : ℤ⟦X⟧) k * u) = 0 := by
  have h1 : (X : ℤ⟦X⟧) ^ k ∣ poch (1 + X : ℤ⟦X⟧) k := by
    have := prod_dvd_prod_of_dvd (s := range k) (fun _ => (X : ℤ⟦X⟧))
      (fun j => 1 - (1 + X) ^ (j + 1)) (fun j _ => X_dvd_poch_factor j)
    rw [poch]; simpa [prod_const, card_range] using this
  obtain ⟨v, hv⟩ := h1
  rw [hv, mul_assoc, coeff_X_pow_mul', if_neg (by omega)]

lemma series_hasSum (n : ℕ) (hn : 1 ≤ n) :
    HasSum (fun k : ℕ => (1 + X : ℤ⟦X⟧) ^ (n * k + n * (n + 1) / 2) *
        ∏ j ∈ range k, (1 - (1 + X) ^ (j + 1))) (Rx (1 + X : ℤ⟦X⟧) n) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro d
  have hz : ∀ k ∉ range (d + 1), coeff d ((1 + X : ℤ⟦X⟧) ^ (n * k + n * (n + 1) / 2) *
      ∏ j ∈ range k, (1 - (1 + X) ^ (j + 1))) = 0 := by
    intro k hk
    rw [mem_range, not_lt] at hk
    rw [mul_comm]
    exact coeff_poch_mul k d (by omega) _
  suffices hv : coeff d (Rx (1 + X : ℤ⟦X⟧) n) = ∑ k ∈ range (d + 1),
      coeff d ((1 + X : ℤ⟦X⟧) ^ (n * k + n * (n + 1) / 2) *
        ∏ j ∈ range k, (1 - (1 + X) ^ (j + 1))) by
    rw [hv]; exact hasSum_sum_of_ne_finset_zero hz
  obtain ⟨e, he⟩ := finite_identity (1 + X : ℤ⟦X⟧) n hn (d + 1)
  have : Rx (1 + X : ℤ⟦X⟧) n = (1 + X) ^ (n * (n + 1) / 2) * G (1 + X) n (d + 1) +
      poch (1 + X) (d + 1) * e := by rw [he]; ring
  rw [this, map_add, coeff_poch_mul (d + 1) d (by omega), add_zero, G, mul_sum, map_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [poch, pow_add]; ring_nf

/-! The polynomial, its degree and leading coefficient. -/

open Polynomial in
lemma term_monic (n k : ℕ) (hk : k < n) :
    ((Polynomial.X + 1 : ℤ[X]) ^ (k * (k + 1) / 2) * ∏ j ∈ Ico (k + 1) n, ((Polynomial.X + 1) ^ j - 1)).Monic ∧
    ((Polynomial.X + 1 : ℤ[X]) ^ (k * (k + 1) / 2) * ∏ j ∈ Ico (k + 1) n, ((Polynomial.X + 1) ^ j - 1)).natDegree =
      n * (n - 1) / 2 := by
  have hm1 : ((Polynomial.X + 1 : ℤ[X]) ^ (k * (k + 1) / 2)).Monic := (monic_X_add_C 1).pow _
  have hf : ∀ j ∈ Ico (k + 1) n, ((Polynomial.X + 1 : ℤ[X]) ^ j - 1).Monic ∧
      ((Polynomial.X + 1 : ℤ[X]) ^ j - 1).natDegree = j := by
    intro j hj
    rw [mem_Ico] at hj
    have hm : ((Polynomial.X + 1 : ℤ[X]) ^ j).Monic := (monic_X_add_C 1).pow _
    have hd : ((Polynomial.X + 1 : ℤ[X]) ^ j).natDegree = j := by
      simpa using natDegree_pow_X_add_C (R := ℤ) j 1
    have h1 : ((Polynomial.X + 1 : ℤ[X]) ^ j - 1) = (Polynomial.X + 1) ^ j - Polynomial.C 1 := by simp
    refine ⟨?_, ?_⟩
    · rw [h1]; exact hm.sub_of_left (by
        rw [degree_C one_ne_zero]
        exact natDegree_pos_iff_degree_pos.mp (by omega))
    · rw [h1, natDegree_sub_C, hd]
  have hm2 : (∏ j ∈ Ico (k + 1) n, ((Polynomial.X + 1 : ℤ[X]) ^ j - 1)).Monic :=
    monic_prod_of_monic _ _ fun j hj => (hf j hj).1
  refine ⟨hm1.mul hm2, ?_⟩
  rw [hm1.natDegree_mul hm2, natDegree_prod_of_monic _ _ fun j hj => (hf j hj).1,
    sum_congr rfl fun j hj => (hf j hj).2]
  rw [show ((Polynomial.X + 1 : ℤ[X]) ^ (k * (k + 1) / 2)).natDegree = k * (k + 1) / 2 by
    simpa using natDegree_pow_X_add_C (R := ℤ) (k * (k + 1) / 2) 1]
  have hs := Finset.sum_range_id_mul_two n
  have hs2 := Finset.sum_range_id_mul_two (k + 1)
  have hsplit := Finset.sum_range_add_sum_Ico (fun j => j) (show k + 1 ≤ n by omega)
  have e1 : k * (k + 1) / 2 = (∑ i ∈ range (k + 1), i) := by
    apply Nat.div_eq_of_eq_mul_left two_pos
    rw [hs2, Nat.add_sub_cancel]; ring
  have e2 : n * (n - 1) / 2 = (∑ i ∈ range n, i) := Nat.div_eq_of_eq_mul_left two_pos hs.symm
  rw [e1, e2, ← hsplit]

theorem site_main (n : ℕ) (hn : 1 ≤ n) : ∃ P : Polynomial ℤ,
      HasSum (fun k : ℕ => (1 + X : ℤ⟦X⟧) ^ (n * k + n * (n + 1) / 2) *
        ∏ j ∈ range k, (1 - (1 + X) ^ (j + 1))) (P : ℤ⟦X⟧) ∧
      P.natDegree = n * (n - 1) / 2 ∧ P.leadingCoeff = n ∧
      ∀ q : ℤ, P.eval q = R q n := by
  refine ⟨Rx (Polynomial.X + 1 : Polynomial ℤ) n, ?_, ?_⟩
  · have hc := map_Rx (Polynomial.X + 1 : Polynomial ℤ) (Polynomial.coeToPowerSeries.ringHom) n
    simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_add, Polynomial.coe_X,
      Polynomial.coe_one] at hc
    rw [hc, add_comm X 1]
    exact series_hasSum n hn
  · have hcoeff : (Rx (Polynomial.X + 1 : Polynomial ℤ) n).coeff (n * (n - 1) / 2) = n := by
      rw [Rx, Polynomial.finsetSum_coeff]
      have h1 : ∀ k ∈ range n, ((Polynomial.X + 1 : Polynomial ℤ) ^ (k * (k + 1) / 2) *
          ∏ j ∈ Ico (k + 1) n, ((Polynomial.X + 1) ^ j - 1)).coeff (n * (n - 1) / 2) = 1 := by
        intro k hk
        rw [mem_range] at hk
        have h := term_monic n k hk
        rw [← h.2]; exact h.1.coeff_natDegree
      rw [sum_congr rfl h1]
      simp
    have hle : (Rx (Polynomial.X + 1 : Polynomial ℤ) n).natDegree ≤ n * (n - 1) / 2 := by
      rw [Rx]
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
      rw [mem_range] at hk
      exact (term_monic n k hk).2.le
    have hdeg : (Rx (Polynomial.X + 1 : Polynomial ℤ) n).natDegree = n * (n - 1) / 2 :=
      le_antisymm hle (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; exact_mod_cast (by omega)))
    refine ⟨hdeg, ?_, ?_⟩
    · rw [Polynomial.leadingCoeff, hdeg, hcoeff]
    · intro q
      have := map_Rx (Polynomial.X + 1 : Polynomial ℤ) (Polynomial.evalRingHom q) n
      rw [Polynomial.coe_evalRingHom] at this
      rw [this, R, Rx]
      simp [add_comm]

end OMA.P_oeis_a340880_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a340880_c2.main :=
  ⟨OMA.P_oeis_a340880_c2.parent_main, OMA.P_oeis_a340880_c2.site_main⟩
