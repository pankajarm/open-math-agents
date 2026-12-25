import OMAStatements.S_mo_269680
import Mathlib

namespace OMA_H_O
open OMA.S_mo_269680 Polynomial

theorem cm {R : Type} [CommRing R] (A : PowerSeries R) (S : R[X]) (d : ℕ) (hS : S.natDegree ≤ d) (n : ℕ) :
    PowerSeries.coeff n (A * (S : PowerSeries R)) =
      ∑ j ∈ Finset.range (d + 1), S.coeff j * (if j ≤ n then PowerSeries.coeff (n - j) A else 0) := by
  have e : (S : PowerSeries R) = ∑ j ∈ Finset.range (d + 1), PowerSeries.C (S.coeff j) * PowerSeries.X ^ j := by
    ext k
    simp only [Polynomial.coeff_coe, map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with h
    · rfl
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  conv_lhs => rw [e]
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_left_comm, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow']

noncomputable def g {R : Type} [CommRing R] (d : ℕ) (c : R) (q f : ℕ → R) (k : ℕ) : R :=
  if h : k < d then f (d - k) else -(c * ∑ j : Fin d, q j * g d c q f (k - d + j))
termination_by k
decreasing_by have := j.2; omega

theorem ex {R : Type} [CommRing R] (F : PowerSeries R) (P Q : R[X]) (h : Rat F P Q) :
    ∃ b : ℤ → R, Extends Q F b := by
  obtain ⟨c, hc⟩ := h.unit.exists_right_inv
  let f : ℕ → R := fun n => PowerSeries.coeff n F
  let G := g Q.natDegree c Q.coeff f
  have hb : ∀ n : ℤ, n ≤ Q.natDegree →
      (if 1 ≤ n then f n.toNat else G (Q.natDegree - n).toNat) = G (Q.natDegree - n).toNat := by
    intro n hn
    split_ifs with h1
    · change _ = g _ _ _ _ _
      rw [g, dif_pos (by omega)]
      congr 1
      omega
    · rfl
  refine ⟨fun n => if 1 ≤ n then f n.toNat else G (Q.natDegree - n).toNat, ?_, ?_⟩
  · intro n hn
    have : (1 : ℤ) ≤ n := by exact_mod_cast hn
    simp [f, hn]
  · intro n
    by_cases hn : n ≤ Q.natDegree
    · have e : ∀ j ∈ Finset.range (Q.natDegree + 1), Q.coeff j *
          (if 1 ≤ n - (j : ℤ) then f (n - (j : ℤ)).toNat else G (Q.natDegree - (n - (j : ℤ))).toNat) =
          Q.coeff j * G ((Q.natDegree - n).toNat + j) := by
        intro j _
        rw [hb _ (by omega)]
        congr 2
        omega
      refine (Finset.sum_congr rfl e).trans ?_
      rw [Finset.sum_range_succ]
      have e2 : G ((Q.natDegree - n).toNat + Q.natDegree) =
          -(c * ∑ j : Fin Q.natDegree, Q.coeff j * G ((Q.natDegree - n).toNat + j)) := by
        change g _ _ _ _ _ = _
        rw [g, dif_neg (by omega), Nat.add_sub_cancel]
      rw [e2, ← Fin.sum_univ_eq_sum_range (fun j => Q.coeff j * G ((Q.natDegree - n).toNat + j))]
      have hc' : Q.coeff Q.natDegree * c = 1 := hc
      linear_combination (-(∑ j : Fin Q.natDegree, Q.coeff j * G ((Q.natDegree - n).toNat + j))) * hc'
    · have k := cm F Q _ le_rfl n.toNat
      rw [h.eq, Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt (by have := h.deg; omega)] at k
      refine Eq.trans (Finset.sum_congr rfl fun j hj => ?_) k.symm
      have := Finset.mem_range.1 hj
      beta_reduce
      rw [if_pos (by omega), if_pos (by omega)]
      change _ * PowerSeries.coeff _ F = _
      congr 3
      omega

theorem un {R : Type} [CommRing R] (F : PowerSeries R) (Q : R[X]) (hu : IsUnit Q.leadingCoeff) (b b' : ℤ → R)
    (h : Extends Q F b) (h' : Extends Q F b') : b = b' := by
  have k : ∀ m : ℕ, ∀ n : ℤ, 1 - (m : ℤ) ≤ n → b n = b' n := by
    intro m
    induction m with
    | zero =>
      intro n hn
      obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n by omega)
      rw [h.1 a (by omega), h'.1 a (by omega)]
    | succ m ih =>
      intro n hn
      have h1 := h.2 (n + Q.natDegree)
      have h2 := h'.2 (n + Q.natDegree)
      rw [Finset.sum_range_succ, add_sub_cancel_right] at h1 h2
      have e : ∑ j ∈ Finset.range Q.natDegree, Q.coeff j * b (n + Q.natDegree - j) =
          ∑ j ∈ Finset.range Q.natDegree, Q.coeff j * b' (n + Q.natDegree - j) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have := Finset.mem_range.1 hj
        rw [ih _ (by push_cast at hn; omega)]
      rw [e] at h1
      exact hu.mul_left_cancel (add_left_cancel (h1.trans h2.symm))
  funext n
  exact k (1 - n).toNat n (by omega)

theorem inf {R : Type} [CommRing R] (F : PowerSeries R) (P Q : R[X]) (h : Rat F P Q) (b : ℤ → R)
    (hb : Extends Q F b) : P.coeff Q.natDegree = -(b 0) * Q.leadingCoeff := by
  have k := cm F Q _ le_rfl Q.natDegree
  have z : PowerSeries.coeff 0 F = 0 := by simpa using h.zero
  have r := hb.2 Q.natDegree
  rw [h.eq, Polynomial.coeff_coe, Finset.sum_range_succ, Nat.sub_self, z, if_pos le_rfl, mul_zero, add_zero] at k
  rw [Finset.sum_range_succ, sub_self] at r
  have e : ∑ j ∈ Finset.range Q.natDegree, Q.coeff j * b (Q.natDegree - j) = P.coeff Q.natDegree := by
    rw [k]
    refine Finset.sum_congr rfl fun j hj => ?_
    have := Finset.mem_range.1 hj
    rw [if_pos this.le, ← hb.1 _ (by omega), Nat.cast_sub this.le]
  rw [e] at r
  change _ = _ * Q.coeff Q.natDegree
  linear_combination r

theorem rfd {R : Type} [CommRing R] (Q : R[X]) : (Q.reflect Q.natDegree).natDegree ≤ Q.natDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [Polynomial.coeff_reflect, Polynomial.revAt_eq_self_of_lt hn]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt hn

theorem recip {R : Type} [CommRing R] (F : PowerSeries R) (P Q : R[X]) (h : Rat F P Q) (b : ℤ → R)
    (hb : Extends Q F b) : (PowerSeries.mk (fun m : ℕ => b (-(m : ℤ)))) * (Q.reflect Q.natDegree : PowerSeries R)
            = -(P.reflect Q.natDegree : PowerSeries R) := by
  have z : PowerSeries.coeff 0 F = 0 := by simpa using h.zero
  ext n
  rw [cm _ _ _ (rfd Q), map_neg, Polynomial.coeff_coe, Polynomial.coeff_reflect, ← Finset.sum_range_reflect]
  have r := hb.2 (Q.natDegree - n)
  have e : ∀ l ∈ Finset.range (Q.natDegree + 1), (Q.reflect Q.natDegree).coeff (Q.natDegree + 1 - 1 - l) *
      (if Q.natDegree + 1 - 1 - l ≤ n then PowerSeries.coeff (n - (Q.natDegree + 1 - 1 - l))
        (PowerSeries.mk (fun m : ℕ => b (-(m : ℤ)))) else 0) =
      Q.coeff l * (if Q.natDegree ≤ n + l then b (Q.natDegree - n - l) else 0) := by
    intro l hl
    have := Finset.mem_range.1 hl
    rw [Polynomial.coeff_reflect, Polynomial.revAt_le (by omega), PowerSeries.coeff_mk]
    congr 1
    · congr 1; omega
    · by_cases h1 : Q.natDegree ≤ n + l
      · rw [if_pos h1, if_pos (by omega)]; congr 1; omega
      · rw [if_neg h1, if_neg (by omega)]
  rw [Finset.sum_congr rfl e]
  by_cases hn : n ≤ Q.natDegree
  · rw [Polynomial.revAt_le hn, ← Polynomial.coeff_coe, ← h.eq, cm F Q _ le_rfl, eq_neg_iff_add_eq_zero,
      ← Finset.sum_add_distrib]
    refine Eq.trans ?_ r
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [← mul_add]
    congr 1
    by_cases h1 : Q.natDegree ≤ n + l
    · rw [if_pos h1]
      split_ifs with h2
      · rw [show Q.natDegree - n - l = 0 by omega, z, add_zero]
      · rw [add_zero]
    · rw [if_neg h1, if_pos (by omega), ← hb.1 _ (by omega), zero_add]
      congr 1; omega
  · rw [Polynomial.revAt_eq_self_of_lt (by omega),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by have := h.deg; omega), neg_zero, ← r]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [if_pos (by omega)]

theorem lc {R : Type} [CommRing R] (s : Finset ℕ) (u : ℕ → Rˣ) (N : ℕ → ℕ) (hN : ∀ i ∈ s, 1 ≤ N i) :
    (∏ i ∈ s, (1 - C (u i : R) * X ^ (N i))).coeff 0 = 1 ∧
        IsUnit (∏ i ∈ s, (1 - C (u i : R) * X ^ (N i))).leadingCoeff := by
  classical
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact ⟨Subsingleton.elim _ _, isUnit_of_subsingleton _⟩
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => hN i (Finset.mem_insert_of_mem hi)
    have hp := hN a (Finset.mem_insert_self _ _)
    have h3 : (1 - C (u a : R) * X ^ (N a)).leadingCoeff = -(u a : R) := by
      rw [Polynomial.leadingCoeff_sub_of_degree_lt', Polynomial.leadingCoeff_C_mul_X_pow]
      rw [Polynomial.degree_C_mul_X_pow _ (u a).ne_zero, Polynomial.degree_one]
      exact_mod_cast hp
    have h4 : IsUnit (1 - C (u a : R) * X ^ (N a)).leadingCoeff := by rw [h3]; exact (u a).isUnit.neg
    rw [Finset.prod_insert ha]
    refine ⟨?_, ?_⟩
    · rw [Polynomial.mul_coeff_zero, h1]
      simp [Polynomial.coeff_X_pow, show 0 ≠ N a by omega]
    · rw [Polynomial.leadingCoeff_mul' (h4.mul h2).ne_zero]
      exact h4.mul h2

end OMA_H_O

open OMA.S_mo_269680 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_269680.main := by
  intro R _
  refine ⟨fun F P Q h => ⟨?_, fun b hb => ⟨OMA_H_O.inf F P Q h b hb, OMA_H_O.recip F P Q h b hb, ?_⟩⟩, ?_,
    OMA_H_O.lc⟩
  · obtain ⟨b, hb⟩ := OMA_H_O.ex F P Q h
    exact ⟨b, hb, fun b' hb' => OMA_H_O.un F Q h.unit _ _ hb' hb⟩
  · have r := OMA_H_O.recip F P Q h b hb
    have z : PowerSeries.coeff 0 F = 0 := by simpa using h.zero
    have hU : IsUnit (Q.reflect Q.natDegree : PowerSeries R) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        Polynomial.coeff_coe, Polynomial.coeff_reflect, Polynomial.revAt_le (Nat.zero_le _), Nat.sub_zero]
      exact h.unit
    constructor
    · intro hF
      have e : F = -(PowerSeries.mk (fun m : ℕ => b (-(m : ℤ)))) := by
        apply hU.mul_right_cancel
        rw [hF, neg_mul, r, neg_neg]
      have e' : ∀ n : ℕ, PowerSeries.coeff n F = -b (-(n : ℤ)) := by
        intro n
        have := congrArg (PowerSeries.coeff n) e
        rwa [map_neg, PowerSeries.coeff_mk] at this
      refine ⟨?_, fun n hn => ?_⟩
      · have := e' 0
        rw [z] at this
        simpa using this.symm
      · rw [hb.1 n hn, e', neg_neg]
    · rintro ⟨h0, h1⟩
      have e : F = -(PowerSeries.mk (fun m : ℕ => b (-(m : ℤ)))) := by
        ext n
        rw [map_neg, PowerSeries.coeff_mk]
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · rw [z]; simp [h0]
        · rw [h1 n hn, neg_neg, hb.1 n hn]
      rw [e, neg_mul, r, neg_neg]
  · intro F P Q P' Q' h h'
    have e : P * Q' = P' * Q := by
      apply Polynomial.coe_injective R
      rw [Polynomial.coe_mul, Polynomial.coe_mul, ← h.eq, ← h'.eq]
      ring
    have k := congrArg (fun p => p.coeff (Q.natDegree + Q'.natDegree)) e
    rw [Polynomial.coeff_mul_add_eq_of_natDegree_le h.deg le_rfl, Nat.add_comm,
      Polynomial.coeff_mul_add_eq_of_natDegree_le h'.deg le_rfl] at k
    exact k
