import OMAStatements.S_mo_489023
import Mathlib

open Polynomial

private lemma comp_neg_X_invol (r : ℂ[X]) : (r.comp (-X)).comp (-X) = r := by
  rw [Polynomial.comp_assoc]
  simp

private lemma comp_neg_X_ne_zero {r : ℂ[X]} (hr : r ≠ 0) : r.comp (-X) ≠ 0 := by
  intro h
  apply hr
  have := congrArg (fun f : ℂ[X] => f.comp (-X)) h
  simpa [comp_neg_X_invol] using this

private lemma rootMultiplicity_comp_neg_X (r : ℂ[X]) (a : ℂ) :
    (r.comp (-X)).rootMultiplicity a = r.rootMultiplicity (-a) := by
  by_cases hr : r = 0
  · subst hr; simp
  have hr' : r.comp (-X) ≠ 0 := comp_neg_X_ne_zero hr
  have hdvd : ∀ k : ℕ, (X - C a) ^ k ∣ r.comp (-X) ↔ (X - C (-a)) ^ k ∣ r := by
    intro k
    constructor
    · rintro ⟨g, hg⟩
      have h1 := congrArg (fun f : ℂ[X] => f.comp (-X)) hg
      rw [comp_neg_X_invol, Polynomial.mul_comp, Polynomial.pow_comp] at h1
      have hlin : (X - C a).comp (-X) = -(X - C (-a)) := by
        simp [sub_eq_add_neg, add_comm]
      rw [hlin, neg_pow] at h1
      exact ⟨(-1) ^ k * g.comp (-X), by rw [h1]; ring⟩
    · rintro ⟨g, hg⟩
      have h1 := congrArg (fun f : ℂ[X] => f.comp (-X)) hg
      rw [Polynomial.mul_comp, Polynomial.pow_comp] at h1
      have hlin : (X - C (-a)).comp (-X) = -(X - C a) := by
        simp [sub_eq_add_neg, add_comm]
      rw [hlin, neg_pow] at h1
      exact ⟨(-1) ^ k * g.comp (-X), by rw [h1]; ring⟩
  refine le_antisymm ?_ ?_
  · rw [Polynomial.le_rootMultiplicity_iff hr]
    exact (hdvd _).mp (Polynomial.pow_rootMultiplicity_dvd (r.comp (-X)) a)
  · rw [Polynomial.le_rootMultiplicity_iff hr']
    exact (hdvd _).mpr (Polynomial.pow_rootMultiplicity_dvd r (-a))

theorem OMA.solution : type_of% @OMA.S_mo_489023.main := by
  intro p q hp hq
  have hp' : p.comp (-X) ≠ 0 := comp_neg_X_ne_zero hp
  have hq' : q.comp (-X) ≠ 0 := comp_neg_X_ne_zero hq
  have hA0 : p.comp (-X) * q ≠ 0 := mul_ne_zero hp' hq
  have hB0 : p * q.comp (-X) ≠ 0 := mul_ne_zero hp hq'
  constructor
  · intro hdiv
    have hroots : (p.comp (-X) * q).roots = (p * q.comp (-X)).roots := by
      ext a
      rw [Polynomial.count_roots, Polynomial.count_roots,
        Polynomial.rootMultiplicity_mul hA0, Polynomial.rootMultiplicity_mul hB0,
        rootMultiplicity_comp_neg_X, rootMultiplicity_comp_neg_X]
      have ha := hdiv a
      omega
    have hsplitA : (p.comp (-X) * q).Splits := IsAlgClosed.splits _
    have hsplitB : (p * q.comp (-X)).Splits := IsAlgClosed.splits _
    have hfacA : C (p.comp (-X) * q).leadingCoeff *
        ((p.comp (-X) * q).roots.map fun a => X - C a).prod = p.comp (-X) * q :=
      Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hsplitA.natDegree_eq_card_roots.symm
    have hfacB : C (p * q.comp (-X)).leadingCoeff *
        ((p * q.comp (-X)).roots.map fun a => X - C a).prod = p * q.comp (-X) :=
      Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hsplitB.natDegree_eq_card_roots.symm
    let c : ℂ := (p.comp (-X) * q).leadingCoeff / (p * q.comp (-X)).leadingCoeff
    have hlcB : (p * q.comp (-X)).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hB0
    have hmul : p.comp (-X) * q = C c * (p * q.comp (-X)) := by
      rw [← hfacA, ← hfacB, hroots, ← mul_assoc, ← map_mul]
      congr 2
      exact (div_mul_cancel₀ _ hlcB).symm
    have hcomp := congrArg (fun f : ℂ[X] => f.comp (-X)) hmul
    simp only [Polynomial.mul_comp, comp_neg_X_invol, Polynomial.C_comp] at hcomp
    rw [hmul, ← mul_assoc, ← map_mul] at hcomp
    have hc2_poly : C (c * c - 1) * (p * q.comp (-X)) = 0 := by
      rw [map_sub, map_one, sub_mul, one_mul, sub_eq_zero]
      exact hcomp.symm
    have hc2 : c * c = 1 := by
      rcases mul_eq_zero.mp hc2_poly with h | h
      · exact sub_eq_zero.mp (Polynomial.C_eq_zero.mp h)
      · exact absurd h hB0
    have hc1 : c = 1 ∨ c = -1 := by
      have : (c - 1) * (c + 1) = 0 := by linear_combination hc2
      rcases mul_eq_zero.mp this with h | h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h)
    rcases hc1 with hc | hc
    · left; rw [hc] at hmul; simpa using hmul
    · right; rw [hc] at hmul; simpa using hmul
  · intro hEO a
    have hrm_eq : (p.comp (-X) * q).rootMultiplicity a = (p * q.comp (-X)).rootMultiplicity a := by
      rcases hEO with h | h
      · rw [h]
      · rw [h]
        have hneg : -(p * q.comp (-X)) = C (-1 : ℂ) * (p * q.comp (-X)) := by simp
        rw [hneg, Polynomial.rootMultiplicity_mul (mul_ne_zero (by simp) hB0),
          Polynomial.rootMultiplicity_C, zero_add]
    rw [Polynomial.rootMultiplicity_mul hA0, Polynomial.rootMultiplicity_mul hB0,
      rootMultiplicity_comp_neg_X, rootMultiplicity_comp_neg_X] at hrm_eq
    omega
