import OMAStatements.S_mo_209079_c2
import Mathlib

namespace Noether209079

open MvPolynomial OMA.S_mo_209079_c2

variable {K : Type} [Field K] {d : ℕ}

/-- A product of distinct variables dividing a power divides the base. -/
lemma prod_dvd (S : Finset (Fin d)) (h : MvPolynomial (Fin d) K) (N : ℕ)
    (hd : (∏ i ∈ S, X i) ∣ h ^ N) : (∏ i ∈ S, X i) ∣ h := by
  classical
  induction S using Finset.induction_on generalizing h with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha] at hd ⊢
    have h1 : (X a : MvPolynomial (Fin d) K) ∣ h := X_prime.dvd_of_dvd_pow (dvd_trans (dvd_mul_right _ _) hd)
    obtain ⟨q, rfl⟩ := ih h (dvd_trans (dvd_mul_left _ _) hd)
    rcases (X_prime (R := K) (i := a)).dvd_or_dvd h1 with h2 | h2
    · exfalso
      obtain ⟨j, hj, hj'⟩ := (X_prime (R := K) (i := a)).dvd_finsetProd_iff _ |>.1 h2
      rw [X_dvd_X] at hj'
      exact ha (hj' ▸ hj)
    · obtain ⟨q', rfl⟩ := h2
      exact ⟨q', by ring⟩

theorem radical (d : ℕ) : (Ideal.span {∏ i : Fin d, (X i : MvPolynomial (Fin d) K)}).IsRadical := by
  intro g ⟨N, hN⟩
  rw [Ideal.mem_span_singleton] at hN ⊢
  exact prod_dvd _ g N hN

theorem index (d m : ℕ) (hm : 1 ≤ m) (hmd : m ≤ d) :
    nilpotencyIndex (Ideal.span {∏ i : Fin d, (X i : MvPolynomial (Fin d) K)} ⊔
        Ideal.span (Set.range fun j : Fin (m - 1) =>
          (X ⟨j.val + 1, by omega⟩ - X ⟨0, by omega⟩ : MvPolynomial (Fin d) K))) = m := by
  classical
  generalize hJ : Ideal.span {∏ i : Fin d, (X i : MvPolynomial (Fin d) K)} ⊔
        Ideal.span (Set.range fun j : Fin (m - 1) =>
          (X ⟨j.val + 1, by omega⟩ - X ⟨0, by omega⟩ : MvPolynomial (Fin d) K)) = J
  let i0 : Fin d := ⟨0, by omega⟩
  let σ : MvPolynomial (Fin d) K →+* MvPolynomial (Fin d) K :=
    (aeval (R := K) fun i : Fin d => if i.val < m then X i0 else X i).toRingHom
  have hσX : ∀ i, σ (X i) = if i.val < m then X i0 else X i := fun i => aeval_X _ i
  have hmk : (Ideal.Quotient.mk J).comp σ = Ideal.Quotient.mk J := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, σ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    · intro i
      simp only [RingHom.comp_apply, hσX]
      split_ifs with h
      · rw [Ideal.Quotient.eq]
        by_cases h0 : i.val = 0
        · have : i0 = i := Fin.ext h0.symm
          rw [this, sub_self]; exact J.zero_mem
        · have : X i - X i0 ∈ J := by
            rw [← hJ]
            apply Ideal.mem_sup_right
            apply Ideal.subset_span
            refine ⟨⟨i.val - 1, by omega⟩, ?_⟩
            have e : (⟨i.val - 1 + 1, by omega⟩ : Fin d) = i := Fin.ext (by simp only; omega)
            simp only [e]
            rfl
          rw [← neg_sub]
          exact J.neg_mem this
      · rfl
  have hback : ∀ g, σ g ∈ J → g ∈ J := by
    intro g hg
    have := congrArg (fun φ => φ g) hmk
    simp only [RingHom.comp_apply] at this
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← this, Ideal.Quotient.eq_zero_iff_mem]
    exact hg
  let T : Finset (Fin d) := Finset.univ.filter fun i => ¬ i.val < m
  let Q : MvPolynomial (Fin d) K := ∏ i ∈ T, X i
  let r : MvPolynomial (Fin d) K := X i0 * Q
  have hM : σ (∏ i : Fin d, X i) = X i0 ^ m * Q := by
    rw [map_prod]
    simp only [hσX]
    rw [Finset.prod_ite, Finset.prod_const, Fin.card_filter_val_lt, min_eq_right hmd]
  have hσQ : σ Q = Q := by
    simp only [Q, map_prod]
    apply Finset.prod_congr rfl
    intro i hi
    simp only [T, Finset.mem_filter] at hi
    rw [hσX, if_neg hi.2]
  have hσr : σ r = r := by
    simp only [r, map_mul, hσQ, hσX]
    rw [if_pos (show i0.val < m from hm)]
  have hMJ : X i0 ^ m * Q ∈ J := by
    rw [← hM]
    have h2 : (∏ i : Fin d, (X i : MvPolynomial (Fin d) K)) ∈ J :=
      hJ ▸ Ideal.mem_sup_left (Ideal.subset_span rfl)
    have h3 : σ (∏ i : Fin d, X i) - ∏ i : Fin d, X i ∈ J := by
      rw [← Ideal.Quotient.eq]
      exact congrArg (fun φ => φ (∏ i : Fin d, X i)) hmk
    have := J.add_mem h3 h2
    rwa [sub_add_cancel] at this
  -- elements of J become multiples of the monomial
  have hJle : J ≤ Ideal.comap σ (Ideal.span {X i0 ^ m * Q}) := by
    rw [← hJ, sup_le_iff]
    constructor
    · rw [Ideal.span_le]
      rintro _ rfl
      simp only [SetLike.mem_coe, Ideal.mem_comap, hM]
      exact Ideal.subset_span rfl
    · rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      simp only [SetLike.mem_coe, Ideal.mem_comap, map_sub, hσX]
      rw [if_pos (by omega : j.val + 1 < m), if_pos (show i0.val < m from hm), sub_self]
      exact Ideal.zero_mem _
  have hT0 : i0 ∉ T := by simp [T, i0]; omega
  have hrprod : r = ∏ i ∈ insert i0 T, X i := by rw [Finset.prod_insert hT0]
  have hrad : J.radical ≤ Ideal.comap σ (Ideal.span {r}) := by
    rintro g ⟨N, hN⟩
    have h1 := hJle hN
    simp only [Ideal.mem_comap, map_pow, Ideal.mem_span_singleton] at h1 ⊢
    have h2 : r ∣ σ g ^ N := by
      refine dvd_trans ?_ h1
      obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [hk, pow_succ]
      exact ⟨X i0 ^ k, by simp only [r]; ring⟩
    rw [hrprod] at h2 ⊢
    exact prod_dvd _ _ N h2
  have hrJ : ∀ e, m ≤ e → r ^ e ∈ J := by
    intro e he
    apply hback
    rw [map_pow, hσr]
    have : r ^ e = (X i0 ^ m * Q) * (X i0 ^ (e - m) * Q ^ (e - 1)) := by
      have e1 : (X i0 : MvPolynomial (Fin d) K) ^ e = X i0 ^ m * X i0 ^ (e - m) := by rw [← pow_add]; congr 1; omega
      have e2 : Q ^ e = Q * Q ^ (e - 1) := by rw [← pow_succ']; congr 1; omega
      simp only [r]
      rw [mul_pow, e1, e2]
      ring
    rw [this]
    exact J.mul_mem_right _ hMJ
  have hmem : m ∈ {e : ℕ | J.radical ^ e ≤ J} := by
    show J.radical ^ m ≤ J
    intro g hg
    have h1 := (Ideal.pow_right_mono hrad m).trans (Ideal.le_comap_pow σ m) hg
    rw [Ideal.mem_comap, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h1
    apply hback
    obtain ⟨c, hc⟩ := h1
    rw [hc]
    exact J.mul_mem_right _ (hrJ m le_rfl)
  have hnot : r ^ (m - 1) ∉ J := by
    intro h
    have h1 := hJle h
    rw [Ideal.mem_comap, map_pow, hσr, Ideal.mem_span_singleton] at h1
    have h2 : X i0 ^ (m - 1) * (X i0 * Q) ∣ X i0 ^ (m - 1) * Q ^ (m - 1) := by
      have e1 : X i0 ^ m * Q = X i0 ^ (m - 1) * (X i0 * Q) := by
        rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hm]
      have e2 : r ^ (m - 1) = X i0 ^ (m - 1) * Q ^ (m - 1) := by simp only [r]; rw [mul_pow]
      rwa [e1, e2] at h1
    have h3 := (mul_dvd_mul_iff_left (pow_ne_zero _ (X_prime (R := K) (i := i0)).ne_zero)).1 h2
    have h4 : (X i0 : MvPolynomial (Fin d) K) ∣ Q :=
      X_prime.dvd_of_dvd_pow (dvd_trans (dvd_mul_right _ _) h3)
    obtain ⟨j, hj, hj'⟩ := (X_prime (R := K) (i := i0)).dvd_finsetProd_iff _ |>.1 h4
    rw [X_dvd_X] at hj'
    exact hT0 (hj' ▸ hj)
  have hrrad : r ∈ J.radical := ⟨m, hrJ m le_rfl⟩
  apply le_antisymm (Nat.sInf_le hmem)
  apply le_csInf ⟨m, hmem⟩
  intro e he
  by_contra hlt
  push Not at hlt
  apply hnot
  have h1 : r ^ e ∈ J := he (Ideal.pow_mem_pow hrrad e)
  have : r ^ (m - 1) = r ^ e * r ^ (m - 1 - e) := by rw [← pow_add]; congr 1; omega
  rw [this]
  exact J.mul_mem_right _ h1

end Noether209079

theorem OMA.solution : type_of% @OMA.S_mo_209079_c2.main := by
  intro K _ d m hm hmd
  refine ⟨?_, ?_, Noether209079.radical d, Noether209079.index d m hm hmd⟩
  · have := MvPolynomial.IsHomogeneous.prod (R := K) (Finset.univ : Finset (Fin d))
      (fun i => MvPolynomial.X i) (fun _ => 1) (fun i _ => MvPolynomial.isHomogeneous_X K i)
    simpa using this
  · intro j
    exact (MvPolynomial.isHomogeneous_X K _).sub (MvPolynomial.isHomogeneous_X K _)
