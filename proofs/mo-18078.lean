import OMAStatements.S_mo_18078
import Mathlib

namespace OMA_H_S
open MvPolynomial

theorem pc (p : MvPolynomial (Fin 2) ℂ) : pderiv 1 (pderiv 0 p) = pderiv 0 (pderiv 1 p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    fin_cases i <;> simp [pderiv_mul, pderiv_X_self, pderiv_X_of_ne, hp] <;> ring

theorem hom (n : ℕ) (p : MvPolynomial (Fin 2) ℂ) (hp : p.IsHomogeneous n) (i j : Fin 2) :
    (X j * pderiv i p).IsHomogeneous n := by
  cases n with
  | zero =>
    have : p = C (coeff 0 p) := totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hp.totalDegree_le)
    rw [this, pderiv_C, mul_zero]
    exact isHomogeneous_zero _ _ _
  | succ n =>
    have := (isHomogeneous_X ℂ j).mul (hp.pderiv (i := i))
    rwa [Nat.add_sub_cancel, Nat.add_comm] at this

theorem pd (i : Fin 2) (q : MvPolynomial (Fin 2) ℂ) :
    pderiv i q = ∑ d ∈ q.support, monomial (d - Finsupp.single i 1) (coeff d q * (d i : ℂ)) := by
  conv_lhs => rw [q.as_sum]
  rw [map_sum]
  exact Finset.sum_congr rfl fun d _ => pderiv_monomial

end OMA_H_S

open MvPolynomial OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_18078.main := by
  intro e f h E he hf hh hE
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    refine ⟨?_, ?_, ?_⟩ <;>
    · simp only [he, hf, hh, smul_eq_C_mul, map_neg, map_ofNat, map_sub, map_add, pderiv_mul,
        pderiv_X_self, pderiv_X_of_ne (show (0:Fin 2) ≠ 1 by decide),
        pderiv_X_of_ne (show (1:Fin 2) ≠ 0 by decide), pc]
      ring
  · intro p
    refine ⟨?_, ?_, ?_⟩ <;>
    · simp only [he, hf, hh, hE, map_sub, map_add, pderiv_mul,
        pderiv_X_self, pderiv_X_of_ne (show (0:Fin 2) ≠ 1 by decide),
        pderiv_X_of_ne (show (1:Fin 2) ≠ 0 by decide), pc]
      ring
  · intro p
    simp only [he, hf, hh, hE, smul_eq_C_mul, map_ofNat, map_sub, map_add, pderiv_mul,
        pderiv_X_self, pderiv_X_of_ne (show (0:Fin 2) ≠ 1 by decide),
        pderiv_X_of_ne (show (1:Fin 2) ≠ 0 by decide), pc]
    ring
  · intro n p hp
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := hp.sum_X_mul_pderiv
      rw [Fin.sum_univ_two] at this
      rw [hE, this, Nat.cast_smul_eq_nsmul]
    · rw [he]; exact hom n p hp _ _
    · rw [hf]; exact hom n p hp _ _
    · rw [hh]; exact (hom n p hp _ _).sub (hom n p hp _ _)
  · intro m n hmn
    have : m * (m + 2) = n * (n + 2) := by exact_mod_cast hmn
    rcases lt_trichotomy m n with h | h | h
    · nlinarith
    · exact h
    · nlinarith
  · intro n W hW hne hWe hWf
    classical
    have hdeg : ∀ q ∈ W, ∀ d ∈ q.support, d 0 + d 1 = n := by
      intro q hq d hd
      have := (mem_homogeneousSubmodule n q).1 (hW hq) (mem_support_iff.1 hd)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at this
      simpa using this
    let P : ℕ → Prop := fun k => ∃ q ∈ W, q ≠ 0 ∧ ∀ d ∈ q.support, k ≤ d 0
    have P0 : P 0 := by
      obtain ⟨q, hq, hq0⟩ := (Submodule.ne_bot_iff W).1 hne
      exact ⟨q, hq, hq0, fun _ _ => Nat.zero_le _⟩
    have hk := Nat.findGreatest_spec (P := P) (Nat.zero_le n) P0
    obtain ⟨q, hq, hq0, hlow⟩ := hk
    have eq0 : e q = 0 := by
      by_contra hc
      have h1 : P (Nat.findGreatest P n + 1) := by
        refine ⟨e q, hWe q hq, hc, fun d hd => ?_⟩
        rw [he, pd, Finset.mul_sum] at hd
        obtain ⟨d', hd', hm⟩ := Finset.mem_biUnion.1 (support_sum hd)
        rw [X, monomial_mul, one_mul, support_monomial] at hm
        split_ifs at hm
        · simp at hm
        · rw [Finset.mem_singleton] at hm
          have := hlow d' hd'
          rw [hm]
          simp
          omega
      obtain ⟨d, hd⟩ := support_nonempty.2 hc
      have h2 : Nat.findGreatest P n + 1 ≤ n := by
        obtain ⟨d, hd⟩ := support_nonempty.2 hc
        obtain ⟨q', hq', _, hl⟩ := h1
        obtain ⟨d2, hd2⟩ := support_nonempty.2 ‹q' ≠ 0›
        have := hl d2 hd2
        have := hdeg q' hq' d2 hd2
        omega
      exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) h2 h1
    have dz : pderiv 1 q = 0 := by
      rw [he] at eq0
      exact (mul_eq_zero.1 eq0).resolve_left (X_ne_zero _)
    have d1 : ∀ d ∈ q.support, d 1 = 0 := by
      intro d hd
      by_contra hc
      have := congrArg (coeff (d - Finsupp.single 1 1)) dz
      rw [pd, coeff_sum, coeff_zero, Finset.sum_eq_single d] at this
      · rw [coeff_monomial, if_pos rfl] at this
        exact mul_ne_zero (mem_support_iff.1 hd) (Nat.cast_ne_zero.2 hc) this
      · intro d' _ hne'
        rw [coeff_monomial]
        split_ifs with h1
        · by_cases h2 : d' 1 = 0
          · simp [h2]
          · exfalso
            apply hne'
            ext i
            have := DFunLike.congr_fun h1 i
            fin_cases i <;> simp at this ⊢ <;> omega
        · rfl
      · exact fun x => absurd hd x
    have sup : q.support = {Finsupp.single 0 n} := by
      have : ∀ d ∈ q.support, d = Finsupp.single 0 n := by
        intro d hd
        have h1 := d1 d hd
        have h2 := hdeg q hq d hd
        ext i
        fin_cases i <;> simp <;> omega
      obtain ⟨d, hd⟩ := support_nonempty.2 hq0
      exact Finset.eq_singleton_iff_unique_mem.2 ⟨this d hd ▸ hd, this⟩
    have top : (X 0 ^ n : MvPolynomial (Fin 2) ℂ) ∈ W := by
      have hc : coeff (Finsupp.single 0 n) q ≠ 0 := mem_support_iff.1 (by rw [sup]; simp)
      have : q = coeff (Finsupp.single 0 n) q • X 0 ^ n := by
        conv_lhs => rw [q.as_sum, sup, Finset.sum_singleton]
        rw [X_pow_eq_monomial, smul_monomial, smul_eq_mul, mul_one]
      have h2 := W.smul_mem (coeff (Finsupp.single 0 n) q)⁻¹ hq
      conv at h2 => arg 2; arg 2; rw [this]
      rwa [inv_smul_smul₀ hc] at h2
    have all : ∀ k, k ≤ n → (X 0 ^ (n - k) * X 1 ^ k : MvPolynomial (Fin 2) ℂ) ∈ W := by
      intro k
      induction k with
      | zero => intro _; simpa using top
      | succ k ih =>
        intro hk
        have h1 := hWf _ (ih (by omega))
        have h2 : f (X 0 ^ (n - k) * X 1 ^ k) =
            ((n - k : ℕ) : ℂ) • (X 0 ^ (n - (k+1)) * X 1 ^ (k+1)) := by
          rw [hf, pderiv_mul, pderiv_pow, pderiv_pow, pderiv_X_self,
            pderiv_X_of_ne (show (1:Fin 2) ≠ 0 by decide), smul_eq_C_mul, map_natCast,
            show n - k - 1 = n - (k+1) by omega, pow_succ]
          ring
        rw [h2] at h1
        have h3 := W.smul_mem (((n - k : ℕ) : ℂ))⁻¹ h1
        rwa [inv_smul_smul₀ (Nat.cast_ne_zero.2 (by omega))] at h3
    refine le_antisymm hW fun p hp => ?_
    rw [p.as_sum]
    refine W.sum_mem fun d hd => ?_
    have hd' : d 0 + d 1 = n := by
      have := (mem_homogeneousSubmodule n p).1 hp (mem_support_iff.1 hd)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at this
      simpa using this
    have : monomial d (coeff d p) = coeff d p • (X 0 ^ (n - d 1) * X 1 ^ (d 1)) := by
      rw [monomial_eq, smul_eq_C_mul, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two,
        show n - d 1 = d 0 by omega]
    rw [this]
    exact W.smul_mem _ (all _ (by omega))
