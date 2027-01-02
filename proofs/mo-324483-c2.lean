import OMAStatements.S_mo_324483_c2
import Mathlib

namespace P324483
open OMA.S_mo_324483_c2 MvPolynomial

theorem pseudo {A : Type} [CommRing A] (g h : A) (P : Polynomial A) :
    ∃ (N : ℕ) (r : A), Polynomial.C g * Polynomial.X + Polynomial.C h ∣ Polynomial.C (g ^ N) * P - Polynomial.C r := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨N, r, a, ha⟩ := hp
    obtain ⟨M, s, b, hb⟩ := hq
    refine ⟨N + M, g ^ M * r + g ^ N * s, Polynomial.C (g ^ M) * a + Polynomial.C (g ^ N) * b, ?_⟩
    rw [pow_add]
    simp only [Polynomial.C_mul, Polynomial.C_add]
    linear_combination Polynomial.C (g ^ M) * ha + Polynomial.C (g ^ N) * hb
  | monomial n a =>
    refine ⟨n, a * (-h) ^ n, ?_⟩
    have h1 : Polynomial.C (g ^ n) * Polynomial.monomial n a - Polynomial.C (a * (-h) ^ n) =
        Polynomial.C a * ((Polynomial.C g * Polynomial.X) ^ n - (Polynomial.C (-h)) ^ n) := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp only [Polynomial.C_mul, Polynomial.C_pow, mul_pow]
      ring
    rw [h1]
    refine Dvd.dvd.mul_left ?_ _
    have := sub_dvd_pow_sub_pow (Polynomial.C g * Polynomial.X) (Polynomial.C (-h)) n
    rwa [Polynomial.C_neg, sub_neg_eq_add, ← Polynomial.C_neg] at this

theorem rational {k : Type} [Field k] {n : ℕ} (F : MvPolynomial (Fin (n + 2)) k) (g h : MvPolynomial (Fin n) k)
    (hF : dehom F = X 0 * rename Fin.succ g + rename Fin.succ h) (hg : g ≠ 0) (hgh : IsRelPrime g h) : IsRational F := by
  let A := MvPolynomial (Fin n) k
  let K := FractionRing A
  have hg' : algebraMap A K g ≠ 0 := by
    rw [Ne, IsFractionRing.to_map_eq_zero_iff]; exact hg
  let c : K := -(algebraMap A K h) / algebraMap A K g
  let e := finSuccEquiv k n
  let q : Polynomial A := Polynomial.C g * Polynomial.X + Polynomial.C h
  let φ : MvPolynomial (Fin (n + 1)) k →ₐ[k] K := ((Polynomial.aeval (R := A) c).restrictScalars k).comp e.toAlgHom
  have er : ∀ p : A, e (rename Fin.succ p) = Polynomial.C p := by
    intro p
    have : (e.toAlgHom.comp (rename Fin.succ)) = (Algebra.ofId A (Polynomial A)).restrictScalars k := by
      ext i : 1
      change e (rename Fin.succ (X i)) = Polynomial.C (X i)
      rw [rename_X]; exact finSuccEquiv_X_succ
    exact congrArg (fun f => f p) this
  have eF : e (dehom F) = q := by
    rw [hF, map_add, map_mul, er, er]
    change finSuccEquiv k n (X 0) * _ + _ = _
    rw [finSuccEquiv_X_zero, mul_comm]
  have hq0 : Polynomial.aeval c q = 0 := by
    simp only [q, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    have : algebraMap A K g * c = -(algebraMap A K h) := by
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ hg']
    rw [this, neg_add_cancel]
  have hker : ∀ p, φ p = 0 ↔ p ∈ Ideal.span {dehom F} := by
    intro p
    rw [Ideal.mem_span_singleton]
    constructor
    · intro hp
      have hp' : Polynomial.aeval c (e p) = 0 := hp
      obtain ⟨N, r, hr⟩ := pseudo g h (e p)
      have hr0 : r = 0 := by
        obtain ⟨s, hs⟩ := hr
        have h1 := congrArg (Polynomial.aeval c) hs
        rw [map_mul, show Polynomial.aeval c (Polynomial.C g * Polynomial.X + Polynomial.C h) = 0 from hq0, zero_mul, map_sub, map_mul,
          hp', mul_zero, zero_sub, neg_eq_zero, Polynomial.aeval_C, IsFractionRing.to_map_eq_zero_iff] at h1
        exact h1
      rw [hr0, map_zero, sub_zero] at hr
      have hprime : Prime q := (Polynomial.irreducible_C_mul_X_add_C hg hgh).prime
      have hdeg : q.natDegree = 1 := Polynomial.natDegree_linear hg
      rcases hprime.dvd_or_dvd hr with h2 | h2
      · exfalso
        have h3 := Polynomial.natDegree_le_of_dvd h2 (by rw [Ne, Polynomial.C_eq_zero]; exact pow_ne_zero _ hg)
        rw [hdeg, Polynomial.natDegree_C] at h3
        omega
      · rw [← eF] at h2
        obtain ⟨s, hs⟩ := h2
        refine ⟨e.symm s, e.injective ?_⟩
        rw [map_mul, e.apply_symm_apply, hs]
    · rintro ⟨s, rfl⟩
      rw [map_mul]
      have : φ (dehom F) = 0 := by
        change Polynomial.aeval c (e (dehom F)) = 0
        rw [eF]; exact hq0
      rw [this, zero_mul]
  let ψ : Chart F →ₐ[k] K := Ideal.Quotient.liftₐ _ φ fun p hp => (hker p).2 hp
  have hψ : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    intro hp
    exact Ideal.Quotient.eq_zero_iff_mem.2 ((hker p).1 hp)
  have dom : IsDomain (Chart F) := hψ.isDomain ψ.toRingHom
  refine ⟨dom, ?_⟩
  letI : Algebra (Chart F) K := ψ.toRingHom.toAlgebra
  haveI : IsScalarTower k (Chart F) K := IsScalarTower.of_algebraMap_eq fun r => (ψ.commutes r).symm
  haveI : FaithfulSMul (Chart F) K := (faithfulSMul_iff_algebraMap_injective _ _).2 hψ
  haveI : IsFractionRing (Chart F) K := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨x, y, -, rfl⟩ := IsFractionRing.div_surjective A z
    have h1 : ∀ p : A, algebraMap (Chart F) K (Ideal.Quotient.mk _ (rename Fin.succ p)) = algebraMap A K p := by
      intro p
      change Polynomial.aeval c (e (rename Fin.succ p)) = _
      rw [er, Polynomial.aeval_C]
    exact ⟨Ideal.Quotient.mk _ (rename Fin.succ x), Ideal.Quotient.mk _ (rename Fin.succ y), by rw [h1, h1]⟩
  exact ⟨(FractionRing.algEquiv (Chart F) K).restrictScalars k⟩

end P324483

open OMA.S_mo_324483_c2 P324483 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_324483_c2.main := by
  refine ⟨fun k _ n F g h => rational F g h, ?_⟩
  intro k _ n d hn hd F
  have e10 : (1 : Fin (n + 2)) ≠ 0 := by simp
  have el0 : Fin.last (n + 1) ≠ 0 := Fin.last_pos.ne'
  have e1l : (1 : Fin (n + 2)) ≠ Fin.last (n + 1) := by
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  have hirr : ∀ m : ℕ, IsRelPrime (X (Fin.last (n + 1)) ^ m : MvPolynomial (Fin (n + 2)) k) (X 1 ^ d) := by
    intro m
    refine IsRelPrime.pow ?_
    have p1 : Irreducible (X (Fin.last (n + 1)) : MvPolynomial (Fin (n + 2)) k) := by
      have := irreducible_mul_X_add (1 : MvPolynomial (Fin (n + 2)) k) 0 (Fin.last (n + 1)) one_ne_zero (by simp) (by simp) isRelPrime_one_left
      rwa [one_mul, add_zero] at this
    rw [p1.isRelPrime_iff_not_dvd]
    intro h
    rw [X_dvd_X] at h
    exact e1l h.symm
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · refine IsHomogeneous.add ?_ ?_
    · have := (isHomogeneous_X k (0 : Fin (n + 2))).mul ((isHomogeneous_X k (Fin.last (n + 1))).pow (d - 1))
      rwa [one_mul, show 1 + (d - 1) = d by omega] at this
    · have := (isHomogeneous_X k (1 : Fin (n + 2))).pow d
      rwa [one_mul] at this
  · have h := irreducible_mul_X_add (X (Fin.last (n + 1)) ^ (d - 1) : MvPolynomial (Fin (n + 2)) k) (X 1 ^ d) 0
      (pow_ne_zero _ (X_ne_zero _)) (fun h => by
        have := vars_pow _ _ h
        rw [vars_X, Finset.mem_singleton] at this
        exact el0 this.symm) (fun h => by
        have := vars_pow _ _ h
        rw [vars_X, Finset.mem_singleton] at this
        exact e10 this.symm) (hirr _)
    rwa [mul_comm] at h
  · simp only [F, map_add, map_mul, map_pow, eval_X, Pi.single_eq_of_ne e10, Pi.single_eq_of_ne el0]
    rw [zero_pow (by omega), zero_pow (by omega), mul_zero, add_zero]
  · intro i
    simp only [F, map_add, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, map_mul, map_pow, eval_X, Pi.single_eq_of_ne e10,
      Pi.single_eq_of_ne el0, nsmul_eq_mul, map_natCast]
    rw [zero_pow (by omega : d - 1 ≠ 0), zero_pow (by omega : d - 1 - 1 ≠ 0)]
    ring
  · have hn' : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨m, rfl⟩ := hn'
    refine rational F 1 (X 0 ^ d) ?_ one_ne_zero isRelPrime_one_left
    have s0 : (Fin.snoc (α := fun _ => MvPolynomial (Fin (m + 1 + 1)) k) X 1 : Fin (m + 1 + 2) → _) 0 = X 0 :=
      Fin.snoc_castSucc (α := fun _ => MvPolynomial (Fin (m + 1 + 1)) k) (1 : MvPolynomial (Fin (m + 1 + 1)) k) X 0
    have s1 : (Fin.snoc (α := fun _ => MvPolynomial (Fin (m + 1 + 1)) k) X 1 : Fin (m + 1 + 2) → _) 1 = X 1 :=
      Fin.snoc_castSucc (α := fun _ => MvPolynomial (Fin (m + 1 + 1)) k) (1 : MvPolynomial (Fin (m + 1 + 1)) k) X 1
    simp only [dehom, F, map_add, map_mul, map_pow, aeval_X, s0, s1, Fin.snoc_last, one_pow, map_one, rename_X]
    rfl
