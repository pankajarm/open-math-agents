import OMAStatements.S_mo_249374
import Mathlib

namespace OMA.S_mo_249374.Sol
open OMA.S_mo_249374

theorem mono (s : Fin 2 →₀ ℕ) (c : ℂ) :
    xx * pstar (MvPolynomial.monomial s c) =
      AddMonoidAlgebra.single (1 + s 0 + s 1, ((s 1 : ℕ) : ℤ)) c := by
  rw [pstar, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, xx, tpow,
    AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_pow, one_pow, mul_one]
  rw [AddMonoidAlgebra.coe_algebraMap, Function.comp_apply]
  simp only [AddMonoidAlgebra.single_mul_single, one_mul, mul_one, Algebra.algebraMap_self,
    RingHom.id_apply]
  congr 1
  ext <;> simp <;> ring


theorem coeff_sgl (p q : ℕ × ℤ) (c : ℂ) :
    (AddMonoidAlgebra.single p c : R).coeff q = if p = q then c else 0 := by
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

theorem inH0 (P : MvPolynomial (Fin 2) ℂ) : xx * pstar P ∈ H0 1 := by
  induction P using MvPolynomial.induction_on' with
  | monomial s c =>
    rw [mono]
    refine ⟨fun i j hj => ?_, fun i j hij => ?_⟩
    · rw [coeff_sgl, if_neg]
      intro h
      have := congrArg Prod.snd h
      simp at this
      omega
    · rw [tpow, AddMonoidAlgebra.single_mul_single, coeff_sgl, if_neg]
      intro h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp at h1 h2
      omega
  | add p q hp hq =>
    obtain ⟨hp1, hp2⟩ := hp
    obtain ⟨hq1, hq2⟩ := hq
    refine ⟨fun i j hj => ?_, fun i j hij => ?_⟩
    · rw [map_add, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp1 i j hj,
        hq1 i j hj, add_zero]
    · rw [map_add, mul_add, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        hp2 i j hij, hq2 i j hij, add_zero]

theorem coeffL (P : MvPolynomial (Fin 2) ℂ) (s : Fin 2 →₀ ℕ) :
    (xx * pstar P).coeff (1 + s 0 + s 1, ((s 1 : ℕ) : ℤ)) = P.coeff s := by
  induction P using MvPolynomial.induction_on' with
  | monomial u c =>
    rw [mono, coeff_sgl, MvPolynomial.coeff_monomial]
    congr 1
    apply propext
    constructor
    · intro h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp at h1 h2
      ext k
      fin_cases k <;> simp <;> omega
    · rintro rfl
      rfl
  | add p q hp hq =>
    rw [map_add, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq,
      MvPolynomial.coeff_add]

theorem sum_sgl (g : R) :
    g = ∑ p ∈ g.coeff.support, AddMonoidAlgebra.single p (g.coeff p) := by
  ext q
  rw [AddMonoidAlgebra.coeff_sum]
  simp only [AddMonoidAlgebra.coeff_single]
  rw [← Finsupp.sum, Finsupp.sum_single]

theorem part5 (P : MvPolynomial (Fin 2) ℂ) : sigma (xx * pstar P) = xx * pstar (rho1 P) := by
  have hx : sigma xx = -xx := by
    rw [xx, sigma, AddMonoidAlgebra.lift_single]
    simp
  have hc : (sigma.comp pstar) = pstar.comp (MvPolynomial.aeval (fun i => -MvPolynomial.X i)) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · simp [pstar, hx]
    · simp only [AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X, map_neg]
      simp only [pstar, MvPolynomial.aeval_X]
      simp [xx, tpow, AddMonoidAlgebra.single_mul_single, sigma, AddMonoidAlgebra.lift_single]
  have := congrArg (fun φ => φ P) hc
  simp only [AlgHom.coe_comp, Function.comp_apply] at this
  rw [map_mul, hx, this, rho1, map_neg]
  ring

end OMA.S_mo_249374.Sol

open OMA.S_mo_249374 OMA.S_mo_249374.Sol in
theorem OMA.solution : type_of% @OMA.S_mo_249374.main := by
  refine ⟨?_, inH0, ?_, ?_, part5⟩
  · intro h
    classical
    let A : R := AddMonoidAlgebra.ofCoeff (h.coeff.filter (fun p => p.2 < 0))
    let B : R := AddMonoidAlgebra.ofCoeff (h.coeff.filter (fun p => ¬ p.2 < 0))
    have hAB : h = A + B := by
      ext q
      simp only [A, B, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_ofCoeff,
        Finsupp.add_apply, Finsupp.filter_apply]
      split_ifs <;> simp
    refine ⟨-B, ?_, tpow 1 * A, ?_, ?_⟩
    · intro i j hj
      simp [B, Finsupp.filter_apply, hj]
    · intro i j hij
      have : ((i, j) : ℕ × ℤ) = (0, 1) + (i, j - 1) := by ext <;> simp
      rw [this, tpow, AddMonoidAlgebra.coeff_single_mul_add]
      simp only [A, AddMonoidAlgebra.coeff_ofCoeff, Finsupp.filter_apply]
      rw [if_neg (by simp; omega), mul_zero]
    · rw [← mul_assoc, tpow, tpow, AddMonoidAlgebra.single_mul_single]
      simp only [add_neg_cancel, Prod.mk_add_mk, add_zero, mul_one]
      rw [show ((0 : ℕ), (-1 + 1 : ℤ)) = (0 : ℕ × ℤ) by simp, ← AddMonoidAlgebra.one_def,
        one_mul, hAB]
      abel
  · intro g hg
    obtain ⟨hg1, hg2⟩ := hg
    have hrange : ∀ p ∈ g.coeff.support, 0 ≤ p.2 ∧ p.2 < p.1 := by
      intro p hp
      rw [Finsupp.mem_support_iff] at hp
      refine ⟨?_, ?_⟩
      · by_contra hneg
        exact hp (hg1 p.1 p.2 (by omega))
      · by_contra hneg
        apply hp
        have := hg2 p.1 (p.2 + 1) (by omega)
        have e : ((p.1, p.2 + 1) : ℕ × ℤ) = (0, 1) + (p.1, p.2) := by ext <;> simp; ring
        rw [e, tpow, AddMonoidAlgebra.coeff_single_mul_add, one_mul] at this
        exact this
    have hex : xx * pstar (∑ p ∈ g.coeff.support, MvPolynomial.monomial
        (Finsupp.single 0 (p.1 - 1 - p.2.toNat) + Finsupp.single 1 p.2.toNat) (g.coeff p)) = g := by
      rw [map_sum, Finset.mul_sum]
      conv_rhs => rw [sum_sgl g]
      apply Finset.sum_congr rfl
      intro p hp
      rw [mono]
      congr 1
      obtain ⟨h1, h2⟩ := hrange p hp
      ext <;> simp <;> omega
    refine ⟨_, hex, ?_⟩
    intro Q hQ
    ext s
    have e1 := coeffL Q s
    rw [hQ] at e1
    rw [← e1, ← coeffL _ s, hex]
  · intro P Q
    rw [map_mul]
    ring

