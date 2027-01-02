import OMAStatements.S_mo_266316_c2
import Mathlib

namespace K67w7_266316
open OMA.S_mo_266316_c2

private def key (m : Fin 4 →₀ ℕ) : ℤ × ℤ := ((m 0 : ℤ) - m 2, (m 1 : ℤ) - m 3)

private lemma mono (s t : ℂ) (hs : s ≠ 0) (ht : t ≠ 0) (m : Fin 4 →₀ ℕ) :
    (m.prod fun i e => torusPt s t i ^ e) = s ^ (key m).1 * t ^ (key m).2 := by
  rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_four]
  simp only [torusPt, key, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, inv_pow, zpow_sub₀ hs, zpow_sub₀ ht, zpow_natCast]
  field_simp

private lemma eval_sum (s t : ℂ) (hs : s ≠ 0) (ht : t ≠ 0) (P : MvPolynomial (Fin 4) ℂ) :
    MvPolynomial.eval (torusPt s t) P = ∑ k ∈ P.support.image key,
      (∑ m ∈ P.support with key m = k, P.coeff m) * (s ^ k.1 * t ^ k.2) := by
  rw [MvPolynomial.eval_eq, ← Finset.sum_fiberwise_of_maps_to (g := key) (t := P.support.image key)
    (fun m hm => Finset.mem_image_of_mem key hm)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [(Finset.mem_filter.1 hm).2.symm, ← mono s t hs ht m]
  rfl

end K67w7_266316

open OMA.S_mo_266316_c2 K67w7_266316 in
theorem OMA.solution : type_of% @OMA.S_mo_266316_c2.main := by
  refine ⟨?_, ?_⟩
  · intro s t hs ht
    rw [SymplecticGroup.mem_iff]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [torusElt, Matrix.J, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.fromBlocks, hs, ht]
  · intro a b ha hb hind P hP s t hs ht
    let χ : ℤ × ℤ → (Multiplicative ℕ →* ℂ) := fun k => powersHom ℂ (a ^ k.1 * b ^ k.2)
    have hχ : Function.Injective χ := by
      intro k l hkl
      have h1 : a ^ k.1 * b ^ k.2 = a ^ l.1 * b ^ l.2 := (powersHom ℂ).injective hkl
      have h2 : a ^ (k.1 - l.1) * b ^ (k.2 - l.2) = 1 := by
        rw [zpow_sub₀ ha, zpow_sub₀ hb]
        have : a ^ l.1 * b ^ l.2 ≠ 0 := by positivity
        field_simp
        linear_combination h1
      obtain ⟨e1, e2⟩ := hind _ _ h2
      exact Prod.ext (by omega) (by omega)
    have hli := (linearIndependent_monoidHom (Multiplicative ℕ) ℂ).comp χ hχ
    have hz : ∀ k ∈ P.support.image key, (∑ m ∈ P.support with key m = k, P.coeff m) = 0 := by
      refine linearIndependent_iff'.1 hli _ _ ?_
      funext n
      have := hP n.toAdd
      rw [eval_sum _ _ (pow_ne_zero _ ha) (pow_ne_zero _ hb)] at this
      rw [Finset.sum_apply]
      refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) this
      simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, χ, powersHom_apply]
      congr 1
      rw [mul_pow]
      congr 1 <;> simp only [← zpow_natCast] <;> rw [← zpow_mul, ← zpow_mul, mul_comm]
    rw [eval_sum s t hs ht]
    exact Finset.sum_eq_zero fun k hk => by rw [hz k hk, zero_mul]
