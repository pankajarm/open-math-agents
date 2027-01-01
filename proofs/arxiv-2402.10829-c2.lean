import OMAStatements.S_arxiv_2402_10829_c2
import Mathlib

namespace KC1PAlg

open Polynomial

lemma frob_aeval (K A : Type) [Field K] [CommRing A] [Algebra K A] (p : ℕ) [Fact p.Prime]
    [CharP K p] [CharP A p] (m : ℕ) (y : A) (g : K[X]) :
    (aeval y g) ^ (p ^ m) = aeval (y ^ (p ^ m)) (g.map (iterateFrobenius K p m)) := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range,
    natDegree_map_eq_of_injective (iterateFrobenius K p m).injective]
  rw [← iterateFrobenius_def (R := A), map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [coeff_map]
  simp only [iterateFrobenius_def, Algebra.smul_def, mul_pow, map_pow, ← pow_mul]
  ring

lemma not_pow (k : Type) [Field k] (p : ℕ) [Fact p.Prime] (b : LaurentSeries k) (hb : b ≠ 0)
    (hv : ¬ (p : ℤ) ∣ b.order) : ∀ c : LaurentSeries k, c ^ p ≠ b := by
  intro c hc
  apply hv
  rw [← hc, HahnSeries.order_pow]
  simp

end KC1PAlg

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_2402_10829_c2.main := by
  intro k _ p _ _ m b hm hp2 hb hv
  have hp : p.Prime := Fact.out
  have hnp := KC1PAlg.not_pow k p b hb hv
  have hirr : Irreducible (X ^ (p ^ m) - C b) := by
    rcases hp2 with h2 | h1
    · exact X_pow_sub_C_irreducible_of_prime_pow hp h2 m hnp
    · subst h1; rw [pow_one]; exact X_pow_sub_C_irreducible_of_prime hp hnp
  set f : (LaurentSeries k)[X] := X ^ (p ^ m) - C b with hf
  have hq : 0 < p ^ m := pow_pos hp.pos m
  have hf0 : f ≠ 0 := X_pow_sub_C_ne_zero hq b
  have hmon : f.Monic := monic_X_pow_sub_C b hq.ne'
  have hdeg : f.natDegree = p ^ m := natDegree_X_pow_sub_C
  haveI : Fact (Irreducible f) := ⟨hirr⟩
  haveI : CharP (LaurentSeries k) p :=
    charP_of_injective_algebraMap (algebraMap k (LaurentSeries k)).injective p
  haveI : CharP (AdjoinRoot f) p :=
    charP_of_injective_algebraMap (algebraMap (LaurentSeries k) (AdjoinRoot f)).injective p
  have hroot : (AdjoinRoot.root f) ^ (p ^ m) = algebraMap (LaurentSeries k) _ b := by
    have h := AdjoinRoot.eval₂_root f
    rw [hf, eval₂_sub, eval₂_X_pow, eval₂_C] at h
    rw [← sub_eq_zero]
    exact h
  refine ⟨hirr, ?_, ?_, ?_⟩
  · rw [(AdjoinRoot.powerBasis hf0).finrank, AdjoinRoot.powerBasis_dim, hdeg]
  · intro x
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective x
    rw [← AdjoinRoot.aeval_eq, KC1PAlg.frob_aeval, hroot, aeval_algebraMap_apply]
    exact ⟨_, rfl⟩
  · intro n hn hlt c hc
    have hmin : minpoly (LaurentSeries k) (AdjoinRoot.root f) = f := by
      rw [AdjoinRoot.minpoly_root hf0, hmon.leadingCoeff, inv_one, C_1, mul_one]
    have hdvd : minpoly (LaurentSeries k) (AdjoinRoot.root f) ∣ X ^ n - C c := by
      apply minpoly.dvd
      rw [map_sub, map_pow, aeval_X, aeval_C, hc, sub_self]
    rw [hmin] at hdvd
    have := natDegree_le_of_dvd hdvd (X_pow_sub_C_ne_zero hn c)
    rw [hdeg, natDegree_X_pow_sub_C] at this
    omega
