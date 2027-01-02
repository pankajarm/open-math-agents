import OMAStatements.S_mo_370589_c2
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_370589_c2
open Polynomial Algebra IsCyclotomicExtension

variable {K L : Type} [Field K] [Field L] [Algebra K L]
private lemma norm_eval (pb : PowerBasis K L) (a : K) :
    norm K (algebraMap K L a - pb.gen) = eval a (minpoly K pb.gen) := by
  classical
  rw [norm_eq_matrix_det pb.basis, map_sub, AlgHom.commutes, ← charpoly_leftMulMatrix pb,
    Matrix.eval_charpoly]
  rfl

variable [Algebra ℚ K] [Algebra ℚ L] [IsScalarTower ℚ K L]
variable {m p : ℕ} [NeZero m] [Fact p.Prime] [IsCyclotomicExtension {m} ℚ K]

private lemma enough (hm : m.Coprime p) [FiniteDimensional K L] {ζ : L} (hz : IsPrimitiveRoot ζ p) :
    p.totient ≤ Module.finrank K L := by
  have := IsCyclotomicExtension.finiteDimensional {m} ℚ K
  have : Module.Finite ℚ L := Module.Finite.trans K L
  have hp : p.Prime := Fact.out
  have h := IsPrimitiveRoot.lcm_totient_le_finrank
    ((zeta_spec m ℚ K).map_of_injective (algebraMap K L).injective) hz
    (cyclotomic.irreducible_rat (Nat.lcm_pos (NeZero.pos m) hp.pos))
  rw [hm.lcm_eq_mul, Nat.totient_mul hm, ← Module.finrank_mul_finrank ℚ K L,
    IsCyclotomicExtension.finrank K (cyclotomic.irreducible_rat (NeZero.pos m))] at h
  exact Nat.le_of_mul_le_mul_left h (Nat.totient_pos.mpr (NeZero.pos m))

private lemma norm_prime (hm : m.Coprime p) [IsCyclotomicExtension {p} K L]
    {ζ : L} (hz : IsPrimitiveRoot ζ p) (a : K) :
    norm K (algebraMap K L a - ζ) = eval a (cyclotomic p K) := by
  have hp : p.Prime := Fact.out
  let pb := hz.powerBasis K
  have he : pb.gen = ζ := hz.powerBasis_gen K
  have := pb.finite
  have heval : aeval ζ (cyclotomic p K) = 0 := by
    rw [aeval_def, ← eval_map, map_cyclotomic]
    exact hz.isRoot_cyclotomic hp.pos
  have mp : cyclotomic p K = minpoly K ζ := by
    apply eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (show IsIntegral K ζ from
      ⟨_, cyclotomic.monic p K, heval⟩)) (cyclotomic.monic p K) (minpoly.dvd _ _ heval)
    rw [natDegree_cyclotomic, ← hz.powerBasis_dim K, ← pb.finrank]
    exact enough hm hz
  rw [mp, ← he]
  exact norm_eval pb a

private lemma norm_one (hm : m.Coprime p) [IsCyclotomicExtension {p} K L]
    {ζ : L} (hz : IsPrimitiveRoot ζ p) (a : K) :
    norm K (1 - algebraMap K L a * ζ) * (1-a) = 1-a^p := by
  have hp : p.Prime := Fact.out
  have hn : norm K (-ζ) = 1 := by
    simpa [← coeff_zero_eq_eval_zero, cyclotomic_coeff_zero K hp.one_lt] using
      norm_prime (K := K) hm hz 0
  have he : 1 - algebraMap K L a * ζ = -ζ * (algebraMap K L a - ζ⁻¹) := by
    rw [mul_sub, neg_mul, neg_mul, mul_inv_cancel₀ (hz.ne_zero hp.ne_zero)]
    ring
  rw [he, map_mul, hn, one_mul, norm_prime hm hz.inv]
  have ht := congrArg (eval a) (cyclotomic_prime_mul_X_sub_one K p)
  simp only [eval_mul, eval_sub, eval_X, eval_one, eval_pow] at ht
  linear_combination -ht

private lemma norm_ram (hm : p ∣ m) [IsCyclotomicExtension {m*p} K L]
    {η : L} (hz : IsPrimitiveRoot η (m*p)) {a : K} (ha : η^p = algebraMap K L a) :
    norm K (1 - η) = 1 - a := by
  have hp : p.Prime := Fact.out
  let pb := hz.powerBasis K
  have he : pb.gen = η := hz.powerBasis_gen K
  have := pb.finite
  have := IsCyclotomicExtension.finiteDimensional {m} ℚ K
  have : Module.Finite ℚ L := Module.Finite.trans K L
  have hn : 0 < m*p := Nat.mul_pos (NeZero.pos m) hp.pos
  have hdeg := IsPrimitiveRoot.lcm_totient_le_finrank hz hz
    (cyclotomic.irreducible_rat (Nat.lcm_pos hn hn))
    (K := ℚ)
  rw [Nat.lcm_self, mul_comm m, Nat.totient_mul_of_prime_of_dvd hp hm, mul_comm p,
    ← Module.finrank_mul_finrank ℚ K L,
    IsCyclotomicExtension.finrank K (cyclotomic.irreducible_rat (NeZero.pos m))] at hdeg
  have hev : aeval η (X^p - C a) = 0 := by simp [ha]
  have mp : X^p - C a = minpoly K η := by
    apply eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (show IsIntegral K η from
      ⟨_, monic_X_pow_sub_C a hp.ne_zero, hev⟩)) (monic_X_pow_sub_C a hp.ne_zero)
      (minpoly.dvd _ _ hev)
    rw [natDegree_X_pow_sub_C, ← hz.powerBasis_dim K, ← pb.finrank]
    exact Nat.le_of_mul_le_mul_left hdeg (Nat.totient_pos.mpr (NeZero.pos m))
  have h := norm_eval pb 1
  rwa [he, map_one, ← mp, eval_sub, eval_pow, eval_X, one_pow, eval_C] at h

private lemma compat (hm : m.Coprime p) [IsCyclotomicExtension {p} K L]
    {η : L} {a : K} (hη : IsPrimitiveRoot η (m*p)) (ha : IsPrimitiveRoot a m)
    (h : η^p = algebraMap K L a) :
    ∃ u < m, p*u ≡ 1 [MOD m] ∧ norm K (1-η) * (1-a^u) = 1-a := by
  obtain ⟨u,hu,he⟩ := Nat.exists_mul_mod_eq_of_coprime 1 hm.symm (NeZero.ne _)
  refine ⟨u,hu,he,?_⟩
  have hp : p.Prime := Fact.out
  have ht : (a^u)^p = a := by
    rw [← pow_mul, mul_comm u, ← pow_mod_orderOf, ← ha.eq_orderOf, he, ha.eq_orderOf,
      pow_mod_orderOf, pow_one]
  let b := algebraMap K L (a^u)
  have hb : b ≠ 0 := (_root_.map_ne_zero (algebraMap K L)).mpr (pow_ne_zero _ (ha.ne_zero (NeZero.ne _)))
  have hz : IsPrimitiveRoot (η / b) p := by
    apply isPrimitiveRoot_of_mem_nthRootsFinset hp
    · rw [mem_nthRootsFinset hp.pos, div_pow, h, show b^p = algebraMap K L a from by
        unfold b; rw [← map_pow, ht]]
      exact div_self ((_root_.map_ne_zero (algebraMap K L)).mpr (ha.ne_zero (NeZero.ne _)))
    · intro hh
      have hh' : η = b := (div_eq_one_iff_eq hb).mp hh
      apply (IsPrimitiveRoot.iff (Nat.mul_pos (NeZero.pos m) hp.pos)).mp hη |>.2 m
        (NeZero.pos m) (by simpa using Nat.mul_lt_mul_of_pos_left hp.one_lt (NeZero.pos m))
      rw [hh']
      unfold b
      rw [← map_pow, ← pow_mul, mul_comm u, pow_mul, ha.pow_eq_one, one_pow, map_one]
  have H := norm_one hm hz (a^u)
  rw [ht, show algebraMap K L (a^u) * (η / b) = η from mul_div_cancel₀ _ hb] at H
  exact H

theorem OMA.solution : type_of% @OMA.S_mo_370589_c2.main := by
  intro m p _ _ K L _ _ _ _ _ _ _
  constructor
  · intro hm _
    refine ⟨?_, fun _ _ hη ha h => compat hm hη ha h⟩
    intro z hz
    refine ⟨norm_one hm hz, ?_, ?_⟩
    · intro s e x y t
      unfold alpha
      rw [map_prod, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j _
      rw [map_pow, map_mul, ← mul_pow]
      congr 1
      have hf (a : K) :
          norm K (1 - algebraMap K L a ^ j * (algebraMap K L t * z)) * (1 - a^j*t) =
          1 - (a^p)^j*t^p := by
        rw [← mul_assoc, ← map_pow, ← map_mul, norm_one hm hz, mul_pow, ← pow_mul,
          ← pow_mul, mul_comm j]
      rw [mul_mul_mul_comm, hf, hf]
    · intro A k _ _ _ i hi ρ w hw s e x y t
      have hp : w^p = 1 := hi (by rw [map_pow, hw, hz.pow_eq_one, map_one])
      have hh : ρ w = 1 := frobenius_inj k p (by
        rw [map_one, frobenius_def, ← map_pow, hp, map_one])
      simp only [alpha, map_prod, map_pow, map_mul, map_sub, map_one, hh, mul_one]
  · intro hm _ η a hz ha
    exact norm_ram hm hz ha
