import OMAStatements.S_mo_478267_c2
import Mathlib

namespace P_mo_478267

open OMA.S_mo_478267_c2
open MvPolynomial


theorem invol {M : Type*} [AddCommGroup M] {n : ℕ} (g : Fin n → Fin n → M) (h0 : ∀ i, g i i = 0) (h : ∀ i j, g i j + g j i = 0) :
    ∑ i, ∑ j, g i j = 0 := by
  rw [← Finset.sum_product' (f := g)]
  refine Finset.sum_involution (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
  · intro p _; exact h _ _
  · rintro ⟨i, j⟩ _ hne heq
    simp only [Prod.mk.injEq] at heq
    apply hne; rw [heq.1]; exact h0 _
  · intros; simp
  · intros; rfl

theorem coefs {K : Type} [Field K] {n : ℕ} (a : K) (b : Fin n → K) (c : Fin n → Fin n → K) :
    (C a + ∑ i, X i * C (b i) + ∑ i, ∑ j, X i * X j * C (c i j) : MvPolynomial (Fin n) K) = 0 ↔
      a = 0 ∧ (∀ i, b i = 0) ∧ (∀ i, c i i = 0) ∧ ∀ i j, c i j + c j i = 0 := by
  classical
  have e1 : ∀ i (x : K), (X i * C x : MvPolynomial (Fin n) K) = monomial (Finsupp.single i 1) x := by
    intro i x; rw [mul_comm, C_mul_X_eq_monomial]
  have e2 : ∀ i j (x : K), (X i * X j * C x : MvPolynomial (Fin n) K) = monomial (Finsupp.single i 1 + Finsupp.single j 1) x := by
    intro i j x; rw [mul_assoc, e1, X, monomial_mul, one_mul]
  have n0 : ∀ i : Fin n, (Finsupp.single i 1 : Fin n →₀ ℕ) ≠ 0 := fun i => by simp
  have dg : ∀ i : Fin n, (Finsupp.single i 1 : Fin n →₀ ℕ).degree = 1 := fun i => by simp
  constructor
  · intro h
    have key := fun m => congrArg (coeff m) h
    simp only [e1, e2, coeff_add, coeff_sum, coeff_C, coeff_monomial, coeff_zero] at key
    have n1 : ∀ i j : Fin n, (Finsupp.single i 1 + Finsupp.single j 1 : Fin n →₀ ℕ) ≠ 0 := by
      intro i j h; have := congrArg Finsupp.degree h; simp at this
    have n2 : ∀ i j l : Fin n, (Finsupp.single i 1 + Finsupp.single j 1 : Fin n →₀ ℕ) ≠ Finsupp.single l 1 := by
      intro i j l h; have := congrArg Finsupp.degree h; simp at this
    have n3 : ∀ r s i j : Fin n, (Finsupp.single i 1 + Finsupp.single j 1 : Fin n →₀ ℕ) = Finsupp.single r 1 + Finsupp.single s 1 ↔
        (i = r ∧ j = s) ∨ (i = s ∧ j = r) := by
      intro r s i j
      rw [Finsupp.single_add_single_eq_single_add_single one_ne_zero one_ne_zero]
      simp
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := key 0
      simpa [n0, n1] using this
    · intro i
      have := key (Finsupp.single i 1)
      simpa [n2, (n0 i).symm, Finsupp.single_left_inj] using this
    · intro i
      have := key (Finsupp.single i 1 + Finsupp.single i 1)
      simp only [(n1 i i).symm, (n2 i i _).symm, n3, or_self, if_false, Finset.sum_const_zero, zero_add] at this
      simpa [ite_and] using this
    · intro i j
      by_cases hij : i = j
      · subst hij
        have := key (Finsupp.single i 1 + Finsupp.single i 1)
        simp only [(n1 i i).symm, (n2 i i _).symm, n3, or_self, if_false, Finset.sum_const_zero, zero_add] at this
        have h3 : c i i = 0 := by simpa [ite_and] using this
        rw [h3, zero_add]
      · have := key (Finsupp.single i 1 + Finsupp.single j 1)
        simp only [(n1 i j).symm, (n2 i j _).symm, n3, if_false, Finset.sum_const_zero, zero_add] at this
        rw [← this]
        have sp : ∀ x y : Fin n, (if x = i ∧ y = j ∨ x = j ∧ y = i then c x y else 0) =
            (if x = i then if y = j then c x y else 0 else 0) + (if x = j then if y = i then c x y else 0 else 0) := by
          intro x y
          by_cases hx : x = i
          · simp [hx, hij]
          · simp [hx, ite_and]
        simp only [sp, Finset.sum_add_distrib]
        simp
  · rintro ⟨rfl, hb, hc, hc'⟩
    rw [invol]
    · simp [hb]
    · intro i; simp [hc]
    · intro i j
      have := congrArg (fun t => (X i * X j * C t : MvPolynomial (Fin n) K)) (hc' i j)
      simp only [C_add, C_0, mul_zero] at this
      linear_combination this

theorem sqEntry {K : Type} [Field K] {n k : ℕ} (F0 : Matrix (Fin k) (Fin k) K) (F : Fin n → Matrix (Fin k) (Fin k) K) (a b : Fin k) :
    (dif F0 F * dif F0 F) a b = C ((F0 * F0) a b) + ∑ i, X i * C ((F0 * F i + F i * F0) a b) + ∑ i, ∑ j, X i * X j * C ((F i * F j) a b) := by
  simp only [Matrix.mul_apply, dif, Matrix.add_apply, map_sum, map_add, map_mul]
  have : ∀ x, (C (F0 a x) + ∑ i, X i * C (F i a x)) * (C (F0 x b) + ∑ i, X i * C (F i x b)) =
      C (F0 a x) * C (F0 x b) + ∑ i, X i * (C (F0 a x) * C (F i x b) + C (F i a x) * C (F0 x b)) +
      ∑ i, ∑ j, X i * X j * (C (F i a x) * C (F j x b) : MvPolynomial (Fin n) K) := by
    intro x
    have h1 : ∑ i, X i * (C (F0 a x) * C (F i x b) + C (F i a x) * C (F0 x b)) =
        C (F0 a x) * ∑ i, X i * C (F i x b) + (∑ i, X i * C (F i a x)) * (C (F0 x b) : MvPolynomial (Fin n) K) := by
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h2 : ∑ i, ∑ j, X i * X j * (C (F i a x) * C (F j x b) : MvPolynomial (Fin n) K) =
        (∑ i, X i * C (F i a x)) * ∑ i, X i * C (F i x b) := by
      rw [Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h1, h2]; ring
  simp only [this, Finset.sum_add_distrib]
  congr 1
  · congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_add_distrib, ← Finset.mul_sum]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]

theorem T : ∀ (K : Type) [Field K] (n k : ℕ) (F0 : Matrix (Fin k) (Fin k) K) (F : Fin n → Matrix (Fin k) (Fin k) K),
    dif F0 F * dif F0 F = 0 ↔
      F0 * F0 = 0 ∧ ∃! ρ : ExteriorAlgebra K (Fin n → K) →ₐ[K] Matrix (Fin k) (Fin k) K,
        (∀ i, ρ (ExteriorAlgebra.ι K (Pi.single i 1)) = F i) ∧
        ∀ v, F0 * ρ (ExteriorAlgebra.ι K v) + ρ (ExteriorAlgebra.ι K v) * F0 = 0 := by
  intro K _ n k F0 F
  have h1 : dif F0 F * dif F0 F = 0 ↔ F0 * F0 = 0 ∧ (∀ i, F0 * F i + F i * F0 = 0) ∧ (∀ i, F i * F i = 0) ∧
      ∀ i j, F i * F j + F j * F i = 0 := by
    have : dif F0 F * dif F0 F = 0 ↔ ∀ a b, (dif F0 F * dif F0 F) a b = 0 := by
      rw [← Matrix.ext_iff]; rfl
    rw [this]
    simp only [sqEntry, coefs, ← Matrix.ext_iff, Matrix.add_apply, Matrix.zero_apply]
    constructor
    · intro h; exact ⟨fun a b => (h a b).1, fun i a b => (h a b).2.1 i, fun i a b => (h a b).2.2.1 i, fun i j a b => (h a b).2.2.2 i j⟩
    · rintro ⟨h1, h2, h3, h4⟩ a b; exact ⟨h1 a b, fun i => h2 i a b, fun i => h3 i a b, fun i j => h4 i j a b⟩
  rw [h1]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨ha, hb, hc⟩
    let f : (Fin n → K) →ₗ[K] Matrix (Fin k) (Fin k) K := Fintype.linearCombination K F
    have fa : ∀ v, f v = ∑ i, v i • F i := fun v => Fintype.linearCombination_apply K F v
    have hf : ∀ v, f v * f v = 0 := by
      intro v
      rw [fa, Finset.sum_mul_sum]
      apply invol
      · intro i; rw [smul_mul_smul_comm, hb, smul_zero]
      · intro i j; rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (v j), ← smul_add, hc, smul_zero]
    refine ⟨ExteriorAlgebra.lift K ⟨f, hf⟩, ⟨?_, ?_⟩, ?_⟩
    · intro i; rw [ExteriorAlgebra.lift_ι_apply]; exact (Fintype.linearCombination_apply_single K F i 1).trans (one_smul _ _)
    · intro v
      rw [ExteriorAlgebra.lift_ι_apply]
      change F0 * f v + f v * F0 = 0
      rw [fa, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [mul_smul_comm, smul_mul_assoc, ← smul_add, ha, smul_zero]
    · rintro ρ ⟨h, -⟩
      apply ExteriorAlgebra.hom_ext
      refine (Pi.basisFun K (Fin n)).ext fun i => ?_
      simp only [Pi.basisFun_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, ExteriorAlgebra.lift_ι_apply]
      rw [h]; exact ((Fintype.linearCombination_apply_single K F i 1).trans (one_smul _ _)).symm
  · rintro ⟨ρ, ⟨h, h'⟩, -⟩
    refine ⟨fun i => by rw [← h]; exact h' _, fun i => ?_, fun i j => ?_⟩
    · rw [← h, ← map_mul, ExteriorAlgebra.ι_sq_zero, map_zero]
    · rw [← h, ← h, ← map_mul ρ, ← map_mul ρ, ← map_add ρ, ExteriorAlgebra.ι_add_mul_swap, map_zero]

end P_mo_478267

theorem OMA.solution : type_of% @OMA.S_mo_478267_c2.main := P_mo_478267.T
