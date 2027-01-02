import OMAStatements.S_mo_452175_c2
import Mathlib

namespace Y1_452175
open MvPolynomial

lemma algind (k : Type) [Field k] (n : ℕ) :
    AlgebraicIndependent k (fun i : Fin n => esymm (Fin n) k (i + 1)) := by
  have h := esymmAlgHom_injective (σ := Fin n) (n := n) k (by simp)
  intro p q hpq
  apply h
  apply Subtype.ext
  simpa [esymmAlgHom_apply] using hpq

lemma adj (k : Type) [Field k] (n : ℕ) : symmetricSubalgebra (Fin n) k =
    Algebra.adjoin k (Set.range fun i : Fin n => esymm (Fin n) k (i + 1)) := by
  rw [Algebra.adjoin_range_eq_range_aeval]
  have h := esymmAlgHom_surjective (σ := Fin n) (n := n) k (by simp)
  ext f
  constructor
  · intro hf
    obtain ⟨p, hp⟩ := h ⟨f, hf⟩
    refine ⟨p, ?_⟩
    have := congrArg Subtype.val hp
    simpa [esymmAlgHom_apply] using this
  · rintro ⟨p, rfl⟩
    have := (esymmAlgHom (Fin n) k n p).2
    rw [esymmAlgHom_apply] at this
    exact this

lemma spanned (k : Type) [Field k] (n : ℕ) (f : MvPolynomial (Fin n) k) (hf : f.IsSymmetric) :
    f ∈ Submodule.span k (map (Int.castRingHom k) '' {g : MvPolynomial (Fin n) ℤ | g.IsSymmetric}) := by
  have hf' : f ∈ symmetricSubalgebra (Fin n) k := hf
  rw [adj, Algebra.adjoin_range_eq_range_aeval] at hf'
  obtain ⟨p, rfl⟩ := hf'
  induction p using MvPolynomial.induction_on' with
  | monomial u a =>
    have : (aeval fun i : Fin n => esymm (Fin n) k (i + 1)) (monomial u a) =
        a • map (Int.castRingHom k) (aeval (fun i : Fin n => esymm (Fin n) ℤ (i + 1)) (monomial u (1 : ℤ))) := by
      change bind₁ _ _ = a • map _ (bind₁ _ _)
      rw [map_bind₁]
      simp only [map_esymm, map_monomial, map_one]
      rw [show (monomial u a : MvPolynomial (Fin n) k) = a • monomial u 1 by simp [smul_monomial], map_smul]
    change (aeval fun i : Fin n => esymm (Fin n) k (i + 1)) (monomial u a) ∈ _
    rw [this]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ?_, rfl⟩)
    have := (esymmAlgHom (Fin n) ℤ n (monomial u 1)).2
    rw [esymmAlgHom_apply] at this
    exact this
  | add p q hp hq =>
    have e : ∀ r, (aeval fun i : Fin n => esymm (Fin n) k (i + 1)).toRingHom r ∈
        symmetricSubalgebra (Fin n) k := fun r => by
      have := (esymmAlgHom (Fin n) k n r).2
      rw [esymmAlgHom_apply] at this
      exact this
    rw [map_add]
    exact Submodule.add_mem _ (hp (e p)) (hq (e q))

lemma coeff_flip {k : Type} [Field k] (f : Polynomial k) (n : ℕ) :
    (f.comp (-Polynomial.X)).coeff n = (-1) ^ n * f.coeff n := by
  have : (-Polynomial.X : Polynomial k) = Polynomial.C (-1) * Polynomial.X := by simp
  rw [this, Polynomial.comp_C_mul_X_coeff, mul_comm]

lemma two_zero {k : Type} [Field k] (h : (2 : k) = 0) (f : Polynomial k) :
    f.comp (-Polynomial.X) = f := by
  ext n
  have : (-1 : k) = 1 := by linear_combination -h
  rw [coeff_flip, this]; simp

lemma adj_even {k : Type} [Field k] (f : Polynomial k)
    (hf : f ∈ Algebra.adjoin k {(Polynomial.X : Polynomial k) ^ 2}) : ∃ g : Polynomial k, f = g.comp (Polynomial.X ^ 2) := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hf
  obtain ⟨g, rfl⟩ := hf
  exact ⟨g, rfl⟩

lemma part2 (k : Type) [Field k] : ({f : Polynomial k | f.comp (-Polynomial.X) = f} =
        (Algebra.adjoin k {(Polynomial.X : Polynomial k) ^ 2} : Set (Polynomial k)) ↔ (2 : k) ≠ 0) := by
  constructor
  · intro h h2
    have hx : (Polynomial.X : Polynomial k) ∈ {f : Polynomial k | f.comp (-Polynomial.X) = f} := two_zero h2 _
    rw [h] at hx
    obtain ⟨g, hg⟩ := adj_even _ hx
    have := congrArg Polynomial.natDegree hg
    rw [Polynomial.natDegree_comp] at this
    simp at this
    omega
  · intro h2
    ext f
    constructor
    · intro hf
      have hodd : ∀ n, Odd n → f.coeff n = 0 := by
        intro n hn
        have h := congrArg (fun p => Polynomial.coeff p n) (show f.comp (-Polynomial.X) = f from hf)
        simp only [coeff_flip, hn.neg_one_pow] at h
        have : 2 * f.coeff n = 0 := by linear_combination -h
        exact (mul_eq_zero.mp this).resolve_left h2
      show f ∈ Algebra.adjoin k {(Polynomial.X : Polynomial k) ^ 2}
      rw [f.as_sum_range_C_mul_X_pow]
      refine Subalgebra.sum_mem _ fun n _ => ?_
      rcases Nat.even_or_odd n with hn | hn
      · obtain ⟨m, rfl⟩ := hn
        have : (Polynomial.C (f.coeff (m + m)) * Polynomial.X ^ (m + m) : Polynomial k) =
            f.coeff (m + m) • (Polynomial.X ^ 2) ^ m := by
          rw [Polynomial.smul_eq_C_mul, ← pow_mul, two_mul]
        rw [this]
        exact Subalgebra.smul_mem _ (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton _)) _) _
      · rw [hodd n hn]; simp
    · intro hf
      obtain ⟨g, rfl⟩ := adj_even _ hf
      show (g.comp _).comp _ = _
      rw [Polynomial.comp_assoc]; simp

end Y1_452175

theorem OMA.solution : type_of% @OMA.S_mo_452175_c2.main := by
  refine ⟨fun k _ n => ⟨Y1_452175.algind k n, Y1_452175.adj k n, Y1_452175.spanned k n⟩,
    fun k _ => ⟨Y1_452175.part2 k, Y1_452175.two_zero⟩⟩
