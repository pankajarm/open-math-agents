import OMAStatements.S_mo_132093_c2
import Mathlib

namespace MO132093C2

open MvPolynomial OMA.S_mo_132093_c2

lemma segre_li (k : Type) [Field k] (n₁ n₂ : ℕ) :
    LinearIndependent k (fun ij : Fin (n₁ + 1) × Fin (n₂ + 1) =>
      (X (Sum.inl ij.1) * X (Sum.inr ij.2) : MvPolynomial (Fin (n₁ + 1) ⊕ Fin (n₂ + 1)) k)) := by
  classical
  let f : Fin (n₁ + 1) × Fin (n₂ + 1) → (Fin (n₁ + 1) ⊕ Fin (n₂ + 1)) →₀ ℕ :=
    fun ij => Finsupp.single (Sum.inl ij.1) 1 + Finsupp.single (Sum.inr ij.2) 1
  have hf : Function.Injective f := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    have h1 := congrArg (fun g => g (Sum.inl i)) h
    have h2 := congrArg (fun g => g (Sum.inr j)) h
    simp only [f, Finsupp.add_apply, Finsupp.single_apply] at h1 h2
    by_cases hi : i' = i <;> by_cases hj : j' = j <;> simp_all
  have hli := (basisMonomials (Fin (n₁ + 1) ⊕ Fin (n₂ + 1)) k).linearIndependent.comp f hf
  have heq : (fun ij : Fin (n₁ + 1) × Fin (n₂ + 1) =>
      (X (Sum.inl ij.1) * X (Sum.inr ij.2) : MvPolynomial (Fin (n₁ + 1) ⊕ Fin (n₂ + 1)) k)) =
      ⇑(basisMonomials (Fin (n₁ + 1) ⊕ Fin (n₂ + 1)) k) ∘ f := by
    ext1 ij
    simp only [Function.comp, coe_basisMonomials, f, X, monomial_mul, one_mul]
  rw [heq]; exact hli

lemma map_hom {k : Type} [Field k] {n₁ n₂ a : ℕ}
    (F : MvPolynomial (Fin (n₁ + 1)) (MvPolynomial (Fin (n₂ + 1)) k)) (hF : F.IsHomogeneous a)
    (p : Fin (n₂ + 1) → k) : (fibre F p).IsHomogeneous a := by
  intro d hd
  apply hF
  intro h0
  apply hd
  simp [fibre, coeff_map, h0]

end MO132093C2

open MvPolynomial OMA.S_mo_132093_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_132093_c2.main := by
  refine ⟨MO132093C2.segre_li, ?_, ?_⟩
  · intro k _ n₁ n₂ a F hF p
    have h := MO132093C2.map_hom F hF p
    exact ⟨h, fun hne => h.totalDegree hne⟩
  · intro k _ _ n₁ n₂ F hF
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.mp hF
    have : ∃ p : Fin (n₂ + 1) → k, eval p (F.coeff d) ≠ 0 := by
      by_contra hcon
      simp only [not_exists, not_not] at hcon
      exact hd (MvPolynomial.funext (fun p => by simpa using hcon p))
    obtain ⟨p, hp⟩ := this
    refine ⟨p, fun h0 => hp ?_⟩
    have := congrArg (coeff d) h0
    simpa [fibre, coeff_map] using this
