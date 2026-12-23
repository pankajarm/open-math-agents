import OMAStatements.S_mo_448682
import Mathlib

open OMA.S_mo_448682

namespace OMA.W4.P448682

theorem nodeGen_ne_one {n : ℕ} (i : Fin n) : nodeGen i ≠ 1 := by
  intro h
  have h' : (Finsupp.single i 1 : Fin n →₀ ℕ) = 0 := congrArg Multiplicative.toAdd h
  exact one_ne_zero (Finsupp.single_eq_zero.mp h')

theorem hom_ext {N : Type} [Monoid N] {n : ℕ} {φ ψ : NodeLengths n →* N}
    (h : ∀ i, φ (nodeGen i) = ψ (nodeGen i)) : φ = ψ := by
  refine MonoidHom.ext fun p => ?_
  rw [show p = Multiplicative.ofAdd (Multiplicative.toAdd p) from rfl]
  generalize Multiplicative.toAdd p = a
  induction a using Finsupp.induction with
  | zero => simp only [ofAdd_zero, map_one]
  | single_add i b f _ _ ih =>
    have hs : Multiplicative.ofAdd (Finsupp.single i b) = nodeGen i ^ b := by
      rw [nodeGen, ← ofAdd_nsmul, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [ofAdd_add, map_mul, map_mul, ih, hs, map_pow, map_pow, h i]

theorem freeChart_gen (k : Type) [Field k] {n : ℕ} (i : Fin n) :
    freeChart k n (nodeGen i) = MvPolynomial.X i := rfl

theorem chart_iff {k M : Type} [Field k] [CommMonoid M] {n : ℕ} (α : M →* k)
    (f : MvPolynomial (Fin n) k →ₐ[k] k) (ℓ : NodeLengths n →* M) :
    IsChartMorphism α f ℓ ↔ ∀ i, f (MvPolynomial.X i) = α (ℓ (nodeGen i)) := by
  constructor
  · intro h i
    have := congrArg (fun φ : NodeLengths n →* k => φ (nodeGen i)) h
    simp only [MonoidHom.comp_apply, freeChart_gen] at this
    exact this.symm
  · intro h
    apply hom_ext
    intro i
    simp only [MonoidHom.comp_apply, freeChart_gen]
    exact (h i).symm

/-- The length map with prescribed values on the node generators. -/
noncomputable def lengthMap {M : Type} [CommMonoid M] {n : ℕ} (g : Fin n → M) :
    NodeLengths n →* M where
  toFun p := (Multiplicative.toAdd p).prod (fun i e => g i ^ e)
  map_one' := by simp
  map_mul' p q := by
    rw [toAdd_mul, Finsupp.prod_add_index' (fun i => pow_zero (g i)) (fun i a b => pow_add (g i) a b)]

theorem lengthMap_gen {M : Type} [CommMonoid M] {n : ℕ} (g : Fin n → M) (i : Fin n) :
    lengthMap g (nodeGen i) = g i := by
  show (Finsupp.single i 1).prod (fun i e => g i ^ e) = g i
  rw [Finsupp.prod_single_index (h := fun i e => g i ^ e) (pow_zero (g i)), pow_one]

theorem stratum_eq (k : Type) [Field k] (n : ℕ) :
    stratumStructure k n = (chartOrigin k n : MvPolynomial (Fin n) k →* k).comp (freeChart k n) := by
  apply hom_ext
  intro i
  simp only [MonoidHom.comp_apply, freeChart_gen]
  show (if nodeGen i = 1 then (1 : k) else 0) = chartOrigin k n (MvPolynomial.X i)
  rw [if_neg (nodeGen_ne_one i)]
  simp [chartOrigin]

theorem solve (k M : Type) [Field k] [CommMonoid M] (α : M →* k) (hα : IsLogStructure α)
    (n : ℕ) :
    (∀ ℓ : NodeLengths n →* M, ∃! f, IsChartMorphism α f ℓ) ∧
    (∀ (ℓ : NodeLengths n →* M) (f : MvPolynomial (Fin n) k →ₐ[k] k),
      IsChartMorphism α f ℓ → (f = chartOrigin k n ↔ ∀ i, α (ℓ (nodeGen i)) = 0)) ∧
    (∀ ℓ : NodeLengths n →* M,
      α.comp ℓ = stratumStructure k n ↔ IsChartMorphism α (chartOrigin k n) ℓ) ∧
    (∀ c : Fin n → k, (∀ i, c i = 0 → ∃ m : M, α m = 0) →
      ∃ ℓ : NodeLengths n →* M, IsChartMorphism α (MvPolynomial.aeval c) ℓ) ∧
    (0 < n → ∃ (ℓ : NodeLengths n →* M) (f : MvPolynomial (Fin n) k →ₐ[k] k),
      IsChartMorphism α f ℓ ∧ f ≠ chartOrigin k n) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ
    refine ⟨MvPolynomial.aeval (fun i => α (ℓ (nodeGen i))), ?_, ?_⟩
    · show IsChartMorphism _ _ _
      rw [chart_iff]; intro i; simp
    · intro g hg
      rw [chart_iff] at hg
      apply MvPolynomial.algHom_ext
      intro i
      rw [hg i]
      simp
  · intro ℓ f hf
    rw [chart_iff] at hf
    constructor
    · intro h i
      rw [← hf i, h]
      simp [chartOrigin]
    · intro h
      apply MvPolynomial.algHom_ext
      intro i
      rw [hf i, h i]
      simp [chartOrigin]
  · intro ℓ
    rw [stratum_eq]
    rfl
  · intro c hc
    have hm : ∀ i, ∃ m : M, α m = c i := by
      intro i
      by_cases h0 : c i = 0
      · obtain ⟨m, hm⟩ := hc i h0
        exact ⟨m, hm.trans h0.symm⟩
      · obtain ⟨⟨m, _⟩, hm⟩ := hα.2 ⟨c i, isUnit_iff_ne_zero.mpr h0⟩
        exact ⟨m, congrArg Subtype.val hm⟩
    choose g hg using hm
    refine ⟨lengthMap g, ?_⟩
    rw [chart_iff]
    intro i
    rw [lengthMap_gen, hg i]
    simp
  · intro hn
    refine ⟨1, MvPolynomial.aeval (fun _ => (1 : k)), ?_, ?_⟩
    · rw [chart_iff]; intro i; simp
    · intro h
      have h1 := congrArg (fun g : MvPolynomial (Fin n) k →ₐ[k] k => g (MvPolynomial.X ⟨0, hn⟩)) h
      simp [chartOrigin] at h1

end OMA.W4.P448682

theorem OMA.solution : type_of% @OMA.S_mo_448682.main := OMA.W4.P448682.solve
