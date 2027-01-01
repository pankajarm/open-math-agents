import OMAStatements.S_mo_510493_c2
import Mathlib.Algebra.MvPolynomial.Rename

open MvPolynomial OMA.S_mo_510493_c2

namespace FatPoint

variable {k A B : Type} [Field k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

private lemma counit (x : P k A) :
    aug k (P k A) (dup k A x) = x ∧ step (aug k A) (dup k A x) = x := by
  have h₁ : (aug k (P k A)).comp (dup k A) = AlgHom.id k (P k A) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [aug, dup]
  have h₂ : (step (aug k A)).comp (dup k A) = AlgHom.id k (P k A) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [aug, dup, step]
  exact ⟨DFunLike.congr_fun h₁ x, DFunLike.congr_fun h₂ x⟩

private lemma natural (f : A →ₐ[k] B) (x : P k A) :
    aug k B (step f x) = f (aug k A x) := by
  have h : (aug k B).comp (step f) = f.comp (aug k A) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [aug, step]
  exact DFunLike.congr_fun h x

end FatPoint

open FatPoint

theorem OMA.solution : type_of% @OMA.S_mo_510493_c2.main := by
  intro k _ n r A ε a b s d₀ d₁ d₂ s₀ s₁
  have he : ∀ x, ε (a x) = ε (b x) := fun x => (natural ε x).symm
  have ha : ∀ x, a (d₁ x) = a (d₀ x) := natural a
  have hb : ∀ x, a (d₂ x) = b (d₀ x) := natural b
  have hc : b.comp d₂ = b.comp d₁ := by
    apply MvPolynomial.algHom_ext
    intro i
    change step ε (step b (X i)) = step ε (step a (X i))
    simp only [step, rename_X, he]
  have hs : d₂.comp s₀ = s.comp b := by
    apply MvPolynomial.algHom_ext
    intro i
    change step b (dup k _ (X i)) = dup k _ (step ε (X i))
    simp [step, dup, b]
  have ht : d₁.comp s₁ = AlgHom.id k _ := by
    apply MvPolynomial.algHom_ext
    intro i
    change step a (step s (X i)) = X i
    simp only [step, rename_X, show a (s i) = i from (counit i).1]
  have hu : d₂.comp s₁ = AlgHom.id k _ := by
    apply MvPolynomial.algHom_ext
    intro i
    change step b (step s (X i)) = X i
    simp only [step, rename_X, show b (s i) = i from (counit i).2]
  have hv : s₀.comp s = s₁.comp s := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [s₀, s₁, s, step, dup]
  refine ⟨fun x => ⟨X x, by simp [ε, aug]⟩, he, counit, ?_, ?_, DFunLike.congr_fun hv, ?_, ?_⟩
  · exact fun x => ⟨ha x, hb x, DFunLike.congr_fun hc x⟩
  · intro x
    exact ⟨(counit x).1, (counit x).2, DFunLike.congr_fun hs x, natural s x,
      DFunLike.congr_fun ht x, DFunLike.congr_fun hu x⟩
  · intro x
    constructor
    · intro hx
      exact ⟨X x - X (0 : P k A), by simp [b, step, hx], by simp [a, aug]⟩
    · rintro ⟨y, hy, rfl⟩
      rw [he, hy, map_zero]
  · intro y
    constructor
    · rintro ⟨hy, hy'⟩
      exact ⟨X y - X (0 : P k (P k A)), by simp [d₁, step, hy],
        by simp [d₂, step, hy'], by simp [d₀, aug]⟩
    · rintro ⟨z, hz, hz', rfl⟩
      rw [← ha, ← hb, hz, hz', map_zero]
      exact ⟨rfl, rfl⟩
