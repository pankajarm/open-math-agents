import OMAStatements.S_mo_351575

namespace OMA.S_mo_351575.Sol1

open FirstOrder FirstOrder.Language

theorem tarski (L : FirstOrder.Language.{0, 0}) (M : Type*) [L.Structure M] (n : ℕ)
    (code : L.Formula (Fin (n + 1)) → M) (q : Fin n → M) :
    ¬ ∃ ψ : L.Formula (Fin (n + 2)), ∀ (φ : L.Formula (Fin (n + 1))) (a : M),
      ψ.Realize (Fin.cons (code φ) (Fin.cons a q : Fin (n + 1) → M) : Fin (n + 2) → M) ↔
        φ.Realize (Fin.cons a q : Fin (n + 1) → M) := by
  rintro ⟨ψ, hψ⟩
  let f : Fin (n + 2) → Fin (n + 1) := Fin.cons 0 id
  let φ : L.Formula (Fin (n + 1)) := (ψ.relabel f).not
  have h := hψ φ (code φ)
  have e : ((Fin.cons (code φ) q : Fin (n + 1) → M) ∘ f) =
      (Fin.cons (code φ) (Fin.cons (code φ) q : Fin (n + 1) → M) : Fin (n + 2) → M) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · rfl
  have h2 : φ.Realize (Fin.cons (code φ) q : Fin (n + 1) → M) ↔
      ¬ ψ.Realize (Fin.cons (code φ) (Fin.cons (code φ) q : Fin (n + 1) → M) : Fin (n + 2) → M) := by
    simp only [φ, Formula.realize_not, Formula.realize_relabel, e]
  rw [h2] at h
  tauto

end OMA.S_mo_351575.Sol1

open OMA.S_mo_351575.Sol1 in
theorem OMA.solution : type_of% @OMA.S_mo_351575.main := by
  refine ⟨fun L M _ n code q => tarski L M n code q, ?_, ?_,
    fun n code q => tarski OMA.S_mo_351575.setLang ZFSet.{0} n code q⟩
  · intro L M _ n code hinj
    refine ⟨fun c v => ∃ φ, code φ = c ∧ φ.Realize v, ?_⟩
    intro φ v
    constructor
    · rintro ⟨φ', h1, h2⟩
      rw [hinj h1] at h2
      exact h2
    · intro h
      exact ⟨φ, rfl, h⟩
  · intro L M _ n code S hS q
    rintro ⟨θ, hθ⟩
    have h1 := hθ (code θ)
    rw [hS] at h1
    tauto
