import OMAStatements.S_mo_119311
import Mathlib

open FirstOrder FirstOrder.Language in
theorem OMA.solution : type_of% @OMA.S_mo_119311.main := by
  let L : FirstOrder.Language.{0, 0} := Language.constantsOn Unit
  let c : L.Constants := ()
  let φ : L.Formula Unit :=
    BoundedFormula.not (Term.equal (Language.Term.var () : L.Term Unit)
      (Constants.term c))
  refine ⟨L, φ, fun n => Language.constantsOn.structure (fun _ => n + 1), ?_, ?_⟩
  · intro n k hk
    simp only [φ, Formula.realize_not, Formula.realize_equal, Term.realize_var]
    intro h
    have : k = n + 1 := h
    omega
  · rintro ⟨N, hN, S, h⟩
    have := h (@Term.realize L N S Unit (fun _ => Classical.choice hN) (Constants.term c))
    simp only [φ, Formula.realize_not, Formula.realize_equal, Term.realize_var, Term.realize_constants] at this
    exact this trivial

