import OMAStatements.S_arxiv_2511_06984_c2
import Mathlib.Data.Real.Basic
import Mathlib.Logic.ExistsUnique
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open OMA.S_arxiv_2511_06984_c2

private noncomputable def recover (x : Params) : Params :=
  (60*x.1,-20*x.2.1,720*(x.2.2 - 1440*x.1^3 + 21*x.1*x.2.1))

theorem OMA.solution : type_of% @OMA.S_arxiv_2511_06984_c2.main := by
  have left (p : Params) : recover (jet p) = p := by
    apply Prod.ext
    · dsimp [recover,jet,a]
      ring
    · apply Prod.ext <;> dsimp [recover,jet,a,b] <;> ring
  have right (p : Params) : jet (recover p) = p := by
    apply Prod.ext
    · dsimp [recover,jet,a]
      ring
    · apply Prod.ext <;> dsimp [recover,jet,a,b] <;> ring
  have inj : Function.Injective jet := by
    intro p q e
    exact (left p).symm.trans ((congrArg recover e).trans (left q))
  refine ⟨⟨inj,fun x => ⟨recover x, right x⟩⟩,?_⟩
  intro f g
  constructor
  · rintro ⟨p,⟨rfl,rfl⟩,_⟩
    constructor <;> intro u <;> dsimp [a,b] <;> ring
  · intro h
    let p := recover (f 0,f 1 - f 0,g 0)
    have fa : a p = f := by
      funext u
      rw [h.1 u]
      dsimp [p,recover,a]
      ring
    have gb : b p = g := by
      funext u
      have s := h.2 u
      rw [h.1 (-u)] at s
      dsimp [p,recover,b]
      linarith
    refine ⟨p,⟨fa,gb⟩,?_⟩
    rintro q ⟨h₁,h₂⟩
    apply inj
    unfold jet
    rw [fa,gb,h₁,h₂]
