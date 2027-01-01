import OMAStatements.S_mo_394853_c2
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open OMA.S_mo_394853_c2

private theorem mixedCAR (v w : Mode) (ψ : Fock) (a b : Bool) :
    anti (annihilate v) (create w) ψ a b =
      (star (v false) * w false + star (v true) * w true) * ψ a b := by
  cases a <;> cases b <;> simp [anti,annihilate,create,parity] <;> ring

private theorem createCAR (v w : Mode) (ψ : Fock) (a b : Bool) :
    anti (create v) (create w) ψ a b = 0 := by
  cases a <;> cases b <;> simp [anti,create,parity] <;> ring

private theorem destroyCAR (v w : Mode) (ψ : Fock) (a b : Bool) :
    anti (annihilate v) (annihilate w) ψ a b = 0 := by
  cases a <;> cases b <;> simp [anti,annihilate,parity] <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_394853_c2.main := by
  constructor
  · intro v w ψ a b
    exact ⟨createCAR v w ψ a b, destroyCAR v w ψ a b, mixedCAR v w ψ a b⟩
  · refine ⟨fun a => if a then 0 else 1, fun b => if b then 1 else 0, ?_⟩
    norm_num [anti,plain,vacuum]
