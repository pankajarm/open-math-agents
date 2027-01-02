import OMAStatements.S_arxiv_2610_25732_c2
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Module.Pi
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2610_25732_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_25732_c2.main := by
  intro F C _ _ n u a b f hf hn df
  have der : orderAt df n := by
    refine ⟨mul_ne_zero hn hf.1,?_⟩
    intro j hj
    dsimp [df]
    rw [hf.2 (j+1) (by omega),mul_zero]
  refine ⟨der,?_,?_,?_,?_⟩
  · intro x
    constructor
    · intro h
      exact congrArg (fun z : Sheets C n u b => (z 0).1) h
    · intro h
      funext i
      simp [specMap,h]
  · rintro ⟨v,w⟩
    let p : Vec C u × Vec C b := (0,v)
    refine ⟨Fin.cases p (fun i => w i + p),?_⟩
    apply Prod.ext
    · simp [residue,p]
    · funext i
      simp [residue]
  · intro y z
    constructor
    · intro eq
      have h : (y 0).2 = (z 0).2 := congrArg Prod.fst eq
      have h0 : y 0 - z 0 = ((y 0).1 - (z 0).1, (0 : Vec C b)) := by
        apply Prod.ext
        · rfl
        · exact sub_eq_zero.mpr h
      refine ⟨((y 0).1 - (z 0).1, 0),?_⟩
      funext i
      refine Fin.cases h0 (fun j => ?_) i
      have t : y j.succ - y 0 = z j.succ - z 0 :=
        congrFun (congrArg Prod.snd eq) j
      change y j.succ - z j.succ = _
      calc
        _ = (y j.succ - y 0) - (z j.succ - z 0) + (y 0 - z 0) := by abel
        _ = _ := by rw [t,sub_self,zero_add]; exact h0
    · rintro ⟨x,e⟩
      have y' : y = specMap n b x + z := sub_eq_iff_eq_add.mp e
      rw [y']
      apply Prod.ext
      · simp [residue,specMap]
      · funext i
        dsimp [residue,specMap]
        abel
  · intro m hm r k
    have mn : m = n := by
      rcases lt_trichotomy m n with h|h|h
      · exact (hm.1 (der.2 _ h)).elim
      · exact h
      · exact (der.1 (hm.2 _ h)).elim
    rw [mn]
    dsimp [r,k]
    ring
