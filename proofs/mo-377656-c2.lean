import OMAStatements.S_mo_377656_c2
import Mathlib.Init

open OMA.S_mo_377656_c2

theorem OMA.solution : type_of% @OMA.S_mo_377656_c2.main := by
  intro K X k0 P sep U h np
  classical
  let good := fun k x => P k x ↔ U (P k)
  have each (k : K) : U (good k) := by
    rcases h.decide (P k) with yes | no
    · exact h.up _ _ yes (fun _ a => ⟨fun _ => yes, fun _ => a⟩)
    · have bad : ¬ U (P k) := by
        intro y
        exact h.proper (h.up _ _ (h.both _ _ y no) (fun _ a => a.2 a.1))
      exact h.up _ _ no (fun _ a =>
        ⟨fun b => False.elim (a b), fun b => False.elim (bad b)⟩)
  let miss := fun x => ∃ k, ¬ good k x
  have large : U miss := by
    by_cases ex : ∃ y, ∀ k, good k y
    · obtain ⟨y, hy⟩ := ex
      apply h.up _ _ (np y)
      intro x ne
      apply Classical.byContradiction
      intro w
      apply ne
      apply sep
      intro k
      have hx : good k x := Classical.byContradiction (fun b => w ⟨k,b⟩)
      exact hx.trans (hy k).symm
    · apply h.up _ _ (each k0)
      intro x _
      exact Classical.byContradiction (fun w =>
        ex ⟨x, fun k => Classical.byContradiction (fun b => w ⟨k,b⟩)⟩)
  let f : X → K := fun x => if hm : miss x then Classical.choose hm else k0
  have opposite (x : X) (hm : miss x) : ¬ good (f x) x := by
    dsimp [f]
    rw [dif_pos hm]
    exact Classical.choose_spec hm
  refine ⟨f, ?_, ?_⟩
  · constructor
    · exact h.proper
    · intro p q a b
      exact h.up _ (fun x => q (f x)) a (fun x => b (f x))
    · intro p q a b
      exact h.both (fun x => p (f x)) (fun x => q (f x)) a b
    · intro p
      exact h.decide (fun x => p (f x))
    · intro J s p a
      exact h.inter s (fun j x => p j (f x)) a
  · intro J s g
    have allgood := h.inter s (fun j => good (g j)) (fun j => each (g j))
    apply h.up _ _ (h.both _ _ large allgood)
    intro x hx j eq
    apply opposite x hx.1
    rw [eq]
    exact hx.2 j
