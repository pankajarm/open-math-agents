import OMAStatements.S_mo_259820_c2
import Mathlib.Order.Basic

open OMA.S_mo_259820_c2

theorem OMA.solution : type_of% @OMA.S_mo_259820_c2.main := by
  intro L _ wf reg f hall
  obtain ⟨A,hA,st⟩ := hall
  let cut := fun i => Classical.choose (st i)
  let color := fun i => f i (cut i)
  have hc : ∃ c : Bool, ∀ b, ∃ j, b < j ∧ A j ∧ color j = c := by
    by_cases h : ∀ b, ∃ j, b < j ∧ A j ∧ color j = true
    · exact ⟨true,h⟩
    obtain ⟨b,hb⟩ := not_forall.mp h
    refine ⟨false,?_⟩
    intro a
    obtain ⟨j,hj,hjA⟩ := hA (max a b)
    refine ⟨j,lt_of_le_of_lt (le_max_left _ _) hj,hjA,?_⟩
    cases e : color j with
    | false => rfl
    | true => exact False.elim (hb ⟨j,lt_of_le_of_lt (le_max_right _ _) hj,hjA,e⟩)
  obtain ⟨c,hc⟩ := hc
  have step (j : L) (v : ∀ i : L, i < j → L) :
      ∃ x, j < x ∧ A x ∧ color x = c ∧ ∀ i h, v i h < x ∧ cut (v i h) < x := by
    obtain ⟨b,hb⟩ := reg j (fun i h => max (v i h) (cut (v i h)))
    obtain ⟨x,hx,ha,hcol⟩ := hc (max j b)
    refine ⟨x,lt_of_le_of_lt (le_max_left _ _) hx,ha,hcol,?_⟩
    intro i h
    have hlt := lt_trans (hb i h) (lt_of_le_of_lt (le_max_right _ _) hx)
    exact ⟨lt_of_le_of_lt (le_max_left _ _) hlt,lt_of_le_of_lt (le_max_right _ _) hlt⟩
  let F := fun j v => Classical.choose (step j v)
  let g := wf.fix (C := fun _ => L) F
  have spec (j : L) :
      j < g j ∧ A (g j) ∧ color (g j) = c ∧ ∀ i, i < j → g i < g j ∧ cut (g i) < g j := by
    have e : g j = F j (fun i _ => g i) := wf.fix_eq (C := fun _ => L) F j
    rw [e]
    exact Classical.choose_spec (step j (fun i _ => g i))
  refine ⟨g,c,fun i => (spec i).1,?_⟩
  intro i j hi
  obtain ⟨hij,hcut⟩ := (spec j).2.2.2 i hi
  have ht := (Classical.choose_spec (st (g i))).2 (g j) (spec j).2.1 hcut
  exact ⟨hij,ht.trans (spec i).2.2.1⟩
