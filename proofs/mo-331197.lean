import OMAStatements.S_mo_331197
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_331197

open Classical in
theorem OMA.helper_llp_331197 {A B X Y : Type} (i : A → B) (p : X → Y)
    (hi : Function.Injective i) (hp : Function.Surjective p) : HasLLP i p := by
  intro u v huv
  refine ⟨fun b => if h : ∃ a, i a = b then u (Classical.choose h)
    else Classical.choose (hp (v b)), ?_, ?_⟩
  · funext a
    have h : ∃ a', i a' = i a := ⟨a, rfl⟩
    simp only [Function.comp_apply, dif_pos h]
    rw [hi (Classical.choose_spec h)]
  · funext b
    simp only [Function.comp_apply]
    split_ifs with h
    · have e := congrFun huv (Classical.choose h)
      simp only [Function.comp_apply] at e
      rw [e, Classical.choose_spec h]
    · exact Classical.choose_spec (hp (v b))

theorem OMA.solution : type_of% @OMA.S_mo_331197.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A B i
    constructor
    · intro hi X Y p hp
      exact OMA.helper_llp_331197 i p hi hp
    · intro h
      rcases isEmpty_or_nonempty A with hA | ⟨⟨a0⟩⟩
      · intro a; exact isEmptyElim a
      obtain ⟨l, hl, -⟩ := h A PUnit (fun _ => PUnit.unit) (fun _ => ⟨a0, rfl⟩) id
        (fun _ => PUnit.unit) rfl
      intro a b hab
      have e1 := congrFun hl a
      have e2 := congrFun hl b
      simp only [Function.comp_apply, id] at e1 e2
      rw [← e1, ← e2, hab]
  · intro X Y p
    constructor
    · intro hp A B i hi
      exact OMA.helper_llp_331197 i p hi hp
    · intro h y
      obtain ⟨l, -, hl⟩ := h PEmpty PUnit PEmpty.elim (fun e => PEmpty.elim e)
        PEmpty.elim (fun _ => y) (funext fun e => PEmpty.elim e)
      exact ⟨l PUnit.unit, congrFun hl PUnit.unit⟩
  · intro X Y f
    refine ⟨X ⊕ Y, Sum.inl, Sum.elim f id, Sum.inl_injective, fun y => ⟨Sum.inr y, rfl⟩, ?_⟩
    funext x
    rfl
