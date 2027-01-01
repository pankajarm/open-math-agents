import OMAStatements.S_mo_392856_c2
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Ring.Int.Defs

open OMA.S_mo_392856_c2

theorem OMA.solution : type_of% @OMA.S_mo_392856_c2.main := by
  intro G A ig ia F d T _anti _filtered dd one mul commute stable r _hr
  let push (g : G) (p : ℤ) (x : cycles F d r p) : cycles F d r p :=
    ⟨T g x.val, stable g p x.val x.property.1,
      by rw [commute]; exact stable g _ _ x.property.2⟩
  let step (p : ℤ) (x : cycles F d r p) : cycles F d r (p+r) :=
    ⟨d x.val, x.property.2, by rw [dd]; exact (F _).zero_mem⟩
  have hp (g : G) (p : ℤ) (x y : cycles F d r p) (h : related F d r p x y) :
      cls (push g p x) = cls (push g p y) := by
    apply Quot.sound
    obtain ⟨a, ha, b, hb, hxy⟩ := h
    refine ⟨T g a, stable g _ _ ha, T g b, stable g _ _ hb, ?_⟩
    change T g x.val - T g y.val = T g a + d (T g b)
    rw [← map_sub, hxy, map_add, commute]
  have hs (p : ℤ) (x y : cycles F d r p) (h : related F d r p x y) :
      cls (step p x) = cls (step p y) := by
    apply Quot.sound
    obtain ⟨a, ha, b, _, hxy⟩ := h
    refine ⟨0, (F _).zero_mem, a, by simpa using ha, ?_⟩
    change d x.val - d y.val = 0 + d a
    rw [← map_sub, hxy, map_add, dd, add_zero, zero_add]
  let act (g : G) (p : ℤ) : page F d r p → page F d r p :=
    Quot.lift (fun x => cls (push g p x)) (hp g p)
  let D (p : ℤ) : page F d r p → page F d r (p+r) :=
    Quot.lift (fun x => cls (step p x)) (hs p)
  refine ⟨act, D, fun g p x => ⟨push g p x, rfl, rfl⟩,
    fun p x => ⟨step p x, rfl, rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro p z
    refine Quot.inductionOn z ?_
    intro x
    exact congrArg cls (show push 1 p x = x from Subtype.ext (one x.val))
  · intro g h p z
    refine Quot.inductionOn z ?_
    intro x
    exact congrArg cls (show push (g*h) p x = push g p (push h p x) from
      Subtype.ext (mul g h x.val))
  · intro g p z
    refine Quot.inductionOn z ?_
    intro x
    exact congrArg cls (show step p (push g p x) = push g (p+r) (step p x) from
      Subtype.ext (commute g x.val))
  · intro p z
    refine Quot.inductionOn z ?_
    intro x
    exact ⟨step (p+r) (step p x), dd x.val, rfl⟩
