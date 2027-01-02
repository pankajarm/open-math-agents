import OMAStatements.S_mo_354473_c2
import Mathlib.Tactic.Abel

open OMA.S_mo_354473_c2 CategoryTheory

variable {V A : Type} [Quiver.{0} V] [AddCommGroup A]

private def total (u : Edges V A) {x : V} : ∀ {y : V}, Quiver.Path x y → A
  | _, .nil => 0
  | _, .cons p e => total u p + u _ _ e

private theorem splitTotal (u : Edges V A) {x y w : V}
    (p : Quiver.Path x y) (q : Quiver.Path y w) :
    total u (p.comp q) = total u p + total u q := by
  induction q with
  | nil => simp [total]
  | cons q e ih => rw [Quiver.Path.comp_cons, total, ih, total, add_assoc]

private theorem recover (z : cocycles V A) {x y : V} (p : Quiver.Path x y) :
    z.val x y p = total (edgeValues V A z) p := by
  induction p with
  | nil =>
    have h := z.property x x x .nil .nil
    rw [Quiver.Path.comp_nil] at h
    exact (add_left_cancel ((add_zero _).trans h)).symm
  | @cons y w p e ih =>
    have h := z.property x y w p e.toPath
    rw [ih] at h
    exact h

theorem OMA.solution : type_of% @OMA.S_mo_354473_c2.main := by
  intro V _
  constructor
  · intro W _
    constructor
    · intro F G h
      change Paths.lift F = Paths.lift G at h
      rw [← Paths.lift_spec F, h, Paths.lift_spec]
    · intro Φ
      exact ⟨Paths.of V ⋙q Φ.toPrefunctor, (Paths.lift_unique _ Φ rfl).symm⟩
  intro A _
  constructor
  · constructor
    · intro z w h
      apply Subtype.ext
      funext x y p
      rw [recover z p, recover w p, h]
    · intro u
      refine ⟨⟨fun _ _ p => total u p, fun _ _ _ p q => splitTotal u p q⟩, ?_⟩
      funext x y e
      exact zero_add (u x y e)
  intro z f
  constructor
  · exact fun h x y e => h x y e.toPath
  intro h x y p
  induction p with
  | nil => rw [recover z, total, sub_self]
  | @cons y w p e ih =>
    change z.val x w (p.comp e.toPath) = _
    rw [z.property x y w p e.toPath, ih]
    change (f y - f x) + edgeValues V A z y w e = _
    rw [h]
    abel
