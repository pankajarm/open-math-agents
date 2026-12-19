import OMAStatements.S_mo_375806
import Mathlib
-- Credit: @pankajarm

namespace OMA.P375806
open OMA.S_mo_375806

theorem perm_ext {A : Type} (p q : Perm A) (h : p.f = q.f) : p = q := by
  have hinv : p.inv = q.inv := by
    funext a
    calc p.inv a = p.inv (q.f (q.inv a)) := by rw [q.right]
      _ = p.inv (p.f (q.inv a)) := by rw [h]
      _ = q.inv a := p.left _
  cases p; cases q
  simp only at h hinv
  subst h hinv
  rfl

def invP {A : Type} (g : Perm A) : Perm A := ⟨g.inv, g.f, g.right, g.left⟩

def liftP {A : Type} (g : Perm A) : Perm (Perm A) where
  f p := compose g p
  inv p := compose (invP g) p
  left p := perm_ext _ _ (by funext x; exact g.left (p.f x))
  right p := perm_ext _ _ (by funext x; exact g.right (p.f x))

def liftD {C : Atlas} {A : Type} (F : Descent C A) : Descent C (Perm A) where
  step r := liftP (F.step r)
  locally r := C.enlarge r _ _ (F.locally r) (fun s hs => by simp only [hs])
  unit u := perm_ext _ _ (by
    funext p
    show compose (F.step (C.diag u)) p = p
    rw [F.unit]
    exact perm_ext _ _ rfl)
  cocycle r s h := perm_ext _ _ (by
    funext p
    show compose (F.step (C.join r s h)) p = compose (F.step s) (compose (F.step r) p)
    rw [F.cocycle]
    exact perm_ext _ _ rfl)

end OMA.P375806

open OMA.S_mo_375806 in
theorem OMA.solution : type_of% @OMA.S_mo_375806.main := by
  intro C n F
  refine ⟨fun p q h => OMA.P375806.perm_ext p q h, OMA.P375806.liftD F, ident,
    fun p => p.f, fun p => p.inv, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; rfl
  · intro p i; exact ⟨p.left i, p.right i⟩
  · intro r p i; rfl
  · intro r p x
    show p.inv ((F.step r).inv ((F.step r).f x)) = p.inv x
    rw [(F.step r).left]
  · intro r p q
    constructor
    · rintro rfl i; rfl
    · intro h
      apply OMA.P375806.perm_ext
      funext i
      exact (h i).symm
