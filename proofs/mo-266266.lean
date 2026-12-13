import OMAStatements.S_mo_266266
import Mathlib
-- Credit: @pankajarm

namespace X216W5E
open OMA.S_mo_266266


def toL {α : Type} : {a b : OneObj α} → Quiver.Path a b → List α
  | _, _, .nil => []
  | _, _, .cons p e => toL p ++ [e]

def fromL {α : Type} (l : List α) : Quiver.Path (OneObj.pt : OneObj α) OneObj.pt :=
  l.foldl (fun p e => p.cons e) Quiver.Path.nil

theorem toL_foldl {α : Type} (l : List α) (p : Quiver.Path (OneObj.pt : OneObj α) OneObj.pt) :
    toL (l.foldl (fun p e => p.cons e) p) = toL p ++ l := by
  induction l generalizing p with
  | nil => simp
  | cons x l ih =>
    rw [List.foldl_cons, ih]
    simp [toL]

theorem toL_fromL {α : Type} (l : List α) : toL (fromL l) = l := by
  unfold fromL; rw [toL_foldl]; simp [toL]

theorem fromL_toL {α : Type} {b : OneObj α} (q : Quiver.Path (OneObj.pt : OneObj α) b) :
    fromL (toL q) = q := by
  induction q with
  | nil => rfl
  | cons p e ih =>
    simp only [toL, fromL, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact congrArg (fun r => Quiver.Path.cons r e) ih

theorem toL_comp {α : Type} {b : OneObj α} (p : Quiver.Path (OneObj.pt : OneObj α) OneObj.pt)
    (q : Quiver.Path (OneObj.pt : OneObj α) b) : toL (p.comp q) = toL p ++ toL q := by
  induction q with
  | nil => simp [toL]
  | cons q e ih => simp [toL, Quiver.Path.comp, ih]

def equivE (α : Type) : Quiver.Path (OneObj.pt : OneObj α) OneObj.pt ≃* FreeMonoid α where
  toFun p := FreeMonoid.ofList (toL p)
  invFun l := fromL (FreeMonoid.toList l)
  left_inv p := by simp [fromL_toL]
  right_inv l := by simp [toL_fromL]
  map_mul' p q := by
    change FreeMonoid.ofList (toL (p.comp q)) = _
    rw [toL_comp]; rfl

end X216W5E

theorem OMA.solution : type_of% @OMA.S_mo_266266.main := by
  intro α
  exact ⟨X216W5E.equivE α, fun a => rfl⟩
