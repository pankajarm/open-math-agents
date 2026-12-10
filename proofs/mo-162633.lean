import OMAStatements.S_mo_162633
import Mathlib

namespace OMA.W162633

inductive DD | c | a | b | z | w | x | y
  deriving DecidableEq

instance : Fintype DD :=
  ⟨{DD.c, DD.a, DD.b, DD.z, DD.w, DD.x, DD.y}, fun u => by cases u <;> decide⟩

def DD.leb : DD → DD → Bool
  | .c, .w => false
  | .c, _ => true
  | .a, .a => true
  | .a, .x => true
  | .b, .b => true
  | .b, .y => true
  | .z, .z => true
  | .z, .x => true
  | .z, .y => true
  | .w, .w => true
  | .w, .x => true
  | .w, .y => true
  | .x, .x => true
  | .y, .y => true
  | _, _ => false

instance : Preorder DD where
  le u v := DD.leb u v = true
  le_refl := by decide
  le_trans := by decide

instance (u v : DD) : Decidable (u ≤ v) := inferInstanceAs (Decidable (DD.leb u v = true))

inductive FF | z | w | x | y
  deriving DecidableEq

instance : Fintype FF :=
  ⟨{FF.z, FF.w, FF.x, FF.y}, fun u => by cases u <;> decide⟩

def FF.toD : FF → DD
  | .z => .z
  | .w => .w
  | .x => .x
  | .y => .y

instance : Preorder FF where
  le u v := u.toD ≤ v.toD
  le_refl u := le_refl u.toD
  le_trans _ _ _ h1 h2 := le_trans h1 h2

instance (u v : FF) : Decidable (u ≤ v) := inferInstanceAs (Decidable (u.toD ≤ v.toD))

def iF : CategoryTheory.Functor FF DD := Monotone.functor (f := FF.toD) (fun _ _ h => h)

instance : iF.Full where
  map_surjective f := ⟨CategoryTheory.homOfLE (CategoryTheory.leOfHom f), Subsingleton.elim _ _⟩

instance : iF.Faithful where
  map_injective _ := Subsingleton.elim _ _

open CategoryTheory CategoryTheory.Limits

abbrev CC := Comma (𝟭 DD) iF

instance (A B : CC) : Subsingleton (A ⟶ B) :=
  ⟨fun _ _ => Comma.hom_ext _ _ (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩

def L : CC := ⟨DD.a, FF.x, homOfLE (by decide)⟩
def R : CC := ⟨DD.b, FF.y, homOfLE (by decide)⟩
def M : CC := ⟨DD.c, FF.z, homOfLE (by decide)⟩

def fan : BinaryFan L R :=
  BinaryFan.mk (P := M) ⟨homOfLE (by decide), homOfLE (by decide), Subsingleton.elim _ _⟩
    ⟨homOfLE (by decide), homOfLE (by decide), Subsingleton.elim _ _⟩

theorem key1 : ∀ d : DD, d ≤ DD.a → d ≤ DD.b → d ≤ DD.c := by decide
theorem key2 : ∀ (d : DD) (f : FF), d ≤ DD.a → d ≤ DD.b → d ≤ f.toD → f ≤ FF.x → f ≤ FF.y →
    f ≤ FF.z := by decide

def fanLim : IsLimit fan :=
  BinaryFan.IsLimit.mk _
    (fun {T} f g => ⟨homOfLE (key1 T.left (leOfHom f.left) (leOfHom g.left)),
      homOfLE (key2 T.left T.right (leOfHom f.left) (leOfHom g.left) (leOfHom T.hom)
        (leOfHom f.right) (leOfHom g.right)), Subsingleton.elim _ _⟩)
    (fun _ _ => Subsingleton.elim _ _) (fun _ _ => Subsingleton.elim _ _)
    (fun _ _ _ _ _ => Subsingleton.elim _ _)

theorem not_pres : ¬ PreservesFiniteLimits (Comma.snd (𝟭 DD) iF) := by
  intro hp
  have hl := isLimitOfPreserves (Comma.snd (𝟭 DD) iF) fanLim
  let s : Cone (pair L R ⋙ Comma.snd (𝟭 DD) iF) :=
    { pt := FF.w
      π := { app := fun j => match j with
                | ⟨WalkingPair.left⟩ => homOfLE (show FF.w ≤ FF.x by decide)
                | ⟨WalkingPair.right⟩ => homOfLE (show FF.w ≤ FF.y by decide)
             naturality := fun _ _ _ => Subsingleton.elim _ _ } }
  have h := leOfHom (hl.lift s)
  exact absurd h (by decide)

end OMA.W162633

theorem OMA.solution : type_of% @OMA.S_mo_162633.main := by
  intro h
  exact OMA.W162633.not_pres (h _ _ _ (CategoryTheory.Functor.id _) OMA.W162633.iF inferInstance
    inferInstance inferInstance)

