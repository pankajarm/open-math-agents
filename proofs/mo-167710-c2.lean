import OMAStatements.S_mo_167710_c2
import Mathlib.Logic.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Logic.ExistsUnique

open OMA.S_mo_167710_c2

variable {P : ℕ → Type} {μ : P 2}

private theorem forced {A B C : Model P μ} {f : A.X → C.X} {g : B.X → C.X}
    {h : A.X × B.X → C.X} (e : extendsPair A B C f g h) (x : A.X) (y : B.X) :
    h (x,y) = combine C (f x) (g y) := by
  have t := e.1.2 μ (fun i => if i = 0 then (x,B.z) else (A.z,y))
  simpa [prod, combine, apply_ite Prod.fst, apply_ite Prod.snd,
    apply_ite h, A.right, B.left, e.2.1, e.2.2] using t

theorem OMA.solution : type_of% @OMA.S_mo_167710_c2.main := by
  intro P μ C
  have test (e : ∃ h, extendsPair C C C id id h)
      {n} (p : P n) (x y : Fin n → C.X) :
      combine C (C.act p x) (C.act p y) = C.act p (fun i => combine C (x i) (y i)) := by
    obtain ⟨h,he⟩ := e
    have m := he.1.2 p (fun i => (x i,y i))
    change h (C.act p x,C.act p y) = C.act p (fun i => h (x i,y i)) at m
    simpa only [forced he, id] using m
  refine ⟨?_,⟨?_,?_⟩,test⟩
  · intro A B
    refine ⟨⟨rfl,?_⟩,⟨rfl,?_⟩⟩
    · intro n p x
      exact Prod.ext rfl (B.pointed p).symm
    · intro n p y
      exact Prod.ext (A.pointed p).symm rfl
  · intro inter A B f g hf hg
    refine ⟨fun z => combine C (f z.1) (g z.2),⟨⟨?_,?_⟩,?_,?_⟩,?_⟩
    · change combine C (f A.z) (g B.z) = C.z
      rw [hf.1,hg.1]
      exact C.left _
    · intro n p z
      change combine C (f (A.act p (fun i => (z i).1))) (g (B.act p (fun i => (z i).2))) = _
      rw [hf.2,hg.2]
      exact inter p _ _
    · intro x
      change combine C (f x) (g B.z) = f x
      rw [hg.1]
      exact C.right _
    · intro y
      change combine C (f A.z) (g y) = g y
      rw [hf.1]
      exact C.left _
    · intro h he
      funext z
      exact forced he z.1 z.2
  · intro u
    have hi : morph C C id := ⟨rfl, fun _ _ => rfl⟩
    intro n p x y
    exact test (u C C id id hi hi).exists p x y
