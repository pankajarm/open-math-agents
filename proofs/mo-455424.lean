import OMAStatements.S_mo_455424
import Mathlib

namespace OMA.W267_455424
open OMA.S_mo_455424

def mkF (X : Type) (x0 : X) (act : (ℕ → ℕ) → X → X) : Maps X :=
  fun {A B} f => match A, B, f with
    | .unit, .unit, _ => fun _ => ()
    | .unit, .nat, f => fun _ => act (fun _ => f ()) x0
    | .nat, .unit, _ => fun _ => ()
    | .nat, .nat, f => act f

theorem const_eq (X : Type) (act : (ℕ → ℕ) → X → X)
    (hc : ∀ f g, act (g ∘ f) = act g ∘ act f)
    (hb : Function.Bijective (fun x => (act fstCode x, act sndCode x)))
    (c : ℕ) (x y : X) : act (fun _ => c) x = act (fun _ => c) y := by
  obtain ⟨z, hz⟩ := hb.2 (x, y)
  simp only [Prod.mk.injEq] at hz
  rw [← hz.1, ← hz.2]
  have h1 := congrFun (hc fstCode (fun _ => c)) z
  have h2 := congrFun (hc sndCode (fun _ => c)) z
  simp only [Function.comp_def, Function.comp_apply] at h1 h2
  rw [← h1, ← h2]

theorem sol : type_of% @OMA.S_mo_455424.main := by
  intro X act
  constructor
  · rintro ⟨F, ⟨⟨h1, h2, h3⟩, hF⟩, -⟩
    subst hF
    refine ⟨⟨F (A := .unit) (B := .nat) (fun _ => 0) ()⟩, h1 .nat, ?_, h3⟩
    intro f g
    exact h2 .nat .nat .nat f g
  · rintro ⟨⟨x0⟩, hid, hc, hb⟩
    have hk := const_eq X act hc hb
    refine ⟨mkF X x0 act, ⟨⟨?_, ?_, ?_⟩, rfl⟩, ?_⟩
    · intro A
      cases A
      · rfl
      · exact hid
    · intro A B C f g
      cases A <;> cases B <;> cases C
      · rfl
      · rfl
      · rfl
      · funext u
        show act (fun _ => g (f ())) x0 = act g (act (fun _ => f ()) x0)
        rw [← Function.comp_apply (f := act g), ← hc]
        rfl
      · rfl
      · funext u
        show act (fun x => g (f x)) u = act (fun _ => g ()) x0
        exact hk (g ()) u x0
      · rfl
      · exact hc f g
    · exact hb
    · rintro F ⟨⟨h1, h2, h3⟩, hF⟩
      have key : ∀ A B (f : source A → source B), F (A := A) (B := B) f = mkF X x0 act f := by
        intro A B f
        cases A <;> cases B
        · funext u; rfl
        · funext u
          have h := congrFun (h2 .nat .unit .nat (fun _ => ()) f) x0
          have e : F (A := .nat) (B := .nat) (f ∘ fun _ => ()) x0 = act (fun _ => f ()) x0 := by
            rw [hF]; rfl
          show F (A := .unit) (B := .nat) f u = act (fun _ => f ()) x0
          have hu : F (A := .nat) (B := .unit) (fun _ => ()) x0 = u := rfl
          rw [← e, ← hu]
          exact h.symm
        · funext u; rfl
        · rw [hF]; rfl
      funext A B f
      exact key A B f

end OMA.W267_455424

theorem OMA.solution : type_of% @OMA.S_mo_455424.main := OMA.W267_455424.sol

