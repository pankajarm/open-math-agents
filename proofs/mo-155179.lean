import OMAStatements.S_mo_155179
import Mathlib

-- Credit: @pankajarm

universe u

theorem OMA.r81w1_uniq {A : Type u} [AddCommGroup A] (e : A) (S : Set (A →+ A))
    (hS : ∀ a : A, ∃ f ∈ S, f e = a) (g g' : A →+ A)
    (hg : ∀ f ∈ S, Function.Commute f g) (hg' : ∀ f ∈ S, Function.Commute f g')
    (h : g e = g' e) : g = g' := by
  ext a
  obtain ⟨f, hf, rfl⟩ := hS a
  rw [← (hg f hf) e, ← (hg' f hf) e, h]

theorem OMA.r81w1_pot_aux (A : Type u) [AddCommGroup A] (e : A) :
    OMA.S_mo_155179.Potential e ↔ ∃ S : Set (A →+ A),
      (∀ a : A, ∃ f ∈ S, f e = a) ∧
      (∀ b : A, ∃ g : A →+ A, g e = b ∧ ∀ f ∈ S, Function.Commute f g) := by
  constructor
  · rintro ⟨m, hass, hl, hr, he1, he2⟩
    let L : A → (A →+ A) := fun a => AddMonoidHom.mk' (fun x => m a x) (hr a)
    let R : A → (A →+ A) := fun b => AddMonoidHom.mk' (fun x => m x b) (fun x y => hl x y b)
    refine ⟨Set.range L, fun a => ⟨L a, ⟨a, rfl⟩, he2 a⟩, fun b => ⟨R b, he1 b, ?_⟩⟩
    rintro _ ⟨a, rfl⟩ x
    show m a (m x b) = m (m a x) b
    rw [hass]
  · rintro ⟨S, hS, hC⟩
    choose G hGe hGc using hC
    have U := OMA.r81w1_uniq e S hS
    have hcomp : ∀ a b, G (G a b) = (G a).comp (G b) := by
      intro a b
      refine U _ _ (hGc _) (fun f hf x => ?_) (by simp [hGe])
      simp only [AddMonoidHom.coe_comp, Function.comp_apply]
      rw [(hGc a f hf) (G b x), (hGc b f hf) x]
    have hadd : ∀ a b, G (a + b) = G a + G b := by
      intro a b
      refine U _ _ (hGc _) (fun f hf x => ?_) (by simp [hGe])
      simp only [AddMonoidHom.add_apply, map_add]
      rw [(hGc a f hf) x, (hGc b f hf) x]
    have hid : G e = AddMonoidHom.id A := by
      refine U _ _ (hGc _) (fun f hf x => rfl) (by simp [hGe])
    refine ⟨fun a b => G a b, fun a b c => ?_, fun a b c => ?_, fun a b c => ?_,
      fun a => ?_, fun a => ?_⟩
    · show G (G a b) c = G a (G b c)
      rw [hcomp]; rfl
    · show G (a + b) c = G a c + G b c
      rw [hadd]; rfl
    · exact map_add _ _ _
    · show G e a = a
      rw [hid]; rfl
    · exact hGe a

theorem OMA.r81w1_pot_all : ∀ (A : Type u) [AddCommGroup A], (∃ u : A, OMA.S_mo_155179.Potential u) →
    ∀ e : A, OMA.S_mo_155179.Potential e ↔ ∃ S : Set (A →+ A),
      (∀ a : A, ∃ f ∈ S, f e = a) ∧
      (∀ b : A, ∃ g : A →+ A, g e = b ∧ ∀ f ∈ S, Function.Commute f g) :=
  fun A _ _ e => OMA.r81w1_pot_aux A e

theorem OMA.solution : type_of% @OMA.S_mo_155179.main := OMA.r81w1_pot_all
