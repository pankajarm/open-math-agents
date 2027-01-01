import OMAStatements.S_mo_482041_c2
import Mathlib

namespace MO482041C2

open OMA.S_mo_482041_c2 Function

theorem centre (η : ∀ n, Hom n n) (h : ∀ m n (f : Hom m n), comp (η n) f = comp f (η m)) (n : ℕ) :
    η n = idHom n := by
  apply Subtype.ext
  funext k
  let p : Hom 0 n := ⟨fun _ => k, fun _ _ _ => dvd_refl _⟩
  have := congrArg (fun q : Hom 0 n => q.val 0) (h 0 n p)
  simpa [OMA.S_mo_482041_c2.comp, p, idHom] using this

theorem per_le {α β : Type} [Finite α] [Finite β] (f : α → β) (g : β → α) :
    (periodicPts (g ∘ f)).ncard ≤ (periodicPts (f ∘ g)).ncard := by
  have hs : Semiconj f (g ∘ f) (f ∘ g) := fun _ => rfl
  apply Set.ncard_le_ncard_of_injOn f
  · intro x hx
    obtain ⟨n, hn, hx⟩ := hx
    exact ⟨n, hn, hx.map hs⟩
  · exact (bijOn_periodicPts (f := g ∘ f)).injOn.of_comp

theorem per_eq {α β : Type} [Finite α] [Finite β] (f : α → β) (g : β → α) :
    (periodicPts (g ∘ f)).ncard = (periodicPts (f ∘ g)).ncard :=
  le_antisymm (per_le f g) (per_le g f)

theorem fix_le {α β : Type} [Finite α] [Finite β] (f : α → β) (g : β → α) :
    (fixedPoints (g ∘ f)).ncard ≤ (fixedPoints (f ∘ g)).ncard := by
  have hs : Semiconj f (g ∘ f) (f ∘ g) := fun _ => rfl
  apply Set.ncard_le_ncard_of_injOn f
  · intro x hx
    exact IsFixedPt.map hx hs
  · intro x hx y hy hxy
    have hx' : g (f x) = x := hx
    have hy' : g (f y) = y := hy
    rw [← hx', ← hy', hxy]

theorem fix_eq {α β : Type} [Finite α] [Finite β] (f : α → β) (g : β → α) :
    (fixedPoints (g ∘ f)).ncard = (fixedPoints (f ∘ g)).ncard :=
  le_antisymm (fix_le f g) (fix_le g f)

noncomputable def per : Trace → ℕ :=
  Quot.lift (fun e : Endos => (periodicPts e.2.val).ncard) (by
    rintro _ _ ⟨f, g⟩
    exact per_eq f.val g.val)

noncomputable def fix : Trace → ℕ :=
  Quot.lift (fun e : Endos => (fixedPoints e.2.val).ncard) (by
    rintro _ _ ⟨f, g⟩
    exact fix_eq f.val g.val)

theorem fix_same : fixedPoints c111.val = fixedPoints c132.val := by
  ext x
  fin_cases x <;> simp [c111, c132, fixedPoints, IsFixedPt]

theorem per111 : (periodicPts c111.val).ncard = 1 := by
  have : periodicPts c111.val = {0} := by
    ext x
    simp only [Set.mem_singleton_iff]
    constructor
    · rintro ⟨n, hn, hx⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      have : c111.val^[k + 1] x = x := hx
      rw [iterate_succ_apply'] at this
      exact this.symm
    · rintro rfl
      exact ⟨1, one_pos, rfl⟩
  rw [this, Set.ncard_singleton]

theorem per132 : (periodicPts c132.val).ncard = 3 := by
  have : periodicPts c132.val = Set.univ := by
    ext x
    simp only [Set.mem_univ, iff_true]
    refine ⟨2, two_pos, ?_⟩
    show c132.val (c132.val x) = x
    fin_cases x <;> rfl
  rw [this, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem distinct : (Quot.mk Cyclic ⟨2, c111⟩ : Trace) ≠ Quot.mk Cyclic ⟨2, c132⟩ := by
  intro h
  have := congrArg per h
  simp only [per] at this
  rw [per111, per132] at this
  omega

end MO482041C2

theorem OMA.solution : type_of% @OMA.S_mo_482041_c2.main :=
  ⟨MO482041C2.centre, ⟨MO482041C2.fix, fun _ _ => rfl⟩, ⟨MO482041C2.per, fun _ _ => rfl⟩,
    MO482041C2.fix_same, MO482041C2.per111, MO482041C2.per132, MO482041C2.distinct⟩
