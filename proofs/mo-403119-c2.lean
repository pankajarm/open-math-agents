import OMAStatements.S_mo_403119_c2

open OMA.S_mo_403119_c2

private lemma neg_map {A : Type} [AddCommGroup A] {p : A → A → Fin 8}
    {f : A → A} (hf : Isometry p f) (x : A) : f (-x) = -f x := by
  have z : f 0 = 0 := by
    have e := hf.2.1 0 0
    rw [zero_add] at e
    exact add_left_cancel (e.symm.trans (add_zero _).symm)
  apply add_left_cancel (a := f x)
  rw [← hf.2.1, add_neg_cancel, z, add_neg_cancel]

private lemma lift_ortho {B : Type} [AddCommGroup B] (b : B → B → Fin 8)
    {f : Fin 8 → Fin 8} (hf : Isometry base f) : Isometry (form b) (extendMap f) := by
  refine ⟨⟨?_,?_⟩, ?_, ?_⟩
  · intro x y h
    have ee := congrArg Prod.snd h
    have ef := congrArg Prod.fst h
    exact Prod.ext (hf.1.1 ef) ee
  · intro x
    obtain ⟨a,ha⟩ := hf.1.2 x.1
    exact ⟨(a,x.2), by simp [extendMap,ha]⟩
  · intro x y; simp [extendMap,hf.2.1]
  · intro x y; simp [form,extendMap,hf.2.2]

private lemma sign_law {B : Type} [AddCommGroup B] (he : ∀ x : B, x + x = 0)
    (b : B → B → Fin 8) (f g : Fin 8 × B → Fin 8 × B)
    (hf : Isometry (form b) f) (hg : Isometry (form b) g) :
    signOnDoubles (f ∘ g) = signOnDoubles f + signOnDoubles g := by
  let t : Fin 8 × B := (2,0)
  have casesOn (u : Fin 8 × B → Fin 8 × B) (hu : Isometry (form b) u) :
      u t = t ∨ u t = -t := by
    have hn : u t ≠ -(u t) := by
      rw [← neg_map hu]
      intro h
      have hc := congrArg Prod.fst (hu.1.1 h)
      exact (by decide : (2 : Fin 8) ≠ -2) hc
    have et : u t = ((u (1,0)).1 + (u (1,0)).1, 0) := by
      rw [show t = (1,0) + ((1,0) : Fin 8 × B) from Prod.ext rfl (zero_add _).symm, hu.2.1]
      exact Prod.ext rfl (he _)
    have aux : ∀ a : Fin 8, a+a ≠ -(a+a) → a+a = 2 ∨ a+a = -2 := by decide
    have hfst : (u (1,0)).1 + (u (1,0)).1 ≠ -((u (1,0)).1 + (u (1,0)).1) := by
      intro h
      apply hn
      rw [et]
      exact Prod.ext h neg_zero.symm
    rw [et]
    rcases aux _ hfst with h|h
    · exact Or.inl (Prod.ext h rfl)
    · exact Or.inr (Prod.ext h neg_zero.symm)
  change (if (f (g t)).1 = 2 then (0 : Fin 2) else 1) =
    (if (f t).1 = 2 then 0 else 1) + (if (g t).1 = 2 then 0 else 1)
  rcases casesOn g hg with h|h
  · rw [h]; simp [t]
  · rw [h, neg_map hf]
    rcases casesOn f hf with a|a <;> rw [a] <;>
      simp [t, show (-2 : Fin 8) ≠ 2 by decide] <;> decide

theorem OMA.solution : type_of% @OMA.S_mo_403119_c2.main := by
  have hn : Isometry base (fun x => -x) := by
    refine ⟨Function.Involutive.bijective neg_neg, fun x y => neg_add x y, ?_⟩
    exact (by decide : ∀ x y : Fin 8, base (-x) (-y) = base x y)
  refine ⟨⟨hn,rfl⟩,?_,?_⟩
  · intro f g hf hg
    let b : Fin 2 → Fin 2 → Fin 8 := fun _ _ => 0
    exact sign_law (by decide : ∀ x : Fin 2, x+x = 0) b _ _
      (lift_ortho b hf) (lift_ortho b hg)
  · intro B _ he b
    exact ⟨fun _ hf => ⟨lift_ortho b hf,rfl⟩, sign_law he b, ⟨_,lift_ortho b hn,rfl⟩⟩
