import OMAStatements.S_mo_319484_c2
open CategoryTheory Simplicial Opposite MonoidalCategory OMA.S_mo_319484_c2

namespace StrictTest

private def readV {Y : SSet.{0}} {A : Type} (f : Y ⟶ cech A) (x : Y _⦋0⦌) : A :=
  (f.app (op ⦋0⦌) x : Fin 1 → A) 0

private def writeV {Y : SSet.{0}} {A : Type} (f : Y _⦋0⦌ → A) : Y ⟶ cech A where
  app d := ↾fun x i => f (Y.map (SimplexCategory.const ⦋0⦌ d.unop i).op x)
  naturality d d' h := by
    ext x
    funext i
    change f (Y.map (SimplexCategory.const ⦋0⦌ d'.unop i).op (Y.map h x)) =
      f (Y.map (SimplexCategory.const ⦋0⦌ d.unop (h.unop.toOrderHom i)).op x)
    rw [← Functor.map_comp_apply]
    rfl

private lemma read_write {Y : SSet.{0}} {A : Type} (f : Y _⦋0⦌ → A) (x : Y _⦋0⦌) :
    readV (writeV f) x = f x := by
  change f (Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x) = f x
  simp

private lemma test_ext {Y : SSet.{0}} {A : Type} {f g : Y ⟶ cech A}
    (h : ∀ x, readV f x = readV g x) : f = g := by
  ext d x
  funext i
  let v := (SimplexCategory.const ⦋0⦌ d.unop i).op
  have hv := h (Y.map v x)
  unfold readV at hv
  rw [NatTrans.naturality_apply, NatTrans.naturality_apply] at hv
  exact hv

variable {I : Type} [Preorder I] [IsDirectedOrder I] [Nonempty I]

private lemma labels (X : Iᵒᵖ ⥤ SSet.{0}) (P A : Type)
    (r : ∀ i : I, P ≃ X.obj (op i) _⦋0⦌)
    (hr : ∀ i j (h : i ≤ j) p, (X.map (homOfLE h).op).app _ (r j p) = r i p) :
    ∃ e : Tests X A ≃ (P → A), ∀ i (f : X.obj (op i) ⟶ cech A) p,
      e (Quot.mk (Refines X A) ⟨i,f⟩) p = point X A f (r i p) := by
  let eval : Tests X A → P → A := Quot.lift
    (fun a p => readV a.2 (r a.1 p)) (by
      rintro _ _ ⟨i,j,h,f⟩
      funext p
      change readV f (r i p) = readV f ((X.map (homOfLE h).op).app _ (r j p))
      rw [hr])
  let i := Classical.arbitrary I
  let mk := fun (u : P → A) => Quot.mk (Refines X A) ⟨i, writeV (u ∘ (r i).symm)⟩
  refine ⟨⟨eval, mk, ?_, ?_⟩, fun _ _ _ => rfl⟩
  · rintro ⟨⟨j, f⟩⟩
    obtain ⟨k, hi, hj⟩ := exists_ge_ge i j
    let g := writeV ((fun p => readV f (r j p)) ∘ (r i).symm)
    have e : X.map (homOfLE hi).op ≫ g = X.map (homOfLE hj).op ≫ f := by
      apply test_ext
      intro x
      obtain ⟨p, rfl⟩ := (r k).surjective x
      change readV g ((X.map (homOfLE hi).op).app _ (r k p)) =
        readV f ((X.map (homOfLE hj).op).app _ (r k p))
      rw [hr, hr]
      simp [g, read_write]
    change Quot.mk (Refines X A) ⟨i, g⟩ = _
    refine (Quot.sound (.step i k hi g)).trans ?_
    rw [e]
    exact (Quot.sound (Refines.step (X := X) (A := A) j k hj f)).symm
  · intro u
    funext p
    change readV (writeV (u ∘ (r i).symm)) (r i p) = _
    simp [read_write]

private lemma constLabels (P : Type) :
    Nonempty (Tests ((Functor.const Iᵒᵖ).obj (cech P)) Bool ≃ (P → Bool)) := by
  let r : P ≃ (cech P) _⦋0⦌ :=
    ⟨fun p _ => p, fun x => x 0, fun _ => rfl, fun x => by
      funext i
      exact congrArg (x : Fin 1 → P) (Subsingleton.elim (0 : Fin 1) i)⟩
  exact ⟨(labels ((Functor.const Iᵒᵖ).obj (cech P)) P Bool (fun _ => r)
    (fun _ _ _ _ => rfl)).choose⟩

end StrictTest

open StrictTest

theorem OMA.solution : type_of% @OMA.S_mo_319484_c2.main := by
  intro I _ _ _
  refine ⟨labels, ?_⟩
  let b : cech Bool ⟶ cech Unit := { app := fun _ => ↾fun _ _ => () }
  let s : cech Unit ⟶ cech Bool := { app := fun _ => ↾fun _ _ => false }
  let h : cech Bool ⊗ Δ[1] ⟶ cech Bool := {
    app := fun _ => ↾fun x i => if x.2.down.toOrderHom i = 0 then false else x.1 i
    naturality := fun _ _ _ => rfl }
  refine ⟨b, s, ?_, ⟨{h := h, h₀ := by rfl, h₁ := by rfl, rel := by ext d x; exact False.elim x.1.2}⟩, ?_⟩
  · apply test_ext
    exact fun _ => Subsingleton.elim _ _
  · constructor
    intro e
    obtain ⟨u⟩ := constLabels (I := I) Unit
    obtain ⟨v⟩ := constLabels (I := I) Bool
    have eq := Fintype.card_congr (v.symm.trans (e.trans u))
    simp [Fintype.card_fun] at eq
