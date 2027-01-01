import OMAStatements.S_mo_310338_c2
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Relation

open OMA.S_mo_310338_c2

variable {V : Type} [DecidableEq V]

private def internal (v : V) : Node V × Node V := ((v,false),(v,true))

private def grade (C : Finset V) (x : Node V) : Nat :=
  if x.2 then (if x.1 ∈ C then 0 else 2)
  else (if x.1 ∈ C then 3 else 1)

private theorem increases (G : V → V → Prop) (C : Finset V)
    (hc : ∀ u v, G u v → u ∈ C ∨ v ∈ C)
    (x y : Node V) (h : arc G x y ∧ (x,y) ∉ C.image internal) : grade C x < grade C y := by
  rcases h with ⟨hh,hd⟩
  rcases hh with ⟨hu,hv,he⟩|⟨hu,hv,he⟩
  · have hn : x.1 ∉ C := by
      intro hm
      apply hd
      refine Finset.mem_image.mpr ⟨x.1,hm,?_⟩
      exact Prod.ext (Prod.ext rfl hu.symm) (Prod.ext he hv.symm)
    simp [grade,hu,hv,← he,hn]
  · rcases hc _ _ he with hx|hy
    · simp [grade,hu,hv,hx]; split <;> omega
    · simp [grade,hu,hv,hy]; split <;> omega

private theorem fromCover (G : V → V → Prop) (C : Finset V)
    (hc : ∀ u v, G u v → u ∈ C ∨ v ∈ C) : feedback G (C.image internal) := by
  constructor
  · intro e he
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp he
    exact Or.inl ⟨rfl,rfl,rfl⟩
  · have path {x y : Node V} (p : Relation.TransGen
        (fun u v => arc G u v ∧ (u,v) ∉ C.image internal) x y) : grade C x < grade C y := by
      induction p with
      | single h => exact increases G C hc _ _ h
      | tail _ h ih => exact Nat.lt_trans ih (increases G C hc _ _ h)
    exact fun x p => Nat.lt_irrefl _ (path p)

private theorem toCover (G : V → V → Prop) (hs : ∀ u v, G u v → G v u)
    (D : Finset (Node V × Node V)) (hd : feedback G D) (u v : V) (he : G u v) :
    u ∈ D.image (fun e => e.1.1) ∨ v ∈ D.image (fun e => e.1.1) := by
  apply Classical.byContradiction
  intro hn
  have hu (i : Bool) (w : Node V) : ((u,i),w) ∉ D :=
    fun h => hn (Or.inl (Finset.mem_image.mpr ⟨_,h,rfl⟩))
  have hv (i : Bool) (w : Node V) : ((v,i),w) ∉ D :=
    fun h => hn (Or.inr (Finset.mem_image.mpr ⟨_,h,rfl⟩))
  let E := fun a b : Node V => arc G a b ∧ (a,b) ∉ D
  have h₁ : E (u,false) (u,true) := ⟨Or.inl ⟨rfl,rfl,rfl⟩,hu false (u,true)⟩
  have h₂ : E (u,true) (v,false) := ⟨Or.inr ⟨rfl,rfl,he⟩,hu true (v,false)⟩
  have h₃ : E (v,false) (v,true) := ⟨Or.inl ⟨rfl,rfl,rfl⟩,hv false (v,true)⟩
  have h₄ : E (v,true) (u,false) := ⟨Or.inr ⟨rfl,rfl,hs _ _ he⟩,hv true (u,false)⟩
  exact hd.2 (u,false) (.tail (.tail (.tail (.single h₁) h₂) h₃) h₄)

theorem OMA.solution : type_of% @OMA.S_mo_310338_c2.main := by
  intro V _ _ G hloop hs
  constructor
  · intro x y h k
    unfold arc at h k
    grind
  · intro n
    constructor
    · rintro ⟨C,hc,h⟩
      exact ⟨C.image internal,Nat.le_trans Finset.card_image_le hc,fromCover G C h⟩
    · rintro ⟨D,hd,h⟩
      exact ⟨D.image (fun e => e.1.1),Nat.le_trans Finset.card_image_le hd,toCover G hs D h⟩
