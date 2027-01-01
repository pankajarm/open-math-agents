import OMAStatements.S_arxiv_2303_15045_c2
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Image
import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Set.Basic

open OMA.S_arxiv_2303_15045_c2

private theorem obstruction {I : Type} (X Y : Set I) (e : embeds X Y) : X ⊆ Y := by
  classical
  obtain ⟨f,inj,S,supp⟩ := e
  intro i hi
  by_contra hn
  obtain ⟨n,bound⟩ := Finset.exists_nat_subset_range (S.image Prod.snd)
  let σ : I → Equiv.Perm ℕ := fun j =>
    if j = i then Equiv.swap n (n+1) else Equiv.refl ℕ
  have fixes : ∀ a ∈ S, σ a.1 a.2 = a.2 := by
    intro a ha
    have small : a.2 < n :=
      Finset.mem_range.mp (bound (Finset.mem_image_of_mem Prod.snd ha))
    by_cases eq : a.1 = i
    · simp only [σ,if_pos eq]
      exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
    simp [σ,eq]
  have allY : ∀ y : Atoms Y, act σ y = y := by
    rintro ⟨⟨j,hj⟩,m⟩
    have ne : j ≠ i := fun e => hn (e ▸ hj)
    simp [act,σ,ne]
  let a : Atoms X := (⟨i,hi⟩,n)
  have eq : act σ a = a := inj ((supp σ fixes a).trans (allY _))
  have absurd := congrArg Prod.snd eq
  simp [act,a,σ] at absurd

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_15045_c2.main := by
  intro I
  constructor
  · intro X Y
    refine ⟨obstruction X Y,?_⟩
    intro h
    let f : Atoms X → Atoms Y := fun a => (⟨a.1.1,h a.1.2⟩,a.2)
    refine ⟨f,?_,∅,fun _ _ _ => rfl⟩
    intro a b e
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg (fun x : Atoms Y => x.1.1) e
    exact congrArg (fun x : Atoms Y => x.2) e
  · intro i j ne
    have unique : ∀ k : I, ∀ x : ({k} : Set I), (⟨k,rfl⟩ : ({k} : Set I)) = x := by
      intro k x
      exact Subtype.ext (show k = x.1 from (show x.1 = k from x.2).symm)
    refine ⟨⟨{toFun := fun x => (⟨j,rfl⟩,x.2),
               invFun := fun y => (⟨i,rfl⟩,y.2),
               left_inv := fun x => Prod.ext (unique i x.1) rfl,
               right_inv := fun y => Prod.ext (unique j y.1) rfl}⟩,?_,?_⟩
    · intro h
      exact ne (obstruction _ _ h (show i ∈ ({i} : Set I) from rfl))
    · intro h
      exact ne.symm (obstruction _ _ h (show j ∈ ({j} : Set I) from rfl))
