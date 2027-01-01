import OMAStatements.S_mo_474382_c2
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.NormNum

open OMA.S_mo_474382_c2

private theorem pullSub {K : Type} (g : Vec K → Vec K) (h : Function.Surjective g)
    (A B : Vec K → Prop) : sub (A ∘ g) (B ∘ g) ↔ sub A B := by
  constructor
  · rintro ⟨ht,x,hx,hn⟩
    refine ⟨?_,g x,hx,hn⟩
    intro y hy
    obtain ⟨z,rfl⟩ := h y
    exact ht z hy
  · rintro ⟨ht,x,hx,hn⟩
    obtain ⟨y,rfl⟩ := h x
    exact ⟨fun z => ht (g z),y,hx,hn⟩

theorem OMA.solution : type_of% @OMA.S_mo_474382_c2.main := by
  intro K _ _
  constructor
  · intro g hg π L M N
    constructor
    · have pre : (fun x => ∃ y, (L ∘ g) y ∧ scale π y = x) =
          (fun x => ∃ y, L y ∧ scale π y = x) ∘ g := by
        funext x
        apply propext
        constructor
        · rintro ⟨y,hy,rfl⟩
          exact ⟨g y,hy,(hg.2.2 π y).symm⟩
        · rintro ⟨z,hz,he⟩
          obtain ⟨y,rfl⟩ := hg.1.2 z
          exact ⟨y,hz,hg.1.1 ((hg.2.2 π y).trans he)⟩
      unfold chamber
      rw [pre, pullSub g hg.1.2, pullSub g hg.1.2, pullSub g hg.1.2]
    · intro a _ P x
      change P (scale a (g x)) ↔ P (g (scale a x))
      rw [hg.2.2]
  · have invol : Function.Involutive (scale (-1 : K)) := by
      intro x
      funext i
      simp [scale]
    refine ⟨⟨invol.bijective,?_,?_⟩,?_⟩
    · intro x y
      funext i
      exact mul_add _ _ _
    · intro a x
      funext i
      exact mul_left_comm _ _ _
    · intro eq
      have h := congrFun (congrFun eq (fun _ => (1 : K))) 0
      norm_num [scale] at h
