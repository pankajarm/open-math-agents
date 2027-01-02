import OMAStatements.S_mo_332717_c2
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.LinearMap.Prod
import Mathlib.Tactic.Abel

open OMA.S_mo_332717_c2

theorem OMA.solution : type_of% @OMA.S_mo_332717_c2.main := by
  intro K A B C T _ _ _ _ _ _ _ _ _ t a b c f g ht ha hb hc hf hg D
  have ds : ∀ x, D (D x) = 0 := by
    intro x
    change (a (a x.1), b (b x.2.1),
      f (a x.1) - g (b x.2.1) - c (f x.1 - g x.2.1 - c x.2.2)) = (0,0,0)
    simp [map_sub, ha, hb, hc, hf, hg]
  refine ⟨ds, ⟨?_,?_⟩, ?_, ?_⟩
  · intro p q h
    have hp := fun x => DFunLike.congr_fun h x
    refine Prod.ext (LinearMap.ext ?_) (Prod.ext (LinearMap.ext ?_) (LinearMap.ext ?_))
    · intro x
      exact congrArg Prod.fst (hp x)
    · intro x
      exact congrArg (fun z => z.2.1) (hp x)
    · intro x
      exact congrArg (fun z => z.2.2) (hp x)
  · intro w
    let u : T →ₗ[K] A := ⟨⟨fun x => (w x).1, by simp⟩, by simp⟩
    let v : T →ₗ[K] B := ⟨⟨fun x => (w x).2.1, by simp⟩, by simp⟩
    let h : T →ₗ[K] C := ⟨⟨fun x => (w x).2.2, by simp⟩, by simp⟩
    exact ⟨(u,v,h), LinearMap.ext fun _ => rfl⟩
  · intro odd u
    apply LinearMap.ext
    intro x
    cases odd <;> simp [delta, ds, ht, map_sub]
  · intro odd u v h
    apply LinearMap.ext
    intro x
    cases odd <;> simp [delta, D, joinMaps, coneD] <;> abel
