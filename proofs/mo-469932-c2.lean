import OMAStatements.S_mo_469932_c2
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Abel

open OMA.S_mo_469932_c2

theorem OMA.solution : type_of% @OMA.S_mo_469932_c2.main := by
  intro K A₀ S₀ L₀ A S L _ _ _ _ _ _ _ _ _ _ _ _ _ a s d f₀ g₀ f g hf hg hi
  let D : (A₀ × S₀) →ₗ[K] Pull f g d := {
    toFun := fun z => ⟨(a z.1,s z.2,f₀ z.1 - g₀ z.2),by
      change f (a z.1) - g (s z.2) = d _
      rw [hf,hg,map_sub]⟩
    map_add' := by
      intro x y
      apply Subtype.ext
      change (a (x.1+y.1),s (x.2+y.2),f₀ (x.1+y.1) - g₀ (x.2+y.2)) =
        (a x.1+a y.1,s x.2+s y.2,(f₀ x.1 - g₀ x.2) + (f₀ y.1 - g₀ y.2))
      simp only [map_add,add_sub_add_comm]
    map_smul' := by
      intro c x
      apply Subtype.ext
      change (a (c • x.1),s (c • x.2),f₀ (c • x.1) - g₀ (c • x.2)) =
        (c • a x.1,c • s x.2,c • (f₀ x.1 - g₀ x.2))
      simp only [map_smul,smul_sub] }
  let B := D.range
  have mem (z : Pull f g d) : z ∈ B ↔ ∃ u v, z.val = (a u,s v,f₀ u - g₀ v) := by
    constructor
    · rintro ⟨⟨u,v⟩,rfl⟩
      exact ⟨u,v,rfl⟩
    · rintro ⟨u,v,h⟩
      exact ⟨(u,v),Subtype.ext h.symm⟩
  let T : d.ker →ₗ[K] Pull f g d := {
    toFun := fun t => ⟨(0,0,t.val),by
      change f 0 - g 0 = d t.val
      rw [map_zero,map_zero,sub_zero,show d t.val = 0 from t.prop]⟩
    map_add' := by
      intro x y
      apply Subtype.ext
      change (0,0,x.val+y.val) = ((0:A)+0,(0:S)+0,x.val+y.val)
      simp
    map_smul' := by
      intro c x
      apply Subtype.ext
      change (0,0,c • x.val) = (c • (0:A),c • (0:S),c • x.val)
      simp }
  let δ := B.mkQ.comp T
  let F := a.range.mkQ.comp ((LinearMap.fst K A (S × L₀)).comp (Pull f g d).subtype)
  have kills : B ≤ F.ker := by
    intro z hz
    obtain ⟨u,v,h⟩ := (mem z).mp hz
    change (Submodule.Quotient.mk z.val.1 : A ⧸ a.range) = 0
    rw [h]
    exact (Submodule.Quotient.mk_eq_zero (p := a.range) (x := _)).mpr ⟨u,rfl⟩
  let π := B.liftQ F kills
  refine ⟨B,mem,δ,π,?_,fun _ => rfl,?_,?_,?_⟩
  · intro t z hz
    exact congrArg B.mkQ (show T t = z from Subtype.ext hz.symm)
  · intro t
    change (Submodule.Quotient.mk (T t) : Pull f g d ⧸ B) = 0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero,mem]
    constructor
    · rintro ⟨u,v,h⟩
      change (0,0,t.val) = (a u,s v,f₀ u - g₀ v) at h
      simp only [Prod.mk.injEq] at h
      exact ⟨u,h.1.symm,v,h.2.1.symm,h.2.2.symm⟩
    · rintro ⟨u,hu,v,hv,h⟩
      refine ⟨u,v,?_⟩
      rw [show a u = 0 from hu,show s v = 0 from hv,h]
      rfl
  · apply le_antisymm
    · rintro _ ⟨t,rfl⟩
      change a.range.mkQ 0 = 0
      exact map_zero _
    · intro c hc
      obtain ⟨z,rfl⟩ := B.mkQ_surjective c
      change (Submodule.Quotient.mk z.val.1 : A ⧸ a.range) = 0 at hc
      obtain ⟨u,hu⟩ := (Submodule.Quotient.mk_eq_zero (p := a.range) (x := _)).mp hc
      have hz : f z.val.1 - g z.val.2.1 = d z.val.2.2 := z.prop
      have hy : g z.val.2.1 ∈ d.range := by
        refine ⟨f₀ u - z.val.2.2,?_⟩
        rw [map_sub,← hf,hu,← hz,sub_sub_cancel]
      obtain ⟨v,hv⟩ := hi _ hy
      let t := z.val.2.2 - (f₀ u - g₀ v)
      have ht : t ∈ d.ker := by
        change d (z.val.2.2 - (f₀ u - g₀ v)) = 0
        rw [map_sub,map_sub,← hf,← hg,hu,hv,hz,sub_self]
      refine ⟨⟨t,ht⟩,?_⟩
      symm
      apply (Submodule.Quotient.eq B).mpr
      refine (mem _).mpr ⟨u,v,?_⟩
      change (z.val.1-0,z.val.2.1-0,z.val.2.2-t) = _
      rw [hu,hv,sub_zero,sub_zero,show z.val.2.2-t = f₀ u - g₀ v from sub_sub_cancel _ _]
  · intro x
    constructor
    · rintro ⟨c,hc⟩
      obtain ⟨z,rfl⟩ := B.mkQ_surjective c
      obtain ⟨u,hu⟩ := (Submodule.Quotient.eq (p := a.range) (x := z.val.1) (y := x)).mp hc
      have hz : f z.val.1 - g z.val.2.1 = d z.val.2.2 := z.prop
      refine ⟨z.val.2.1,z.val.2.2 - f₀ u,?_⟩
      rw [map_sub,← hf,hu,map_sub,← hz]
      abel
    · rintro ⟨y,t,ht⟩
      exact ⟨B.mkQ ⟨(x,y,t),ht.symm⟩,rfl⟩
