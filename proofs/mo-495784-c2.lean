import OMAStatements.S_mo_495784_c2
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.Finite

theorem OMA.solution : type_of% @OMA.S_mo_495784_c2.main := by
  intro A B U V _ _ _ _ _ _ _ _ u v f g square
  have comm (b : B) : f (u b) = v (g b) := DFunLike.congr_fun square b
  let q := v.range.mkQ.comp f
  have ker (x : A) : q x = 0 ↔ f x ∈ v.range := Submodule.Quotient.mk_eq_zero _
  have pull : u.range ≤ q.ker := by
    rintro a ⟨b,rfl⟩
    exact (ker _).mpr ⟨g b,(comm b).symm⟩
  let i := u.range.liftQ q pull
  have reduce (L : Submodule ℚ A) (base : u.range ≤ L) (vert : f.ker ≤ L)
      (ext : f.range ⊓ v.range ≤ (v.comp g).range) : q.ker ≤ L := by
    intro a ha
    have mem := (ker a).mp ha
    obtain ⟨b,hb⟩ := ext (show f a ∈ f.range ⊓ v.range from ⟨⟨a,rfl⟩,mem⟩)
    have diff : a - u b ∈ f.ker := by
      rw [LinearMap.mem_ker,map_sub,comm]
      exact sub_eq_zero.mpr hb.symm
    simpa only [sub_add_cancel] using L.add_mem (vert diff) (base ⟨b,rfl⟩)
  refine ⟨i,fun _ => rfl,?_,?_,?_⟩
  · constructor
    · intro hi
      have le : q.ker ≤ u.range := by
        intro a ha
        apply (Submodule.Quotient.mk_eq_zero u.range).mp
        apply hi
        rw [map_zero]
        exact ha
      constructor
      · intro a ha
        apply le
        apply (ker _).mpr
        rw [LinearMap.mem_ker.mp ha]
        exact Submodule.zero_mem _
      · rintro y ⟨⟨a,rfl⟩,ha⟩
        obtain ⟨b,rfl⟩ := le (show a ∈ q.ker from (ker a).mpr ha)
        exact ⟨b,(comm b).symm⟩
    · rintro ⟨vert,ext⟩
      apply LinearMap.ker_eq_bot.mp
      exact u.range.ker_liftQ_eq_bot q pull (reduce _ le_rfl vert ext)
  · intro surj y hy
    obtain ⟨z,rfl⟩ := hy.2
    obtain ⟨b,rfl⟩ := surj z
    exact ⟨b,rfl⟩
  · intro T _ _ h onto hu hv ext _
    let t := q.ker.liftQ h (reduce _ hu hv ext)
    have ts : Function.Surjective t := by
      intro x
      obtain ⟨a,rfl⟩ := onto x
      exact ⟨q.ker.mkQ a,rfl⟩
    have fin : Module.Finite ℚ (A ⧸ q.ker) :=
      Module.Finite.of_injective q.quotKerEquivRange.toLinearMap q.quotKerEquivRange.injective
    have ft : Module.Finite ℚ T := Module.Finite.of_surjective t ts
    have bound : Module.finrank ℚ T ≤ Module.finrank ℚ (U ⧸ v.range) := by
      calc
        _ ≤ Module.finrank ℚ (A ⧸ q.ker) := LinearMap.finrank_le_finrank_of_surjective ts
        _ = Module.finrank ℚ q.range := q.quotKerEquivRange.finrank_eq
        _ ≤ _ := Submodule.finrank_le _
    refine ⟨ft,bound,?_⟩
    intro nt one
    have pos := Module.finrank_pos (R := ℚ) (M := T)
    omega
