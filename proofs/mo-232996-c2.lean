import OMAStatements.S_mo_232996_c2
import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.RingTheory.Bialgebra.GroupLike
import Mathlib.RingTheory.Ideal.Operations

open OMA.S_mo_232996_c2 Coalgebra
open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_232996_c2.main := by
  intro R _ I nil
  have van (A : Type) [Ring A] [Bialgebra R A] (x y : A)
      (hx : x ∈ I • (⊤ : Submodule R A)) (hy : y ∈ I • (⊤ : Submodule R A)) :
      x ⊗ₜ[R] y = 0 := by
    refine Submodule.smul_induction_on hx ?_ ?_
    · intro r hr a _
      refine Submodule.smul_induction_on hy ?_ ?_
      · intro s hs b _
        rw [TensorProduct.smul_tmul_smul, nil r hr s hs, zero_smul]
      · intro u v hu hv
        rw [TensorProduct.tmul_add, hu, hv, add_zero]
    · intro u v hu hv
      rw [TensorProduct.add_tmul, hu, hv, add_zero]
  have crit (A : Type) [Ring A] [Bialgebra R A] (x : A) :
      tangent I x ↔ kernelPt I (1+x) := by
    unfold tangent kernelPt
    rw [show 1+x-1 = x by simp]
    apply and_congr_right
    intro hx
    rw [isGroupLikeElem_iff, map_add, map_add,
        Bialgebra.counit_one, Bialgebra.comul_one, TensorProduct.add_tmul,
        TensorProduct.tmul_add, TensorProduct.tmul_add, van A x x hx hx,
        add_zero, add_assoc, Algebra.TensorProduct.one_def]
    simp
  intro A _ _
  have inv (g : A) (hg : kernelPt I g) : tangent I (g-1) :=
    (crit _ _).mpr (by simpa using hg)
  constructor
  · let e : {x : A // tangent I x} ≃ {g : A // kernelPt I g} := {
      toFun := fun x => ⟨1+x.val, (crit _ _).mp x.property⟩
      invFun := fun g => ⟨g.val-1, inv _ g.property⟩
      left_inv := by intro x; apply Subtype.ext; change 1+x.val-1 = x.val; simp
      right_inv := by intro g; apply Subtype.ext; change 1+(g.val-1) = g.val; simp
    }
    exact ⟨e,fun _ => rfl⟩
  constructor
  · intro x y hx hy
    have xy : x*y = 0 := by
      have h := congrArg (TensorProduct.lift (LinearMap.mul R A)) (van A x y hx.1 hy.1)
      simpa using h
    have eq : 1+(x+y) = (1+x)*(1+y) := by
      rw [add_mul,one_mul,mul_add,mul_one,xy,add_zero,add_assoc,add_comm y x]
    refine ⟨(crit A _).mpr ⟨?_,?_⟩,eq⟩
    · rw [show 1+(x+y)-1 = x+y by simp]
      exact Submodule.add_mem _ hx.1 hy.1
    · rw [eq]
      exact ((crit A x).mp hx).2.mul ((crit A y).mp hy).2
  · intro B _ _ π x hx
    have eq : π (1+x) = 1+π x := by rw [map_add,map_one]
    have pt : kernelPt I (π (1+x)) := by
      refine ⟨?_, ((crit A x).mp hx).2.map π⟩
      rw [eq,show 1+π x-1 = π x by simp]
      refine Submodule.smul_induction_on hx.1 ?_ ?_
      · intro r hr a _
        rw [map_smul]
        exact Submodule.smul_mem_smul hr (Submodule.mem_top)
      · intro u v hu hv
        rw [map_add]
        exact Submodule.add_mem _ hu hv
    exact ⟨(crit B _).mpr (eq ▸ pt),pt,eq⟩
