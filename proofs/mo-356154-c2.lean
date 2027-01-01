import OMAStatements.S_mo_356154_c2
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Torsion
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Isomorphisms

theorem OMA.solution : type_of% @OMA.S_mo_356154_c2.main := by
  intro l hl
  constructor
  · intro G _ _ n b F L trace
    let P := CommGroup.primaryComponent (Multiplicative G) l
    have maximal : ∀ {Q : Subgroup (Multiplicative G)}, IsPGroup l Q → P ≤ Q → Q = P := by
      intro Q hq h
      refine le_antisymm ?_ h
      intro x hx
      obtain ⟨k,hk⟩ := hq ⟨x,hx⟩
      refine ⟨k,?_⟩
      exact congrArg Subtype.val hk
    let H : Sylow l (Multiplicative G) :=
      ⟨P,CommGroup.primaryComponent.isPGroup,maximal⟩
    rw [trace,Padic.valuation_natCast,Int.toNat_natCast,← Nat.factorization_def _ hl.out]
    exact H.card_eq_multiplicity
  · intro V _ _ T u stable w q
    let a := T.mkQ.comp (u.symm.toLinearMap.comp T.subtype)
    have image (t : T) : a t ∈ q.ker := by
      change T.mkQ (u (u.symm t.val)) = 0
      rw [u.apply_symm_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
      exact t.property
    let d := a.codRestrict q.ker image
    have ker : w.range = d.ker := by
      ext t
      constructor
      · rintro ⟨z,rfl⟩
        apply LinearMap.mem_ker.mpr
        apply Subtype.ext
        change T.mkQ (u.symm (u z.val)) = 0
        rw [u.symm_apply_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
        exact z.property
      · intro ht
        have e : T.mkQ (u.symm t.val) = 0 :=
          congrArg Subtype.val (LinearMap.mem_ker.mp ht)
        have mem : u.symm t.val ∈ T := (Submodule.Quotient.mk_eq_zero T).mp e
        exact ⟨⟨_,mem⟩,Subtype.ext (u.apply_symm_apply t.val)⟩
    have surj : Function.Surjective d := by
      rintro ⟨y,hy⟩
      obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective T y
      have e : T.mkQ (u x) = 0 := hy
      have mem : u x ∈ T := (Submodule.Quotient.mk_eq_zero T).mp e
      refine ⟨⟨_,mem⟩,Subtype.ext ?_⟩
      change T.mkQ (u.symm (u x)) = T.mkQ x
      rw [u.symm_apply_apply]
    exact ⟨(Submodule.quotEquivOfEq _ _ ker).trans (d.quotKerEquivOfSurjective surj),
      fun _ => rfl⟩
