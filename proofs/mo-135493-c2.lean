import OMAStatements.S_mo_135493_c2

open OMA.S_mo_135493_c2
open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_135493_c2.main := by
  intro B V W _ _ _ _ _
  let e (M : Type) [AddCommGroup M] [Module B M] :
      PairAction B V W M ≃ ((V ⊗[B] W) →ₐ[B] Module.End B M) :=
    Algebra.TensorProduct.liftEquiv
  have act (M : Type) [AddCommGroup M] [Module B M]
      (p : PairAction B V W M) (v : V) (w : W) (x : M) :
      e M p (v ⊗ₜ[B] w) x = p.val.1 v (p.val.2 w x) := rfl
  refine ⟨fun a b c d => Algebra.TensorProduct.tmul_mul_tmul a b c d,e,act,?_⟩
  intro M N _ _ _ _ p q T
  constructor
  · intro h
    constructor
    · intro v x
      simpa only [act,map_one,Module.End.one_apply] using h (v ⊗ₜ[B] (1:W)) x
    · intro w x
      simpa only [act,map_one,Module.End.one_apply] using h ((1:V) ⊗ₜ[B] w) x
  · rintro ⟨left,right⟩ z x
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul v w => rw [act,act,left,right]
    | add z t hz ht => simp only [map_add,LinearMap.add_apply,hz,ht]
