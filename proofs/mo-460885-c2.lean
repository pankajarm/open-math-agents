import OMAStatements.S_mo_460885_c2
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Algebra.Subalgebra.Basic

open OMA.S_mo_460885_c2 TensorProduct

namespace RegularCoevaluation

variable {k R : Type} [Field k] [Ring R] [Algebra k R]

private theorem eval_one (f : R → R)
    (h : ∀ x y, f (x * y) = x * f y ∧ f (x * y) = f x * y) :
    f 1 ∈ Subalgebra.center k R ∧ ∀ x, f x = f 1 * x := by
  have formula (x : R) : f x = f 1 * x := by simpa only [one_mul] using (h 1 x).2
  refine ⟨Subalgebra.mem_center_iff.mpr ?_, formula⟩
  intro x
  have h' : f x = x * f 1 := by simpa only [mul_one] using (h x 1).1
  exact h'.symm.trans (formula x)

private theorem acts (z : Subalgebra.center k R) (x y : R) :
    z.val * (x * y) = x * (z.val * y) ∧ z.val * (x * y) = z.val * x * y := by
  have hz := Subalgebra.mem_center_iff.mp z.property x
  exact ⟨by rw [← mul_assoc, ← hz, mul_assoc], (mul_assoc _ _ _).symm⟩

private def evaluate : regularEnd k R ≃ₐ[k] Subalgebra.center k R where
  toFun f := ⟨f.val 1, (eval_one (k := k) f.val f.property).1⟩
  invFun z := ⟨LinearMap.mulLeft k z.val, acts z⟩
  left_inv f := Subtype.ext (LinearMap.ext fun x =>
    ((eval_one (k := k) f.val f.property).2 x).symm)
  right_inv z := Subtype.ext (mul_one z.val)
  map_add' _ _ := Subtype.ext rfl
  map_mul' f g := Subtype.ext ((eval_one (k := k) f.val f.property).2 (g.val 1))
  commutes' c := by
    apply Subtype.ext
    change c • (1 : R) = algebraMap k R c
    rw [Algebra.smul_def, mul_one]

variable {V : Type} [AddCommGroup V] [Module k V]

private def toCenter (F : {F : V ⊗[k] R →ₗ[k] R // respectsActions k R F}) :
    V →ₗ[k] Subalgebra.center k R where
  toFun v := ⟨F.val (v ⊗ₜ[k] 1),
    (eval_one (k := k) (fun r => F.val (v ⊗ₜ[k] r)) (F.property v)).1⟩
  map_add' u v := by
    apply Subtype.ext
    change F.val ((u + v) ⊗ₜ[k] 1) = F.val (u ⊗ₜ[k] 1) + F.val (v ⊗ₜ[k] 1)
    rw [add_tmul, map_add]
  map_smul' c v := by
    apply Subtype.ext
    change F.val ((c • v) ⊗ₜ[k] 1) = c • F.val (v ⊗ₜ[k] 1)
    exact F.val.map_smul c (v ⊗ₜ[k] 1)

private def fromCenter (g : V →ₗ[k] Subalgebra.center k R) :
    {F : V ⊗[k] R →ₗ[k] R // respectsActions k R F} :=
  ⟨TensorProduct.lift ((LinearMap.mul k R).comp ((Subalgebra.center k R).val.toLinearMap.comp g)),
    fun v => acts (g v)⟩

private theorem formula (F : {F : V ⊗[k] R →ₗ[k] R // respectsActions k R F}) (v : V) (r : R) :
    F.val (v ⊗ₜ[k] r) = (toCenter F v).val * r :=
  (eval_one (k := k) (fun x => F.val (v ⊗ₜ[k] x)) (F.property v)).2 r

private def represent :
    {F : V ⊗[k] R →ₗ[k] R // respectsActions k R F} ≃ (V →ₗ[k] Subalgebra.center k R) where
  toFun := toCenter
  invFun := fromCenter
  left_inv F := Subtype.ext (TensorProduct.ext' fun v r => (formula F v r).symm)
  right_inv g := LinearMap.ext fun v => Subtype.ext (mul_one (g v).val)

-- Left multiplication commutes with every scalar from the center.
private def leftAction (k : Type) [Field k] [Algebra k R] (x : R) :
    R →ₗ[Subalgebra.center k R] R where
  toFun y := x * y
  map_add' := mul_add x
  map_smul' z y := by
    change x * (z.val * y) = z.val * (x * y)
    rw [← mul_assoc, Subalgebra.mem_center_iff.mp z.property x, mul_assoc]

end RegularCoevaluation

open RegularCoevaluation

theorem OMA.solution : type_of% @OMA.S_mo_460885_c2.main := by
  intro k R _ _ _
  refine ⟨⟨evaluate, fun _ => rfl⟩, fun V _ _ => ⟨represent, formula⟩, ?_⟩
  constructor
  · intro full x y
    obtain ⟨g, hg⟩ := full R R (leftAction k x)
    change ∀ z, g z = x * z at hg
    have h : g (y * 1) = y * g 1 := g.map_smul y 1
    rw [mul_one, hg, hg, mul_one] at h
    exact h
  · intro comm M N _ _ _ _ f
    let g : M →ₗ[R] N :=
      { toFun := f
        map_add' := map_add f
        map_smul' := fun r m => f.map_smul
          (⟨r, Subalgebra.mem_center_iff.mpr fun x => comm x r⟩ : Subalgebra.center k R) m }
    exact ⟨g, fun _ => rfl⟩
