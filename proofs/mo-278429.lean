import OMAStatements.S_mo_278429
import Mathlib
-- Credit: @pankajarm

open scoped TensorProduct

namespace OMA.X198W5A

def curryAdd (M N L : Type) [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid L]
    (f : (M ⊗[ℕ] N) →+ L) : M →+ (N →+ L) where
  toFun m :=
    { toFun := fun n => f (m ⊗ₜ[ℕ] n)
      map_zero' := by simp
      map_add' := fun a b => by simp [TensorProduct.tmul_add] }
  map_zero' := by ext n; simp
  map_add' a b := by ext n; simp [TensorProduct.add_tmul]

def uncurryAdd (M N L : Type) [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid L]
    (g : M →+ (N →+ L)) : (M ⊗[ℕ] N) →+ L :=
  (TensorProduct.lift (LinearMap.mk₂ ℕ (fun m n => g m n)
    (fun a b n => by simp) (fun c m n => by simp)
    (fun m a b => by simp) (fun c m n => by simp))).toAddMonoidHom

theorem part1 (M N L : Type) [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid L] :
    ∃ e : ((M ⊗[ℕ] N) →+ L) ≃ (M →+ (N →+ L)),
      ∀ (f : (M ⊗[ℕ] N) →+ L) (m : M) (n : N), e f m n = f (m ⊗ₜ[ℕ] n) := by
  refine ⟨⟨curryAdd M N L, uncurryAdd M N L, ?_, ?_⟩, fun f m n => rfl⟩
  · intro f
    ext x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul m n => simp [uncurryAdd, curryAdd]
    | add x y hx hy => simp only [map_add, hx, hy]
  · intro g
    ext m n
    simp [uncurryAdd, curryAdd]

theorem part2 (M N : Type) [AddCommGroup M] [AddCommGroup N] :
    ∃ e : (M ⊗[ℕ] N) ≃+ (M ⊗[ℤ] N),
      ∀ (m : M) (n : N), e (m ⊗ₜ[ℕ] n) = m ⊗ₜ[ℤ] n :=
  ⟨(TensorProduct.equivOfCompatibleSMul ℤ ℕ ℕ M N).toAddEquiv, fun m n => TensorProduct.mapOfCompatibleSMul_tmul ℤ ℕ ℕ M N m n⟩

end OMA.X198W5A

theorem OMA.solution : type_of% @OMA.S_mo_278429.main :=
  ⟨fun M N L _ _ _ => OMA.X198W5A.part1 M N L, fun M N _ _ => OMA.X198W5A.part2 M N⟩
