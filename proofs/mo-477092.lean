import OMAStatements.S_mo_477092
import Mathlib
-- Credit: @pankajarm

open scoped TensorProduct

def OMA.x203w7_lieRing (L X : Type) [LieRing L] : LieRing (X → L) where
  bracket f g x := ⁅f x, g x⁆
  add_lie f g h := funext fun x => add_lie (f x) (g x) (h x)
  lie_add f g h := funext fun x => lie_add (f x) (g x) (h x)
  lie_self f := funext fun x => lie_self (f x)
  leibniz_lie f g h := funext fun x => leibniz_lie (f x) (g x) (h x)

def OMA.x203w7_lieAlg (k L X : Type) [CommRing k] [LieRing L] [LieAlgebra k L] :
    @LieAlgebra k (X → L) _ (OMA.x203w7_lieRing L X) :=
  @LieAlgebra.mk k (X → L) _ (OMA.x203w7_lieRing L X) (Pi.module X (fun _ => L) k)
    (fun t f g => funext fun x => lie_smul t (f x) (g x))

def OMA.x203w7_lieMod (L X M : Type) [LieRing L] [AddCommGroup M] [LieRingModule L M] :
    @LieRingModule (X → L) (X → M) (OMA.x203w7_lieRing L X) _ :=
  @LieRingModule.mk (X → L) (X → M) (OMA.x203w7_lieRing L X) _
    ⟨fun f m x => ⁅f x, m x⁆⟩
    (fun f g m => funext fun x => add_lie (f x) (g x) (m x))
    (fun f m n => funext fun x => lie_add (f x) (m x) (n x))
    (fun f g m => funext fun x => leibniz_lie (f x) (g x) (m x))

theorem OMA.solution : type_of% @OMA.S_mo_477092.main := by
  intro k L _ _ _
  refine ⟨fun X => ?_, fun A _ _ => ?_⟩
  · letI := OMA.x203w7_lieRing L X
    let := OMA.x203w7_lieAlg k L X
    refine ⟨inferInstance, inferInstance, fun f g x => rfl, ?_⟩
    intro M _ _ _ _
    let := OMA.x203w7_lieMod L X M
    refine ⟨inferInstance, ⟨fun t f m => funext fun x => show ⁅t • f x, m x⁆ = t • ⁅f x, m x⁆ from smul_lie t (f x) (m x),
      fun t f m => funext fun x => show ⁅f x, t • m x⁆ = t • ⁅f x, m x⁆ from lie_smul t (f x) (m x)⟩, fun f m x => rfl⟩
  · exact ⟨LieAlgebra.ExtendScalars.instLieRing k A L,
      LieAlgebra.ExtendScalars.instBaseLieAlgebra k A L, fun a b x y => rfl⟩
