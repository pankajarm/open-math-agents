import OMAStatements.S_mo_233845
import Mathlib
-- Credit: @pankajarm

namespace X216W5G
open OMA.S_mo_233845

variable (A T : Type) [Ring A] [AddCommGroup T] [Module A T]

def eqv1 : letI : Module (Module.End A T)ᵐᵒᵖ (T →ₗ[A] T) := homModule A T T
    (T →ₗ[A] T) ≃ₗ[(Module.End A T)ᵐᵒᵖ] (Module.End A T)ᵐᵒᵖ :=
  letI : Module (Module.End A T)ᵐᵒᵖ (T →ₗ[A] T) := homModule A T T
  { toFun := fun φ => MulOpposite.op φ
    invFun := fun x => MulOpposite.unop x
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

variable (m : ℕ) (X : Type) [AddCommGroup X] [Module A X]
  (i : X →ₗ[A] (Fin m → T)) (p : (Fin m → T) →ₗ[A] X)

def Imap : letI : Module (Module.End A T)ᵐᵒᵖ (T →ₗ[A] X) := homModule A T X
    (T →ₗ[A] X) →ₗ[(Module.End A T)ᵐᵒᵖ] (Fin m → (Module.End A T)ᵐᵒᵖ) :=
  letI : Module (Module.End A T)ᵐᵒᵖ (T →ₗ[A] X) := homModule A T X
  { toFun := fun φ j => MulOpposite.op ((LinearMap.proj j).comp (i.comp φ))
    map_add' := fun φ ψ => by
      funext j
      simp only [Pi.add_apply, ← MulOpposite.op_add]
      congr 1
      ext x; simp
    map_smul' := fun f φ => rfl }

def Pmap : letI : Module (Module.End A T)ᵐᵒᵖ (T →ₗ[A] X) := homModule A T X
    (Fin m → (Module.End A T)ᵐᵒᵖ) →ₗ[(Module.End A T)ᵐᵒᵖ] (T →ₗ[A] X) :=
  letI : Module (Module.End A T)ᵐᵒᵖ (T →ₗ[A] X) := homModule A T X
  { toFun := fun v => p.comp (LinearMap.pi fun j => MulOpposite.unop (v j))
    map_add' := fun v w => by
      ext x; simp [← map_add]; rfl
    map_smul' := fun f v => rfl }

theorem PI (h : p.comp i = LinearMap.id) :
    letI : Module (Module.End A T)ᵐᵒᵖ (T →ₗ[A] X) := homModule A T X
    (Pmap A T m X p).comp (Imap A T m X i) = LinearMap.id := by
  letI : Module (Module.End A T)ᵐᵒᵖ (T →ₗ[A] X) := homModule A T X
  apply LinearMap.ext
  intro φ
  apply LinearMap.ext
  intro x
  change p (fun j => i (φ x) j) = φ x
  exact LinearMap.congr_fun h (φ x)

end X216W5G

theorem OMA.solution : type_of% @OMA.S_mo_233845.main := by
  intro A T _ _ _
  refine ⟨⟨⟨X216W5G.eqv1 A T⟩, ?_⟩, ?_⟩
  · letI : Module (Module.End A T)ᵐᵒᵖ (T →ₗ[A] T) := OMA.S_mo_233845.homModule A T T
    exact Module.Projective.of_equiv' (X216W5G.eqv1 A T).symm
  · intro m X _ _ i p h
    letI : Module (Module.End A T)ᵐᵒᵖ (T →ₗ[A] X) := OMA.S_mo_233845.homModule A T X
    have hPI := X216W5G.PI A T m X i p h
    refine ⟨?_, ?_⟩
    · refine Module.Finite.of_surjective (X216W5G.Pmap A T m X p) ?_
      intro φ
      exact ⟨X216W5G.Imap A T m X i φ, LinearMap.congr_fun hPI φ⟩
    · exact Module.Projective.of_split _ _ hPI
