import OMAStatements.S_mo_322598_c2
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

open OMA.S_mo_322598_c2

private abbrev MatrixBits (r s : Nat) := (Option (Fin r) × Option (Fin s)) → Bool
private abbrev Smaller (r s : Nat) := Option (Fin r) ⊕ Fin s

private def rel {r s : Nat} (b : MatrixBits r s) : source r s → source r s → Prop
  | .inl i, .inl j => i = j
  | .inr i, .inr j => i = j
  | .inl i, .inr j => b (i,j) = true
  | .inr _, .inl _ => False

private theorem valid {r s : Nat} (b : MatrixBits r s) : orderOn (rel b) := by
  refine ⟨?_,?_,?_⟩
  · intro x
    cases x <;> rfl
  · intro x y
    cases x <;> cases y <;> simp [rel] <;> grind
  · intro x y z
    cases x <;> cases y <;> cases z <;> simp [rel] <;> grind

private def collapse {r s : Nat} : source r s → Smaller r s
  | .inl i => .inl i
  | .inr none => .inl none
  | .inr (some j) => .inr j

private theorem distinctBits {r s : Nat} {U : Type} {H : U → U → Prop}
    (f : MatrixBits r s → source r s → U)
    (hf : ∀ b x y, H (f b x) (f b y) ↔ rel b x y) : Function.Injective f := by
  intro b c e
  funext t
  obtain ⟨i,j⟩ := t
  have h₁ := hf b (.inl i) (.inr j)
  have h₂ := hf c (.inl i) (.inr j)
  rw [e] at h₁
  have he : b (i,j) = true ↔ c (i,j) = true := h₁.symm.trans h₂
  cases hb : b (i,j) <;> cases hc : c (i,j) <;> simp_all

theorem OMA.solution : type_of% @OMA.S_mo_322598_c2.main := by
  intro r s U _ H hu
  let f := fun b : MatrixBits r s => Classical.choose (hu (rel b) (valid b))
  have hf (b : MatrixBits r s) : Function.Injective (f b) ∧
      ∀ x y, H (f b x) (f b y) ↔ rel b x y :=
    Classical.choose_spec (hu (rel b) (valid b))
  have hf' := distinctBits (H := H) f (fun b => (hf b).2)
  let encode : MatrixBits r s ⊕ (Smaller r s → U) → (source r s → U) :=
    Sum.elim f (fun g => g ∘ collapse)
  have disj (b : MatrixBits r s) (g : Smaller r s → U) : f b ≠ g ∘ collapse := by
    intro e
    have he : f b (.inl none) = f b (.inr none) := by rw [e]; rfl
    cases (hf b).1 he
  have inj : Function.Injective encode := by
    intro x y e
    cases x with
    | inl b =>
      cases y with
      | inl c => exact congrArg Sum.inl (hf' e)
      | inr g => exact False.elim (disj b g e)
    | inr g =>
      cases y with
      | inl b => exact False.elim (disj b g e.symm)
      | inr h =>
        change g ∘ collapse = h ∘ collapse at e
        apply congrArg Sum.inr
        funext t
        cases t with
        | inl i => exact congrFun e (.inl i)
        | inr j => exact congrFun e (.inr (some j))
  have bound := Fintype.card_le_of_injective encode inj
  simpa [MatrixBits,Smaller,source,Fintype.card_fun] using bound
