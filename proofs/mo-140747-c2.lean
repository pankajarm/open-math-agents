import OMAStatements.S_mo_140747_c2
import Mathlib

namespace IntervalC2

open CategoryTheory OMA.S_mo_140747_c2

variable {K : Type} [Group K]

/-- Weight of an object: `k` on `true`, `1` on `false`. -/
def φ (k : K) (a : Codiscrete Bool) : K := if a.as then k else 1

def mkF (k : K) : Codiscrete Bool ⥤ SingleObj K where
  obj _ := SingleObj.star K
  map {a b} _ := (φ k b * (φ k a)⁻¹ : K)
  map_id a := by
    rw [SingleObj.id_as_one]; exact mul_inv_cancel _
  map_comp {a b c} f g := by
    rw [SingleObj.comp_as_mul]; show φ k c * (φ k a)⁻¹ = (φ k c * (φ k b)⁻¹) * (φ k b * (φ k a)⁻¹)
    group

lemma mkF_gen (k : K) : (mkF k).map gen = k := by
  show φ k ⟨true⟩ * (φ k ⟨false⟩)⁻¹ = k
  simp [φ]

lemma map_eq (F : Codiscrete Bool ⥤ SingleObj K) {a b : Codiscrete Bool} (f : a ⟶ b) :
    F.map f = (φ (F.map gen) b * (φ (F.map gen) a)⁻¹ : K) := by
  obtain ⟨x⟩ := a
  obtain ⟨y⟩ := b
  have hid : ∀ z : Bool, F.map (𝟙 (⟨z⟩ : Codiscrete Bool)) = (1 : K) := fun z => by
    rw [F.map_id, SingleObj.id_as_one]
  cases x <;> cases y
  · simp only [φ, Bool.false_eq_true, ↓reduceIte, inv_one, mul_one]; exact hid false
  · show F.map gen = _
    simp [φ]
  · have h := F.map_comp gen f
    have h2 : (gen ≫ f : (⟨false⟩ : Codiscrete Bool) ⟶ ⟨false⟩) = 𝟙 _ := rfl
    rw [h2, hid false, SingleObj.comp_as_mul] at h
    simp only [φ, Bool.false_eq_true, ↓reduceIte, one_mul]
    exact eq_inv_of_mul_eq_one_left h.symm
  · simp only [φ, ↓reduceIte, mul_inv_cancel]; exact hid true

lemma uniq (F : Codiscrete Bool ⥤ SingleObj K) : F = mkF (F.map gen) := by
  refine CategoryTheory.Functor.ext (fun _ => Subsingleton.elim _ _) fun a b f => ?_
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact map_eq F f

end IntervalC2

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_140747_c2.main := by
  intro K _
  refine ⟨fun k => ⟨IntervalC2.mkF k, IntervalC2.mkF_gen k, fun F hF => ?_⟩, ⟨?_⟩⟩
  · rw [IntervalC2.uniq F, hF]
  · exact ({ toFun := fun F : Codiscrete Bool ⥤ SingleObj K => (show K from F.map OMA.S_mo_140747_c2.gen),
               invFun := IntervalC2.mkF,
               left_inv := fun F => (IntervalC2.uniq F).symm,
               right_inv := fun k => IntervalC2.mkF_gen k } :
        (Codiscrete Bool ⥤ SingleObj K) ≃ K).trans (zpowersHom K)
