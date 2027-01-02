import OMAStatements.S_arxiv_2007_08819_c2
import Mathlib.Algebra.Group.Hom.Basic

open OMA.S_arxiv_2007_08819_c2

private theorem fixedOrbit {A : Type} [Group A] {D : A →* A} (p : Pair D) :
    related p (twist p) ↔
      ∃ h, h * p.y = p.y * h ∧ h * p.x * (D h)⁻¹ * p.x⁻¹ = p.y := by
  constructor
  · rintro ⟨h,hx,hy⟩
    change h * p.x * (D h)⁻¹ = p.x * D p.y at hx
    change h * p.y * h⁻¹ = p.y at hy
    refine ⟨h,?_,?_⟩
    · rw [← mul_inv_eq_iff_eq_mul]
      exact hy
    · rw [hx,p.ok,mul_inv_cancel_right]
  · rintro ⟨h,hy,hx⟩
    refine ⟨h,?_,?_⟩
    · change _ = p.x * D p.y
      rw [p.ok]
      exact mul_inv_eq_iff_eq_mul.mp hx
    · exact mul_inv_eq_iff_eq_mul.mpr hy

private theorem fixedFn {A V : Type} [Group A] {D : A →* A}
    (hd : lang D) (f : Pair D → V) (h : invariant f) : f ∘ twist = f := by
  funext p
  exact (h p _ ((fixedOrbit p).mpr (hd p p.y rfl))).symm

theorem OMA.solution : type_of% @OMA.S_arxiv_2007_08819_c2.main := by
  intro A _ D
  refine ⟨fixedOrbit,?_⟩
  intro hd V S f h hf
  rw [fixedFn hd f h]
  refine ⟨hf,?_⟩
  intro B _ E J he j
  exact (fixedFn he (J f) j).symm
