import OMAStatements.S_mo_418779
import Mathlib

namespace OMA.W208

open CategoryTheory

abbrev GA := SingleObj (Multiplicative (ZMod 2))

def arrA : Fin 2 ≃ OMA.S_mo_418779.ArrowIndex GA where
  toFun i := ⟨SingleObj.star _, SingleObj.star _, Multiplicative.ofAdd (i : ZMod 2)⟩
  invFun s := (Multiplicative.toAdd s.2.2 : ZMod 2)
  left_inv i := rfl
  right_inv s := by
    obtain ⟨x, y, g⟩ := s
    cases x; cases y; rfl

def arrB : Fin 2 ≃ OMA.S_mo_418779.ArrowIndex (Discrete (Fin 2)) where
  toFun i := ⟨⟨i⟩, ⟨i⟩, 𝟙 _⟩
  invFun s := s.1.as
  left_inv i := rfl
  right_inv s := by
    obtain ⟨⟨x⟩, ⟨y⟩, g⟩ := s
    have h : x = y := Discrete.eq_of_hom g
    subst h
    have : g = 𝟙 _ := Subsingleton.elim _ _
    subst this
    rfl

def A : OMA.S_mo_418779.TwoArrowGroupoid := ⟨GA, arrA⟩
def B : OMA.S_mo_418779.TwoArrowGroupoid := ⟨Discrete (Fin 2), arrB⟩

lemma regA (f : Fin 2 → ℂ) : OMA.S_mo_418779.regular A f = !![f 0, f 1; f 1, f 0] := by
  ext i j
  simp only [OMA.S_mo_418779.regular]
  split_ifs with h
  · fin_cases i <;> fin_cases j
    · rfl
    · rfl
    · rfl
    · simp only [eqToHom_refl, Category.id_comp]
      exact congrArg f (by decide)
  · exact absurd rfl h

lemma regB (f : Fin 2 → ℂ) : OMA.S_mo_418779.regular B f = !![f 0, 0; 0, f 1] := by
  ext i j
  simp only [OMA.S_mo_418779.regular]
  split_ifs with h
  · fin_cases i <;> fin_cases j
    · rfl
    · exact absurd (congrArg Discrete.as h) (by decide)
    · exact absurd (congrArg Discrete.as h) (by decide)
    · rfl
  · fin_cases i <;> fin_cases j
    · exact absurd rfl h
    · rfl
    · rfl
    · exact absurd rfl h

lemma not_equiv : ¬ Nonempty (A.Obj ≌ B.Obj) := by
  rintro ⟨e⟩
  have hst : e.inverse.obj (⟨0⟩ : Discrete (Fin 2)) = e.inverse.obj (⟨1⟩ : Discrete (Fin 2)) :=
    Subsingleton.elim (α := GA) _ _
  have g : (⟨0⟩ : Discrete (Fin 2)) ⟶ ⟨1⟩ :=
    (e.counitIso.app ⟨0⟩).inv ≫ eqToHom (congrArg e.functor.obj hst) ≫ (e.counitIso.app ⟨1⟩).hom
  exact absurd (Discrete.eq_of_hom g) (by decide)

noncomputable def cc : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

lemma cc2 : cc ^ 2 = 1 / 2 := by
  unfold cc
  rw [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num)]
  push_cast
  ring

lemma star_cc : star cc = cc := by
  unfold cc
  exact Complex.conj_ofReal _

noncomputable def UU : Matrix (Fin 2) (Fin 2) ℂ := !![cc, cc; cc, -cc]

lemma star_UU : star UU = UU := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [UU, star_cc]

lemma UU_mem : UU ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_UU]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [UU, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> simp [cc2]

lemma conj_eq (a b : ℂ) : UU * !![a, b; b, a] * star UU = !![a + b, 0; 0, a - b] := by
  rw [star_UU]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [UU, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> simp only [cc2] <;> ring

end OMA.W208

open OMA.W208 in
theorem OMA.solution : type_of% @OMA.S_mo_418779.main := by
  refine ⟨A, B, not_equiv, UU, UU_mem, ?_⟩
  ext M
  constructor
  · rintro ⟨_, ⟨f, rfl⟩, rfl⟩
    refine ⟨![f 0 + f 1, f 0 - f 1], ?_⟩
    simp only [regA, regB, conj_eq]
    simp
  · rintro ⟨g, rfl⟩
    refine ⟨_, ⟨![(g 0 + g 1) / 2, (g 0 - g 1) / 2], rfl⟩, ?_⟩
    simp only [regA, regB, conj_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
