import OMAStatements.S_mo_468311_c2
import Mathlib

namespace T1P468311

open OMA.S_mo_468311_c2

abbrev SL := Matrix.SpecialLinearGroup (Fin 2) ℂ

lemma det_eq (g : SL) : (g : W) 0 0 * (g : W) 1 1 - (g : W) 0 1 * (g : W) 1 0 = 1 := by
  have h := g.2
  rw [Matrix.det_fin_two] at h
  exact h

lemma swap_apply (X : W) : swap X = X.transpose := rfl

lemma mem_triv (X : W) : X ∈ LinearMap.range piTriv ↔ X.transpose = X := by
  constructor
  · rintro ⟨Y, rfl⟩
    ext i j
    simp [piTriv, swap_apply]
    ring
  · intro h
    refine ⟨X, ?_⟩
    ext i j
    have : X j i = X i j := by simpa using congrFun (congrFun h i) j
    simp [piTriv, swap_apply]
    rw [this]; ring

lemma mem_sign (X : W) : X ∈ LinearMap.range piSign ↔ X.transpose = -X := by
  constructor
  · rintro ⟨Y, rfl⟩
    ext i j
    simp [piSign, swap_apply]
    ring
  · intro h
    refine ⟨X, ?_⟩
    ext i j
    have : X j i = -X i j := by simpa using congrFun (congrFun h i) j
    simp [piSign, swap_apply]
    rw [this]; ring

lemma act_apply (g : SL) (X : W) : act g X = (g : W) * X * (g : W).transpose := rfl

lemma isCompl_ts : IsCompl (LinearMap.range piTriv) (LinearMap.range piSign) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro X h1 h2
    rw [mem_triv] at h1
    rw [mem_sign] at h2
    have : X = -X := h1.symm.trans h2
    ext i j
    have := congrFun (congrFun this i) j
    simp at this ⊢
    linear_combination this / 2
  · rw [codisjoint_iff, eq_top_iff]
    intro X _
    rw [Submodule.mem_sup]
    refine ⟨piTriv X, ⟨X, rfl⟩, piSign X, ⟨X, rfl⟩, ?_⟩
    ext i j
    simp [piTriv, piSign, swap_apply]
    ring

def J : W := !![0, 1; -1, 0]

lemma sign_eq_span : LinearMap.range piSign = Submodule.span ℂ {J} := by
  ext X
  rw [mem_sign, Submodule.mem_span_singleton]
  constructor
  · intro h
    refine ⟨X 0 1, ?_⟩
    have h00 := congrFun (congrFun h 0) 0
    have h10 := congrFun (congrFun h 1) 0
    have h11 := congrFun (congrFun h 1) 1
    simp at h00 h10 h11
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J] <;>
      first
      | linear_combination h00 / 2 | linear_combination -h00 / 2
      | linear_combination h11 / 2 | linear_combination -h11 / 2
      | linear_combination h10 | linear_combination -h10
  · rintro ⟨c, rfl⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J]

lemma J_ne : J ≠ 0 := by
  intro h
  have := congrFun (congrFun h 0) 1
  simp [J] at this

lemma finrank_sign : Module.finrank ℂ (LinearMap.range piSign) = 1 := by
  rw [sign_eq_span]
  exact finrank_span_singleton J_ne

lemma finrank_triv : Module.finrank ℂ (LinearMap.range piTriv) = 3 := by
  have h := Submodule.finrank_add_eq_of_isCompl isCompl_ts
  rw [finrank_sign, Module.finrank_matrix] at h
  simp at h
  omega

lemma act_sign (g : SL) (X : W) (hX : X ∈ LinearMap.range piSign) : act g X = X := by
  rw [mem_sign] at hX
  have h00 : X 0 0 = 0 := by
    have := congrFun (congrFun hX 0) 0; simp at this; linear_combination this / 2
  have h11 : X 1 1 = 0 := by
    have := congrFun (congrFun hX 1) 1; simp at this; linear_combination this / 2
  have h10 : X 1 0 = - X 0 1 := by
    have := congrFun (congrFun hX 0) 1; simpa using this
  have hd := det_eq g
  rw [act_apply]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, h00, h11, h10] <;>
    first
    | linear_combination (X 0 1) * hd
    | linear_combination -(X 0 1) * hd
    | ring1

lemma act_triv (g : SL) (X : W) (hX : X ∈ LinearMap.range piTriv) :
    act g X ∈ LinearMap.range piTriv := by
  rw [mem_triv] at hX ⊢
  rw [act_apply, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hX,
    Matrix.mul_assoc]

lemma act_swap (g : SL) : (act g).comp swap = swap.comp (act g) := by
  apply LinearMap.ext
  intro X
  simp only [LinearMap.comp_apply, act_apply, swap_apply]
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

def E11 : W := !![1, 0; 0, 0]
def E22 : W := !![0, 0; 0, 1]
def Q : W := !![0, 1; 1, 0]

noncomputable def D : SL := ⟨!![2, 0; 0, 1 / 2], by norm_num [Matrix.det_fin_two]⟩
def Up : SL := ⟨!![1, 1; 0, 1], by norm_num [Matrix.det_fin_two]⟩
def Lo : SL := ⟨!![1, 0; 1, 1], by norm_num [Matrix.det_fin_two]⟩

lemma comp00 (X : W) : (X 0 0) • E11 =
    (1 / 45 : ℂ) • X + (-1 / 9 : ℂ) • act D X + (4 / 45 : ℂ) • act D (act D X) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [act, LinearMap.coe_mk, AddHom.coe_mk, Matrix.SpecialLinearGroup.coe_mk, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, D, E11] <;> simp <;> ring

lemma comp11 (X : W) : (X 1 1) • E22 =
    (64 / 45 : ℂ) • X + (-16 / 9 : ℂ) • act D X + (16 / 45 : ℂ) • act D (act D X) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [act, LinearMap.coe_mk, AddHom.coe_mk, Matrix.SpecialLinearGroup.coe_mk, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, D, E22] <;> simp <;> ring

lemma decomp (X : W) (h : X.transpose = X) : X = (X 0 0) • E11 + (X 1 1) • E22 + (X 0 1) • Q := by
  have h10 : X 1 0 = X 0 1 := by simpa using congrFun (congrFun h 0) 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [E11, E22, Q, h10]

section
variable (U : Submodule ℂ W) (hs : ∀ g, ∀ X ∈ U, act g X ∈ U)
include hs

lemma c00 (X : W) (hX : X ∈ U) : (X 0 0) • E11 ∈ U := by
  rw [comp00]
  exact U.add_mem (U.add_mem (U.smul_mem _ hX) (U.smul_mem _ (hs _ _ hX)))
    (U.smul_mem _ (hs _ _ (hs _ _ hX)))

lemma c11 (X : W) (hX : X ∈ U) : (X 1 1) • E22 ∈ U := by
  rw [comp11]
  exact U.add_mem (U.add_mem (U.smul_mem _ hX) (U.smul_mem _ (hs _ _ hX)))
    (U.smul_mem _ (hs _ _ (hs _ _ hX)))

lemma c01 (X : W) (hX : X ∈ U) (h : X.transpose = X) : (X 0 1) • Q ∈ U := by
  have e : (X 0 1) • Q = X - (X 0 0) • E11 - (X 1 1) • E22 := by
    have h10 : X 1 0 = X 0 1 := by simpa using congrFun (congrFun h 0) 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [E11, E22, Q, h10]
  rw [e]
  exact U.sub_mem (U.sub_mem hX (c00 U hs X hX)) (c11 U hs X hX)

lemma ones_all (hO : (!![1, 1; 1, 1] : W) ∈ U) : E11 ∈ U ∧ E22 ∈ U ∧ Q ∈ U := by
  have a := c00 U hs _ hO
  have b := c11 U hs _ hO
  have c := c01 U hs _ hO (by ext i j; fin_cases i <;> fin_cases j <;> simp)
  simp at a b c
  exact ⟨a, b, c⟩

lemma from11 (h : E11 ∈ U) : E11 ∈ U ∧ E22 ∈ U ∧ Q ∈ U := by
  apply ones_all U hs
  have := hs Lo E11 h
  convert this using 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [act, LinearMap.coe_mk, AddHom.coe_mk, Matrix.SpecialLinearGroup.coe_mk, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Lo, E11] <;> simp

lemma from22 (h : E22 ∈ U) : E11 ∈ U ∧ E22 ∈ U ∧ Q ∈ U := by
  apply ones_all U hs
  have := hs Up E22 h
  convert this using 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [act, LinearMap.coe_mk, AddHom.coe_mk, Matrix.SpecialLinearGroup.coe_mk, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Up, E22] <;> simp

lemma fromQ (h : Q ∈ U) : E11 ∈ U ∧ E22 ∈ U ∧ Q ∈ U := by
  apply from11 U hs
  have := c00 U hs _ (hs Up Q h)
  have e : act Up Q 0 0 = 2 := by
    simp only [act, LinearMap.coe_mk, AddHom.coe_mk, Matrix.SpecialLinearGroup.coe_mk, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Up, Q]
    norm_num
  rw [e] at this
  have := U.smul_mem (1 / 2 : ℂ) this
  simpa [smul_smul] using this

end

lemma irred (U : Submodule ℂ W) (hU : U ≤ LinearMap.range piTriv)
    (hs : ∀ g, ∀ X ∈ U, act g X ∈ U) : U = ⊥ ∨ U = LinearMap.range piTriv := by
  by_cases hb : U = ⊥
  · exact Or.inl hb
  right
  obtain ⟨X, hX, hX0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  have hT : X.transpose = X := (mem_triv X).1 (hU hX)
  have key : E11 ∈ U ∧ E22 ∈ U ∧ Q ∈ U := by
    by_cases a : X 0 0 = 0
    · by_cases b : X 1 1 = 0
      · have c : X 0 1 ≠ 0 := by
          intro c; apply hX0; rw [decomp X hT, a, b, c]; simp
        apply fromQ U hs
        have := U.smul_mem (X 0 1)⁻¹ (c01 U hs X hX hT)
        simpa [smul_smul, c] using this
      · apply from22 U hs
        have := U.smul_mem (X 1 1)⁻¹ (c11 U hs X hX)
        simpa [smul_smul, b] using this
    · apply from11 U hs
      have := U.smul_mem (X 0 0)⁻¹ (c00 U hs X hX)
      simpa [smul_smul, a] using this
  apply le_antisymm hU
  intro Y hY
  rw [decomp Y ((mem_triv Y).1 hY)]
  exact U.add_mem (U.add_mem (U.smul_mem _ key.1) (U.smul_mem _ key.2.1)) (U.smul_mem _ key.2.2)

end T1P468311

theorem OMA.solution : type_of% @OMA.S_mo_468311_c2.main := by
  exact ⟨T1P468311.act_swap, T1P468311.isCompl_ts, T1P468311.finrank_triv, T1P468311.finrank_sign,
    T1P468311.act_sign, T1P468311.act_triv, T1P468311.irred⟩
