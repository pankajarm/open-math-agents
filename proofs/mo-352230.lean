import OMAStatements.S_mo_352230
import Mathlib

namespace OMA.W278c

open Matrix Polynomial

noncomputable def Mc (c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, c], ![c, 0]]

lemma cp (c : ℝ) : (Mc c).charpoly = X ^ 2 - C (c ^ 2) := by
  rw [charpoly_fin_two]
  simp [Mc, trace_fin_two, det_fin_two, sq, sub_eq_add_neg]

lemma rm0 (c : ℝ) (h : c ^ 2 ≠ 1) : (Mc c).charpoly.rootMultiplicity 1 = 0 := by
  rw [cp]
  apply rootMultiplicity_eq_zero
  intro hr
  simp at hr
  exact h (by linarith)

lemma rmpos (c : ℝ) (h : c ^ 2 = 1) : 0 < (Mc c).charpoly.rootMultiplicity 1 := by
  rw [cp]
  rw [rootMultiplicity_pos (X_pow_sub_C_ne_zero (by norm_num) _)]
  simp [h]

def blk : Fin 2 → Fin (0 + 2) := fun i => ⟨i.val, by omega⟩

lemma mom (s : ℕ) (f : Fin s → ℝ) (h1 : OMA.S_mo_352230.average f = 0)
    (h2 : OMA.S_mo_352230.average (fun a => f a ^ 2) = 2) :
    OMA.S_mo_352230.hasMoments blk (fun _ => 2) (fun a => Mc (f a)) := by
  refine ⟨fun a => ⟨?_, ?_⟩, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Mc]
  · intro i j hij hji
    fin_cases i <;> fin_cases j <;> simp [blk, Mc] at hij hji ⊢
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [blk] at hij
    simpa [Mc] using ⟨h1, h2⟩

end OMA.W278c

open OMA.W278c in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_352230.main) := by
  intro H
  have hM := mom 3 ![2, -1, -1] (by simp [OMA.S_mo_352230.average, Fin.sum_univ_succ]; norm_num)
    (by simp [OMA.S_mo_352230.average, Fin.sum_univ_succ]; norm_num)
  have hN := mom 4 ![2, -2, 0, 0] (by simp [OMA.S_mo_352230.average, Fin.sum_univ_succ])
    (by simp [OMA.S_mo_352230.average, Fin.sum_univ_succ]; norm_num)
  have hsurj : Function.Surjective blk := by
    intro b
    exact ⟨⟨b.val, b.isLt⟩, rfl⟩
  have := H 0 2 3 4 (by norm_num) (by norm_num) blk hsurj _ _ _ hM hN 1
  have a1 := rmpos (-1) (by norm_num)
  have b0 := rm0 2 (by norm_num)
  have b1 := rm0 (-2) (by norm_num)
  have b2 := rm0 0 (by norm_num)
  simp only [OMA.S_mo_352230.spectralMass, OMA.S_mo_352230.average, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ] at this
  rw [b0, b1, b2] at this
  generalize Polynomial.rootMultiplicity 1 (Mc (-1)).charpoly = r at this a1
  have hr : (0 : ℝ) < r := by exact_mod_cast a1
  norm_num at this
  linarith

