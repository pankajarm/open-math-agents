import OMAStatements.S_mo_307106
import Mathlib

namespace OMA.W246J

def s (i j : Fin 3) : ℝ := if j = i + 1 then 1 else if i = j + 1 then -1 else 0

lemma s_anti (i j : Fin 3) : s j i = - s i j := by
  fin_cases i <;> fin_cases j <;> simp [s]

lemma s_shift (i j t : Fin 3) : s (i + t) (j + t) = s i j := by
  fin_cases i <;> fin_cases j <;> fin_cases t <;> simp [s]

lemma reduce (F : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hA : ∀ i j k l, F i j l k = - F i j k l)
    (hB : ∀ i j k l, F j i k l = - F i j k l)
    (hC : ∀ i j k, F i j k 0 + F i j k 1 + F i j k 2 = 0)
    (hD : ∀ j k l, F 0 j k l + F 1 j k l + F 2 j k l = 0) :
    ∀ i j k l, F i j k l = s i j * s k l * F 0 1 0 1 := by
  have h1 : ∀ i j k l, F i j k l = s k l * F i j 0 1 := by
    intro i j k l
    have c0 := hC i j 0
    have c1 := hC i j 1
    have c2 := hC i j 2
    have a00 := hA i j 0 0
    have a11 := hA i j 1 1
    have a22 := hA i j 2 2
    have a01 := hA i j 0 1
    have a02 := hA i j 0 2
    have a12 := hA i j 1 2
    fin_cases k <;> fin_cases l <;> simp [s] <;> linarith
  have h2 : ∀ i j, F i j 0 1 = s i j * F 0 1 0 1 := by
    intro i j
    have c0 := hD 0 0 1
    have c1 := hD 1 0 1
    have c2 := hD 2 0 1
    have a00 := hB 0 0 0 1
    have a11 := hB 1 1 0 1
    have a22 := hB 2 2 0 1
    have a01 := hB 0 1 0 1
    have a02 := hB 0 2 0 1
    have a12 := hB 1 2 0 1
    fin_cases i <;> fin_cases j <;> simp [s] <;> linarith
  intro i j k l
  rw [h1, h2]
  ring

end OMA.W246J

theorem OMA.solution : type_of% @OMA.S_mo_307106.main := by
  intro U hU
  have hrow : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hcol : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have row : ∀ i j : Fin 3, U j 0 * (starRingEnd ℂ) (U i 0) + U j 1 * (starRingEnd ℂ) (U i 1)
      + U j 2 * (starRingEnd ℂ) (U i 2) = if j = i then 1 else 0 := by
    intro i j
    have := congrFun (congrFun hrow j) i
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply, Matrix.one_apply] at this
    simpa [Complex.star_def] using this
  have col : ∀ k l : Fin 3, (starRingEnd ℂ) (U 0 l) * U 0 k + (starRingEnd ℂ) (U 1 l) * U 1 k
      + (starRingEnd ℂ) (U 2 l) * U 2 k = if l = k then 1 else 0 := by
    intro k l
    have := congrFun (congrFun hcol l) k
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply, Matrix.one_apply] at this
    simpa [Complex.star_def] using this
  have key := OMA.W246J.reduce (OMA.S_mo_307106.J U) ?_ ?_ ?_ ?_
  · intro i j k l _ _
    rw [key j i k l, key i j l k, key k l i j, key i j k l, OMA.W246J.s_anti i j,
      OMA.W246J.s_anti k l]
    refine ⟨by ring, by ring, by ring, fun t => ?_, fun t => ?_⟩
    · rw [key (i + t) (j + t) k l, OMA.W246J.s_shift]
    · rw [key i j (k + t) (l + t), OMA.W246J.s_shift]
  · intro i j k l
    unfold OMA.S_mo_307106.J
    rw [← Complex.conj_im]
    congr 1
    simp only [map_mul, Complex.conj_conj]
    ring
  · intro i j k l
    unfold OMA.S_mo_307106.J
    rw [← Complex.conj_im]
    congr 1
    simp only [map_mul, Complex.conj_conj]
    ring
  · intro i j k
    unfold OMA.S_mo_307106.J
    rw [← Complex.add_im, ← Complex.add_im]
    have : U i k * U j 0 * (starRingEnd ℂ) (U i 0) * (starRingEnd ℂ) (U j k) +
        U i k * U j 1 * (starRingEnd ℂ) (U i 1) * (starRingEnd ℂ) (U j k) +
        U i k * U j 2 * (starRingEnd ℂ) (U i 2) * (starRingEnd ℂ) (U j k) =
        U i k * (starRingEnd ℂ) (U j k) * (U j 0 * (starRingEnd ℂ) (U i 0) +
          U j 1 * (starRingEnd ℂ) (U i 1) + U j 2 * (starRingEnd ℂ) (U i 2)) := by ring
    rw [this, row]
    split_ifs with h
    · subst h
      rw [mul_one, Complex.mul_conj]
      exact Complex.ofReal_im _
    · simp
  · intro j k l
    unfold OMA.S_mo_307106.J
    rw [← Complex.add_im, ← Complex.add_im]
    have : U 0 k * U j l * (starRingEnd ℂ) (U 0 l) * (starRingEnd ℂ) (U j k) +
        U 1 k * U j l * (starRingEnd ℂ) (U 1 l) * (starRingEnd ℂ) (U j k) +
        U 2 k * U j l * (starRingEnd ℂ) (U 2 l) * (starRingEnd ℂ) (U j k) =
        U j l * (starRingEnd ℂ) (U j k) * ((starRingEnd ℂ) (U 0 l) * U 0 k +
          (starRingEnd ℂ) (U 1 l) * U 1 k + (starRingEnd ℂ) (U 2 l) * U 2 k) := by ring
    rw [this, col]
    split_ifs with h
    · subst h
      rw [mul_one, Complex.mul_conj]
      exact Complex.ofReal_im _
    · simp

