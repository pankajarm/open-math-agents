import OMAStatements.S_arxiv_1905_06602
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_06602.main := by
  intro xC xD yC yD hxC hxD hyC hyD p
  obtain ⟨hxC0, hxC1⟩ := hxC
  obtain ⟨hxD0, hxD1⟩ := hxD
  obtain ⟨hyC0, hyC1⟩ := hyC
  obtain ⟨hyD0, hyD1⟩ := hyD
  set d := 1 - (xC - xD) * (yC - yD) with hd
  have hdpos : 0 < d := by
    have h1 : (xC - xD) * (yC - yD) < 1 := by
      have : |xC - xD| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
      have h2 : |yC - yD| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
      calc (xC - xD) * (yC - yD) ≤ |(xC - xD) * (yC - yD)| := le_abs_self _
        _ = |xC - xD| * |yC - yD| := abs_mul _ _
        _ < 1 := by nlinarith [abs_nonneg (xC - xD), abs_nonneg (yC - yD)]
    linarith
  have hdne : d ≠ 0 := hdpos.ne'
  set x := (xD + (xC - xD) * yD) / d with hxdef
  set y := (yD + (yC - yD) * xD) / d with hydef
  have hx : x = xC * y + xD * (1 - y) := by
    rw [hxdef, hydef]; field_simp; rw [hd]; ring
  have hy : y = yC * x + yD * (1 - x) := by
    rw [hxdef, hydef]; field_simp; rw [hd]; ring
  have heq : OMA.S_arxiv_1905_06602.equilibrium xC xD yC yD =
      ![x * y, x * (1 - y), (1 - x) * y, (1 - x) * (1 - y)] := rfl
  rw [heq]
  have hmv : ∀ q : Fin 4 → ℝ, (OMA.S_arxiv_1905_06602.transition xC xD yC yD).mulVec q =
      ![xC * yC * q 0 + xD * yC * q 1 + xC * yD * q 2 + xD * yD * q 3,
        xC * (1 - yC) * q 0 + xD * (1 - yC) * q 1 + xC * (1 - yD) * q 2 + xD * (1 - yD) * q 3,
        (1 - xC) * yC * q 0 + (1 - xD) * yC * q 1 + (1 - xC) * yD * q 2 + (1 - xD) * yD * q 3,
        (1 - xC) * (1 - yC) * q 0 + (1 - xD) * (1 - yC) * q 1 + (1 - xC) * (1 - yD) * q 2
          + (1 - xD) * (1 - yD) * q 3] := by
    intro q
    ext i
    fin_cases i <;>
      simp [OMA.S_arxiv_1905_06602.transition, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  rw [hmv]
  constructor
  · rintro ⟨_, hsum, hfix⟩
    rw [Fin.sum_univ_four] at hsum
    have e0 := congrFun hfix 0
    have e1 := congrFun hfix 1
    have e2 := congrFun hfix 2
    simp at e0 e1 e2
    have hX1 : p 0 + p 1 = xC * (p 0 + p 2) + xD * (1 - (p 0 + p 2)) := by
      linear_combination (-1 : ℝ) * e0 - e1 + (xD) * hsum
    have hY1 : p 0 + p 2 = yC * (p 0 + p 1) + yD * (1 - (p 0 + p 1)) := by
      linear_combination (-1 : ℝ) * e0 - e2 + (yD) * hsum
    have hXx : p 0 + p 1 = x := by
      have h : (p 0 + p 1) * d = xD + (xC - xD) * yD := by
        rw [hd]; linear_combination hX1 + (xC - xD) * hY1
      rw [hxdef, eq_div_iff hdne, h]
    have hYy : p 0 + p 2 = y := by
      have h : (p 0 + p 2) * d = yD + (yC - yD) * xD := by
        rw [hd]; linear_combination hY1 + (yC - yD) * hX1
      rw [hydef, eq_div_iff hdne, h]
    have ha : p 0 = x * y := by
      have h1 : p 0 * d = (x * y) * d := by
        rw [← hXx, ← hYy, hd]
        linear_combination (-1 : ℝ) * e0 + xD * yD * hsum - (p 0 + p 1) * hY1
          - (yD + (yC - yD) * (p 0 + p 1)) * hX1
      exact mul_right_cancel₀ hdne h1
    have hb : p 1 = x * (1 - y) := by linear_combination hXx - ha
    have hc : p 2 = (1 - x) * y := by linear_combination hYy - ha
    have he : p 3 = (1 - x) * (1 - y) := by
      linear_combination hsum - hXx - hYy + ha
    ext i
    fin_cases i <;> simp [ha, hb, hc, he]
  · rintro rfl
    have hx0 : 0 ≤ x := div_nonneg (by nlinarith) hdpos.le
    have hy0 : 0 ≤ y := div_nonneg (by nlinarith) hdpos.le
    have hx1 : x ≤ 1 := by
      rw [hxdef, div_le_one hdpos, hd]; nlinarith
    have hy1 : y ≤ 1 := by
      rw [hydef, div_le_one hdpos, hd]; nlinarith
    refine ⟨?_, ?_, ?_⟩
    · intro i; fin_cases i <;> simp <;> nlinarith
    · rw [Fin.sum_univ_four]; simp; ring
    · ext i
      fin_cases i <;> simp
      · linear_combination (-y) * hx - (xC * y + xD * (1 - y)) * hy
      · linear_combination (-(1 - (yC * x + yD * (1 - x)))) * hx + x * hy
      · linear_combination (yC * x + yD * (1 - x)) * hx - (1 - x) * hy
      · linear_combination (1 - (yC * x + yD * (1 - x))) * hx + (1 - x) * hy
