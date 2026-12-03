import OMAStatements.S_mo_378391
import Mathlib

noncomputable def OMA.W201.pt (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, y]

theorem OMA.W201.dist_pt (a b c d : ℝ) :
    dist (OMA.W201.pt a b) (OMA.W201.pt c d) = Real.sqrt ((a - c) ^ 2 + (b - d) ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  simp [OMA.W201.pt, Fin.sum_univ_two, Real.dist_eq, sq_abs]

noncomputable def OMA.W201.sq : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![OMA.W201.pt 0 0, OMA.W201.pt 1 0, OMA.W201.pt 1 1, OMA.W201.pt 0 1]

theorem OMA.W201.key (S : Finset (Fin 4 × Fin 4)) (h1 : ∀ e ∈ S, e.1 < e.2) (h2 : S.card ≤ 5)
    (h3 : ∀ q : Fin 4 → EuclideanSpace ℝ (Fin 2),
        (∀ e ∈ S, dist (q e.1) (q e.2) = dist (OMA.W201.sq e.1) (OMA.W201.sq e.2)) →
        ∀ i j, dist (q i) (q j) = dist (OMA.W201.sq i) (OMA.W201.sq j)) : False := by
  have hL : ∃ e ∈ ({(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} : Finset (Fin 4 × Fin 4)),
      e ∉ S := by
    by_contra hc
    push Not at hc
    have := Finset.card_le_card hc
    rw [show ({(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} : Finset (Fin 4 × Fin 4)).card = 6
      by rfl] at this
    omega
  obtain ⟨e, he, heS⟩ := hL
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · have := h3 ![OMA.W201.pt 0 0, OMA.W201.pt 1 2, OMA.W201.pt 1 1, OMA.W201.pt 0 1] ?_ 0 1
    · simp [OMA.W201.sq, OMA.W201.dist_pt] at this <;> norm_num at this <;>
        nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num),
          Real.sqrt_nonneg 2, Real.sqrt_nonneg 5]
    · rintro ⟨i, j⟩ hij
      have hlt := h1 _ hij
      fin_cases i <;> fin_cases j <;> simp at hlt <;>
        first | exact absurd hij heS | (simp [OMA.W201.sq, OMA.W201.dist_pt] <;> norm_num)
  · have := h3 ![OMA.W201.pt 1 1, OMA.W201.pt 1 0, OMA.W201.pt 1 1, OMA.W201.pt 0 1] ?_ 0 2
    · simp [OMA.W201.sq, OMA.W201.dist_pt] at this <;> norm_num at this <;>
        nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num),
          Real.sqrt_nonneg 2, Real.sqrt_nonneg 5]
    · rintro ⟨i, j⟩ hij
      have hlt := h1 _ hij
      fin_cases i <;> fin_cases j <;> simp at hlt <;>
        first | exact absurd hij heS | (simp [OMA.W201.sq, OMA.W201.dist_pt] <;> norm_num)
  · have := h3 ![OMA.W201.pt 2 0, OMA.W201.pt 1 0, OMA.W201.pt 1 1, OMA.W201.pt 0 1] ?_ 0 3
    · simp [OMA.W201.sq, OMA.W201.dist_pt] at this <;> norm_num at this <;>
        nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num),
          Real.sqrt_nonneg 2, Real.sqrt_nonneg 5]
    · rintro ⟨i, j⟩ hij
      have hlt := h1 _ hij
      fin_cases i <;> fin_cases j <;> simp at hlt <;>
        first | exact absurd hij heS | (simp [OMA.W201.sq, OMA.W201.dist_pt] <;> norm_num)
  · have := h3 ![OMA.W201.pt 0 0, OMA.W201.pt (-1) 0, OMA.W201.pt 1 1, OMA.W201.pt 0 1] ?_ 1 2
    · simp [OMA.W201.sq, OMA.W201.dist_pt] at this <;> norm_num at this <;>
        nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num),
          Real.sqrt_nonneg 2, Real.sqrt_nonneg 5]
    · rintro ⟨i, j⟩ hij
      have hlt := h1 _ hij
      fin_cases i <;> fin_cases j <;> simp at hlt <;>
        first | exact absurd hij heS | (simp [OMA.W201.sq, OMA.W201.dist_pt] <;> norm_num)
  · have := h3 ![OMA.W201.pt 0 0, OMA.W201.pt 0 1, OMA.W201.pt 1 1, OMA.W201.pt 0 1] ?_ 1 3
    · simp [OMA.W201.sq, OMA.W201.dist_pt] at this <;> norm_num at this <;>
        nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num),
          Real.sqrt_nonneg 2, Real.sqrt_nonneg 5]
    · rintro ⟨i, j⟩ hij
      have hlt := h1 _ hij
      fin_cases i <;> fin_cases j <;> simp at hlt <;>
        first | exact absurd hij heS | (simp [OMA.W201.sq, OMA.W201.dist_pt] <;> norm_num)
  · have := h3 ![OMA.W201.pt 0 0, OMA.W201.pt 1 0, OMA.W201.pt 1 (-1), OMA.W201.pt 0 1] ?_ 2 3
    · simp [OMA.W201.sq, OMA.W201.dist_pt] at this <;> norm_num at this <;>
        nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num),
          Real.sqrt_nonneg 2, Real.sqrt_nonneg 5]
    · rintro ⟨i, j⟩ hij
      have hlt := h1 _ hij
      fin_cases i <;> fin_cases j <;> simp at hlt <;>
        first | exact absurd hij heS | (simp [OMA.W201.sq, OMA.W201.dist_pt] <;> norm_num)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_378391.main) := by
  intro h
  obtain ⟨S, h1, h2, h3⟩ := h 4 (by norm_num) OMA.W201.sq
  exact OMA.W201.key S h1 (by simpa using h2) h3
