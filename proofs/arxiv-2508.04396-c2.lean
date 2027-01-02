import OMAStatements.S_arxiv_2508_04396_c2

open OMA.S_arxiv_2508_04396_c2

private def rel (d : Int) (A B : Coeff) :=
  ∀ i j : Int, j+d ≤ i → A (i+1) * B j ≤ A i * B (j+1)

private theorem plusL {d : Int} {A B C : Coeff}
    (h : rel d A C) (k : rel d B C) : rel d (sum A B) C := by
  intro i j ij
  simp only [sum, Nat.add_mul]
  exact Nat.add_le_add (h _ _ ij) (k _ _ ij)

private theorem plusR {d : Int} {A B C : Coeff}
    (h : rel d A B) (k : rel d A C) : rel d A (sum B C) := by
  intro i j ij
  simp only [sum, Nat.mul_add]
  exact Nat.add_le_add (h _ _ ij) (k _ _ ij)

private theorem lower {A B : Coeff} (h : rel 0 A B) : rel 1 A B :=
  fun i j ij => h i j (by omega)

private theorem diag {A : Coeff} (h : rel 1 A A) : rel 0 A A := by
  intro i j ij
  by_cases eq : i = j
  · subst j
    exact Nat.le_of_eq (Nat.mul_comm _ _)
  exact h i j (by omega)

private theorem shiftL {A B : Coeff} (h : rel 0 A B) : rel 1 (shift A) B := by
  intro i j ij
  unfold shift
  rw [show i+1-1 = i-1+1 by omega]
  exact h _ _ (by omega)

private theorem shiftR {A B : Coeff} (h : rel 1 A B) : rel 0 A (shift B) := by
  intro i j ij
  unfold shift
  rw [show j+1-1 = j-1+1 by omega]
  exact h _ _ (by omega)

private theorem stripInvariant {A B : Coeff} (h : Strip A B) :
    rel 1 A A ∧ rel 1 B B ∧ rel 0 B A ∧ rel 1 A B := by
  induction h with
  | start =>
    have init : rel 0 atom atom := by
      intro i j ij
      by_cases e : i + 1 = 0
      · have nz : j ≠ 0 := by omega
        simp [atom, nz]
      · simp [atom, e]
    exact ⟨lower init, lower init, init, lower init⟩
  | @weighted A B _ ih =>
    obtain ⟨aa,bb,ba,ab⟩ := ih
    have sb := shiftR bb
    have asb := lower (shiftR ab)
    have sbb := shiftL (diag bb)
    have ss := shiftL sb
    exact ⟨plusL (plusR aa asb) (plusR (shiftL ba) ss),
      bb, plusR ba sb, plusL ab sbb⟩
  | @plain A B _ ih =>
    obtain ⟨aa,bb,ba,ab⟩ := ih
    exact ⟨aa, plusL (plusR aa ab) (plusR (lower ba) bb),
      plusL (diag aa) ba, plusR aa ab⟩

private theorem fromDiag {A : Coeff} (h : rel 1 A A) : logConcave A := by
  intro i
  rw [Nat.mul_comm (A (i-1))]
  have t := h i (i-1) (by omega)
  rw [show i-1+1 = i by omega] at t
  exact t

theorem OMA.solution : type_of% @OMA.S_arxiv_2508_04396_c2.main := by
  intro A B h
  obtain ⟨aa, bb, ba, ab⟩ := stripInvariant h
  refine ⟨fromDiag aa, fromDiag bb, ?_⟩
  intro i
  have t := ab i (i-1) (by omega)
  rw [show i-1+1 = i by omega] at t
  exact ⟨ba i i (by omega), t⟩
