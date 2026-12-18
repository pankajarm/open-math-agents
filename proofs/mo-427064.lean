import OMAStatements.S_mo_427064

namespace OMA.S_mo_427064

private lemma admissible_zero (n : ℕ) : Admissible (n := n) (fun _ => (0, 0)) := by
  refine ⟨by
    letI := Matrix.normedAddCommGroup (m := Fin n) (n := Fin n) (α := ℝ)
    letI := Matrix.normedSpace (m := Fin n) (n := Fin n) (α := ℝ) (R := ℝ)
    exact contDiffOn_const, ?_, ?_⟩
  · intro _ _ A B _ _ _ _ _ v
    unfold push eval
    ext k <;> simp
  · intro _ _ t _ _
    simp

private lemma valid_one_zero (n : ℕ) : Valid (n := n) (1, 0) := by
  refine ⟨Matrix.transpose_one, ?_, ?_⟩
  · simp
  · intro _ _ _; rfl

end OMA.S_mo_427064

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_427064.main) := by
  intro ⟨hgeo, huniq⟩
  let S : (n : ℕ) → OMA.S_mo_427064.Rule n := fun n =>
    if h : n = 1 then h ▸ (fun _ => (0, 0)) else @OMA.S_mo_427064.geodesic n
  have hS : ∀ n, OMA.S_mo_427064.Admissible (S n) := by
    intro n
    dsimp only [S]
    split_ifs with h
    · subst h
      exact OMA.S_mo_427064.admissible_zero 1
    · exact hgeo n
  obtain ⟨c, hc⟩ := huniq S hS
  have h1 := hc 1 (1, 0) (OMA.S_mo_427064.valid_one_zero 1) (fun _ => 1)
  have h2 := hc 2 (1, 0) (OMA.S_mo_427064.valid_one_zero 2) (fun _ => 1)
  have hc0 : c = 0 := by
    have h1' := congrFun (congrArg Prod.fst h1) ⟨0, by omega⟩
    simpa [S, OMA.S_mo_427064.geodesic] using h1'.symm
  have h2' := congrFun (congrArg Prod.fst h2) ⟨0, by omega⟩
  simp [S, OMA.S_mo_427064.geodesic, hc0] at h2'
