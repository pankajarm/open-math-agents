import OMAStatements.S_mo_488011

namespace OMA.S_mo_488011.Proof

private lemma unified (S : StableCat) (T : ThomSystem S) (r : Int)
    (F : MadsenTillmannFamily T r) (d : Nat) :
    S.DistTri (S.shift (-r) (MT F d)) (MT F (d + 1)) (T.suspInf (F.B (d + 1))) ∧
    S.DistTri (MT F (d + 1)) (T.suspInf (F.B (d + 1))) (S.shift (1 - r) (MT F d)) ∧
    S.DistTri (S.shift (r - 1) (T.suspInf (F.B (d + 1)))) (MT F d) (S.shift r (MT F (d + 1))) := by
  have h1 : S.DistTri (S.shift (-r) (MT F d)) (MT F (d + 1)) (T.suspInf (F.B (d + 1))) := by
    have h := F.sphere_thom_tri d (T.negB (F.gamma (d + 1)))
    rw [F.pull_neg_gamma d, T.Th_triv, T.add_neg_zero, T.Th_zero] at h
    exact h
  have h2 : S.DistTri (MT F (d + 1)) (T.suspInf (F.B (d + 1))) (S.shift (1 - r) (MT F d)) := by
    have h := S.rot_right h1
    rw [S.shift_add, show (1 : Int) + -r = 1 - r by omega] at h
    exact h
  have h3 : S.DistTri (S.shift (r - 1) (T.suspInf (F.B (d + 1)))) (MT F d) (S.shift r (MT F (d + 1))) := by
    have h := S.shift_tri r (S.rot_left h1)
    rw [S.shift_add, S.shift_add, show r + (-1 : Int) = r - 1 by omega,
      show r + -r = 0 by omega, S.shift_zero] at h
    exact h
  exact ⟨h1, h2, h3⟩

end OMA.S_mo_488011.Proof

theorem OMA.solution : type_of% @OMA.S_mo_488011.main := by
  refine ⟨OMA.S_mo_488011.Proof.unified, ?_, ?_, ?_⟩
  · intro S T F d
    rcases OMA.S_mo_488011.Proof.unified S T 1 F d with ⟨_, h2, h3⟩
    rw [show (1 : Int) - 1 = 0 by rfl, S.shift_zero] at h2 h3
    exact ⟨h2, h3⟩
  · intro S T F d
    rcases OMA.S_mo_488011.Proof.unified S T 2 F d with ⟨_, h2, h3⟩
    exact ⟨h2, h3⟩
  · intro S T F d
    rcases OMA.S_mo_488011.Proof.unified S T 4 F d with ⟨_, h2, h3⟩
    exact ⟨h2, h3⟩
