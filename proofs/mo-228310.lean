import OMAStatements.S_mo_228310
import Mathlib.Tactic

theorem OMA.solution : type_of% @OMA.S_mo_228310.main := by
  intro F V I _ _ _ _ _ P hcard hne hidem horth
  classical
  have hex : ∀ i, ∃ x, P i x ≠ 0 := by
    intro i
    by_contra h
    push_neg at h
    exact hne i (LinearMap.ext h)
  choose y hy using hex
  have hPv : ∀ i j, P i (P j (y j)) = if i = j then P j (y j) else 0 := by
    intro i j
    split_ifs with h
    · subst h
      exact hidem i (y i)
    · exact horth i j h (y j)
  have hli : LinearIndependent F (fun i => P i (y i)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h1 := congrArg (P i) hc
    simp only [map_sum, map_smul, hPv, smul_ite, smul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, map_zero] at h1
    exact (smul_eq_zero.mp h1).resolve_right (hy i)
  let b := basisOfLinearIndependentOfCardEqFinrank' (K := F) _ hli hcard
  have hb : ∀ j, b j = P j (y j) := by
    intro j
    simp [b]
  refine ⟨b, fun T hT i => ⟨b.repr (T (y i)) i, ?_⟩⟩
  rw [hb]
  calc T (P i (y i)) = P i (T (y i)) := (hT i (y i)).symm
    _ = P i (∑ j, b.repr (T (y i)) j • b j) := by rw [b.sum_repr]
    _ = b.repr (T (y i)) i • P i (y i) := by
      simp only [map_sum, map_smul, hb, hPv, smul_ite, smul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
