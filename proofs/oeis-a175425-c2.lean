import OMAStatements.S_oeis_a175425_c2
import Mathlib.Init

open OMA.S_oeis_a175425_c2

private theorem bound (n t : Nat)
    (h : ∀ i : Fin n, run i.val (t+1) ≥ 10 ∨ run i.val t < 10)
    (m : Nat) (hm : hits m (t+1)) : n ≤ m := by
  apply Nat.le_of_not_gt
  intro he
  have hl : m < n := by omega
  have H : run m (t+1) ≥ 10 ∨ run m t < 10 := h ⟨m,hl⟩
  have hu := hm.1
  have hp := hm.2 t (by omega)
  omega

private theorem witness (m t : Nat)
    (h1 : run m t < 10) (h2 : ∀ i : Fin t, 10 ≤ run m i.val) :
    hits m t := ⟨h1,fun j hj => h2 ⟨j,hj⟩⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a175425_c2.main := by
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_,?_⟩
  · intro t
    have fixed : run 25 t = 25 := by
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [run,ih]
        decide +kernel
    omega
  · intro m h
    have short : ∀ i : Fin 25, run i.val 2 < 10 := by decide +kernel
    apply Nat.le_of_not_gt
    intro he
    have h' : run m 2 < 10 := short ⟨m,by omega⟩
    exact Nat.not_le_of_gt h' (h 2)
  · exact ⟨witness _ _ (by decide) (by decide), fun m _ => Nat.zero_le m⟩
  · exact ⟨witness _ _ (by decide +kernel) (by decide +kernel), bound 10 0 (by decide +kernel)⟩
  · exact ⟨witness _ _ (by decide +kernel) (by decide +kernel), bound 24 1 (by decide +kernel)⟩
  · exact ⟨witness _ _ (by decide +kernel) (by decide +kernel), bound 27 2 (by decide +kernel)⟩
  · exact ⟨witness _ _ (by decide +kernel) (by decide +kernel), bound 33 3 (by decide +kernel)⟩
