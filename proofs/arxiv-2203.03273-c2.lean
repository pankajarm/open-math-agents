import OMAStatements.S_arxiv_2203_03273_c2
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

open OMA.S_arxiv_2203_03273_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_03273_c2.main := by
  intro r N b w T C hN lower upper
  let D := N*(r+1)
  have pos : 0 < D := Nat.mul_pos hN (Nat.succ_pos _)
  have box (t : Nat) : (t+1)^r ≤ count N b w (D*t) := by
    have size : N*t ≤ D*t := Nat.mul_le_mul_right t
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    let F := fun (x : Fin r → Fin (t+1)) (i : Fin r) =>
      (⟨N * (x i).val, Nat.lt_succ_of_le ((Nat.mul_le_mul_left N
        (Nat.le_of_lt_succ (x i).isLt)).trans size)⟩ : Fin (D*t+1))
    have card : (t+1)^r = (Finset.univ : Finset (Fin r → Fin (t+1))).card := by
      simp
    rw [card]
    unfold count
    apply Finset.card_le_card_of_injOn F
    · intro x _
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · have h := Finset.sum_le_sum (s := Finset.univ)
          (fun i _ => Nat.le_of_lt_succ (x i).isLt)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] at h
        dsimp [F,D]
        rw [← Finset.mul_sum, Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (h.trans (Nat.mul_le_mul_right _ (Nat.le_succ r)))
      · dsimp [F,D]
        rw [← Finset.mul_sum, Nat.mul_assoc N (r+1), ← Nat.mul_sub_left_distrib]
        exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
          (Finset.dvd_sum fun _ _ => dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
    · intro x _ y _ eq
      funext i
      apply Fin.ext
      exact Nat.eq_of_mul_eq_mul_left hN (congrArg Fin.val (congrFun eq i))
  refine ⟨⟨⟨C, fun m => (lower m).trans (upper m)⟩, D, pos, box⟩,
    ⟨C, upper⟩, D, pos, fun t => (box t).trans (lower _)⟩
