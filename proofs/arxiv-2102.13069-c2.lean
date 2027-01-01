import OMAStatements.S_arxiv_2102_13069_c2
import Mathlib

namespace WE04F

open OMA.S_arxiv_2102_13069_c2 Finset

theorem sign_mul (a b : Bool) : sign a * sign b = sign (a == b) := by
  cases a <;> cases b <;> simp [sign]

def flip {n : ℕ} (x : SignVector n) : SignVector n ≃ SignVector n where
  toFun r i := r i == x i
  invFun r i := r i == x i
  left_inv r := by funext i; dsimp only; cases r i <;> cases x i <;> rfl
  right_inv r := by funext i; dsimp only; cases r i <;> cases x i <;> rfl

theorem row (n : ℕ) (κ : ℝ) (x : SignVector n) :
    (Finset.univ.filter (fun r : SignVector n =>
      |∑ i : Fin n, sign (r i) * sign (x i)| ≤ κ * Real.sqrt n)).card = rowCount n κ := by
  classical
  unfold rowCount
  refine Finset.card_bij (fun r _ => flip x r) ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    simpa [flip, sign_mul] using hr
  · intro a _ b _ h
    exact (flip x).injective h
  · intro r hr
    refine ⟨(flip x).symm r, ?_, (flip x).apply_symm_apply r⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    have : ∀ i, sign (((flip x).symm r) i) * sign (x i) = sign (r i) := by
      intro i
      simp only [flip, Equiv.coe_fn_symm_mk]
      cases r i <;> cases x i <;> simp [sign]
    simpa [this] using hr

theorem fixed (m n : ℕ) (κ : ℝ) (x : SignVector n)
    (inst : DecidablePred (fun G : SignMatrix m n => satisfies κ G x)) :
    (Finset.univ.filter (fun G : SignMatrix m n => satisfies κ G x)).card = rowCount n κ ^ m := by
  classical
  rw [← row n κ x]
  have : (Finset.univ.filter (fun G : SignMatrix m n => satisfies κ G x)) =
      Fintype.piFinset (fun _ : Fin m => Finset.univ.filter (fun r : SignVector n =>
        |∑ i : Fin n, sign (r i) * sign (x i)| ≤ κ * Real.sqrt n)) := by
    ext G
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    simp only [Finset.mem_univ, true_and, Finset.mem_filter, satisfies]
  rw [this, Fintype.card_piFinset]
  simp

theorem total (m n : ℕ) (κ : ℝ) :
    (∑ G : SignMatrix m n, (partitionCount κ G : ℝ)) = 2 ^ n * (rowCount n κ : ℝ) ^ m := by
  classical
  have h1 : ∀ G : SignMatrix m n, (partitionCount κ G : ℝ) =
      ∑ x : SignVector n, if satisfies κ G x then (1 : ℝ) else 0 := by
    intro G
    unfold partitionCount
    rw [Finset.sum_boole]
  simp only [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ x : SignVector n, (∑ G : SignMatrix m n, if satisfies κ G x then (1 : ℝ) else 0) =
      (rowCount n κ : ℝ) ^ m := by
    intro x
    rw [Finset.sum_boole, fixed m n κ x]
    push_cast
    rfl
  simp only [h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp

end WE04F

theorem OMA.solution : type_of% @OMA.S_arxiv_2102_13069_c2.main :=
  fun m n κ => ⟨fun x inst => WE04F.fixed m n κ x inst, WE04F.total m n κ⟩
