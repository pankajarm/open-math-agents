import OMAStatements.S_mo_57629
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_57629

theorem x200w6_card_eq (n : ℕ) (i j : Fin n) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ i = j)).card =
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ i = i)).card := by
  apply Finset.card_bij (fun σ _ => Equiv.swap i j * σ)
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    rw [Equiv.Perm.mul_apply, hσ, Equiv.swap_apply_right]
  · intro a _ b _ h
    exact mul_left_cancel h
  · intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
    refine ⟨Equiv.swap i j * τ, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Equiv.Perm.mul_apply, hτ, Equiv.swap_apply_left]
    · rw [← mul_assoc, Equiv.swap_mul_self, one_mul]

theorem x200w6_card (n : ℕ) (hn : 1 ≤ n) (i j : Fin n) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ i = j)).card = (n - 1).factorial := by
  have htot : ∑ k : Fin n, (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ i = k)).card
      = n.factorial := by
    rw [← Finset.card_eq_sum_card_fiberwise (fun σ _ => Finset.mem_univ (σ i))]
    simp [Fintype.card_perm]
  simp_rw [x200w6_card_eq n i] at htot
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at htot
  rw [x200w6_card_eq n i j]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.factorial_succ] at htot
  simp only [Nat.add_sub_cancel]
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos m) htot

theorem x200w6_row (n : ℕ) (hn : 1 ≤ n) (i : Fin n) (g : Fin n → ℝ) :
    ∑ σ : Equiv.Perm (Fin n), g (σ i) = ((n - 1).factorial : ℝ) * ∑ j : Fin n, g j := by
  rw [← Finset.sum_fiberwise Finset.univ (fun σ : Equiv.Perm (Fin n) => σ i)
    (fun σ => g (σ i)), Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.sum_congr rfl (g := fun _ => g j)]
  · rw [Finset.sum_const, x200w6_card n hn i j, nsmul_eq_mul]
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    rw [hσ]

theorem x200w6_sol : type_of% @main := by
  intro n hn A
  rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => x200w6_row n hn i (A i))

end OMA.S_mo_57629

theorem OMA.solution : type_of% @OMA.S_mo_57629.main := OMA.S_mo_57629.x200w6_sol
