import OMAStatements.S_mo_236866_c2
import Mathlib

namespace MO236866C2

open OMA.S_mo_236866_c2

theorem card_ker {K : Type} [Field K] [Fintype K] {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) :
    Nat.card (LinearMap.ker A.mulVecLin) = Fintype.card K ^ (n - A.rank) := by
  classical
  rw [Nat.card_eq_fintype_card]
  have h1 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.card_eq_pow_finrank (K := K) (V := LinearMap.ker A.mulVecLin)]
  congr 1
  rw [Matrix.rank] at *
  simp only [Module.finrank_fin_fun] at h1
  omega

theorem count {K : Type} [Field K] [Fintype K] {m n : ℕ} (A : Matrix (Fin m) (Fin n) K)
    (b : Fin m → K) (x0 : Fin n → K) (h0 : A.mulVec x0 = b) :
    numSolutions A b = Fintype.card K ^ (n - A.rank) := by
  classical
  rw [← card_ker A, numSolutions]
  refine Nat.card_congr
    { toFun := fun x => ⟨x.1 - x0, by simp [Matrix.mulVec_sub, x.2, h0]⟩
      invFun := fun y => ⟨y.1 + x0, by
        have := y.2
        simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at this
        simp [Matrix.mulVec_add, this, h0]⟩
      left_inv := fun x => by ext; simp
      right_inv := fun y => by ext; simp }

theorem zero_of {K : Type} [Field K] [Fintype K] {m n : ℕ} (A : Matrix (Fin m) (Fin n) K)
    (b : Fin m → K) (h : ¬ ∃ x, A.mulVec x = b) : numSolutions A b = 0 := by
  classical
  rw [numSolutions, Nat.card_eq_zero]
  left
  exact ⟨fun x => h ⟨x.1, x.2⟩⟩

theorem rank_le {K : Type} [Field K] {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) : A.rank ≤ n := by
  simpa using A.rank_le_card_width

end MO236866C2

open MO236866C2 in
theorem OMA.solution : type_of% @OMA.S_mo_236866_c2.main := by
  classical
  refine ⟨fun K _ _ m n A b => ?_, fun m n A b => ?_⟩
  · by_cases h : ∃ x, A.mulVec x = b
    · obtain ⟨x0, h0⟩ := h
      exact Or.inr (count A b x0 h0)
    · exact Or.inl (zero_of A b h)
  · by_cases h : ∃ x, A.mulVec x = b
    · obtain ⟨x0, h0⟩ := h
      rw [count A b x0 h0, ZMod.card]
      have hr := rank_le A
      constructor
      · intro ho
        refine ⟨⟨x0, h0⟩, ?_⟩
        by_contra hne
        have : 0 < n - A.rank := by omega
        obtain ⟨k, hk⟩ : ∃ k, n - A.rank = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos this).symm⟩
        rw [hk] at ho
        have he : Even (2 ^ (k + 1)) := (Nat.even_pow' (by omega)).mpr even_two
        exact (Nat.not_odd_iff_even.mpr he) ho
      · rintro ⟨-, hr'⟩
        rw [hr', Nat.sub_self, pow_zero]
        exact odd_one
    · rw [zero_of A b h]
      simp [h]
