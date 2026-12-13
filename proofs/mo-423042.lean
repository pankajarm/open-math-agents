import OMAStatements.S_mo_423042
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

open OMA.S_mo_423042

noncomputable def W8F (R : Type) [CommRing R] (n : ℕ) (c : Fin n) :
    MonoidAlgebra R (Equiv.Perm (Fin n)) :=
  ∑ j : Fin n, MonoidAlgebra.single (Equiv.swap j c) (1 : R)

lemma W8F_conj (R : Type) [CommRing R] (n : ℕ) (τ : Equiv.Perm (Fin n)) (c : Fin n) :
    MonoidAlgebra.single τ (1 : R) * W8F R n c =
      W8F R n (τ c) * MonoidAlgebra.single τ (1 : R) := by
  unfold W8F
  rw [Finset.mul_sum, Finset.sum_mul]
  simp only [MonoidAlgebra.single_mul_single, mul_one]
  exact Fintype.sum_equiv τ _ _ (fun j => by rw [Equiv.mul_swap_eq_swap_mul])

lemma W8_X1 (R : Type) [CommRing R] (m : ℕ) :
    W8F R (m+2) (Fin.castSucc (Fin.last m)) = jmX1 R m + 1 + jmS R m := by
  unfold W8F jmX1 jmS
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Equiv.swap_self,
    Equiv.swap_comm (Fin.last (m+1)), MonoidAlgebra.one_def]
  rfl

lemma W8_X2 (R : Type) [CommRing R] (m : ℕ) :
    W8F R (m+2) (Fin.last (m+1)) = jmX2 R m + 1 := by
  unfold W8F jmX2
  rw [Fin.sum_univ_castSucc, Equiv.swap_self, MonoidAlgebra.one_def]
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_423042.main := by
  intro R _ m
  dsimp only
  have hab : (Fin.castSucc (Fin.last m) : Fin (m+2)) ≠ Fin.last (m+1) :=
    (Fin.castSucc_lt_last _).ne
  have hX1 : jmX1 R m = W8F R (m+2) (Fin.castSucc (Fin.last m)) - 1 - jmS R m := by
    rw [W8_X1]; abel
  have hX2 : jmX2 R m = W8F R (m+2) (Fin.last (m+1)) - 1 := by
    rw [W8_X2]; abel
  have hss : jmS R m * jmS R m = 1 := by
    unfold jmS
    rw [MonoidAlgebra.single_mul_single, Equiv.swap_mul_self, mul_one, MonoidAlgebra.one_def]
  have hsF : ∀ c, jmS R m * W8F R (m+2) c =
      W8F R (m+2) (Equiv.swap (Fin.castSucc (Fin.last m)) (Fin.last (m+1)) c) * jmS R m :=
    fun c => W8F_conj R (m+2) _ c
  refine ⟨?_, hss, ?_, ?_⟩
  · intro σ ha hb
    have hσs : MonoidAlgebra.single σ (1:R) * jmS R m = jmS R m * MonoidAlgebra.single σ 1 := by
      unfold jmS
      rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
        Equiv.mul_swap_eq_swap_mul, ha, hb]
    refine ⟨?_, ?_, hσs⟩
    · rw [hX1, mul_sub, mul_sub, sub_mul, sub_mul, W8F_conj, ha, hσs, mul_one, one_mul]
    · rw [hX2, mul_sub, sub_mul, W8F_conj, hb, mul_one, one_mul]
  · rw [hX2, hX1, mul_sub, sub_mul, sub_mul, hsF, Equiv.swap_apply_right, hss, mul_one, one_mul]
    abel
  · have hcomm : ∀ j : Fin m,
        MonoidAlgebra.single (Equiv.swap j.castSucc.castSucc (Fin.castSucc (Fin.last m))) (1:R) *
          jmX2 R m = jmX2 R m *
        MonoidAlgebra.single (Equiv.swap j.castSucc.castSucc (Fin.castSucc (Fin.last m))) (1:R) := by
      intro j
      have h1 : Fin.last (m+1) ≠ j.castSucc.castSucc := (Fin.castSucc_lt_last _).ne'
      rw [hX2, mul_sub, sub_mul, W8F_conj, mul_one, one_mul,
        Equiv.swap_apply_of_ne_of_ne h1 hab.symm]
    unfold jmX1
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => hcomm j)
