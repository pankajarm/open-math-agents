import OMAStatements.S_mo_185721
import Mathlib

namespace OMA_H_S

lemma pairs (n : ℕ) (f : Fin n → ℤ) :
    ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2), (f p.1 + f p.2)
      = ((n:ℤ) - 1) * ∑ i, f i := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  have h1 : ∀ i j : Fin n, (if i < j then f i + f j else 0) = (if i < j then f i else 0) + (if i < j then f j else 0) := by
    intro i j; split <;> simp
  simp only [h1, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j : Fin n => if i < j then f j else 0)]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_add_distrib]
  have h2 : ∀ j : Fin n, ((if i < j then f i else 0) + (if j < i then f i else 0)) = f i - (if i = j then f i else 0) := by
    intro j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, not_lt.2 h.le]
    · subst h; simp
    · simp [h, h.ne', not_lt.2 h.le]
  simp only [h2, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_185721.main := by
  intro n x
  have hs : OMA.S_mo_185721.signedUnitSum n x = 2 * ∑ i, x i ^ 2 := by
    unfold OMA.S_mo_185721.signedUnitSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_pair (by decide)]
    ring
  have hl : OMA.S_mo_185721.longRootSum n x = 4 * (((n:ℤ) - 1) * ∑ i, x i ^ 2) := by
    unfold OMA.S_mo_185721.longRootSum
    rw [← OMA_H_S.pairs n (fun i => x i ^ 2), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
    ring
  rw [hs, hl]
  constructor <;> ring
