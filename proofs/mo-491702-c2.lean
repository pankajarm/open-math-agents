import OMAStatements.S_mo_491702_c2
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Defs

open OMA.S_mo_491702_c2

theorem OMA.solution : type_of% @OMA.S_mo_491702_c2.main := by
  intro s k L A sk pos rep
  let addPowers (v : Fin s → Fin L) : ℕ := ∑ i, ((v i).val + 1)^k
  have sub : A ⊆ Finset.univ.image addPowers := by
    intro n hn
    obtain ⟨limit, p, prime, e⟩ := rep n hn
    have bound (i : Fin s) : p i ≤ L := by
      have small : (p i)^k ≤ ∑ j, (p j)^k := by
        exact Finset.single_le_sum (f := fun j => (p j)^k)
          (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
      rw [← e] at small
      by_contra bad
      have big := Nat.pow_lt_pow_left (Nat.lt_of_not_ge bad) (show k ≠ 0 by omega)
      exact (Nat.not_le_of_lt big) (small.trans limit)
    let v : Fin s → Fin L := fun i => ⟨p i - 1, by
      have hi := (prime i).pos
      have hl := bound i
      omega⟩
    refine Finset.mem_image.mpr ⟨v, Finset.mem_univ _, ?_⟩
    rw [e]
    apply Finset.sum_congr rfl
    intro i _
    have hi : (v i).val + 1 = p i := Nat.sub_add_cancel (prime i).pos
    rw [hi]
  have card : A.card ≤ L^s := by
    have h := (Finset.card_le_card sub).trans Finset.card_image_le
    simpa [Fintype.card_fun] using h
  refine ⟨card, ?_⟩
  calc
    A.card * L ≤ L^s * L := Nat.mul_le_mul_right _ card
    _ = L^(s+1) := (pow_succ L s).symm
    _ ≤ L^k := Nat.pow_le_pow_right pos sk
