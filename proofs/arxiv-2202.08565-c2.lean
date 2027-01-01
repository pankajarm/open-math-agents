import OMAStatements.S_arxiv_2202_08565_c2
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Field.Defs

open OMA.S_arxiv_2202_08565_c2 Finset

private theorem growth (r : ℕ) (h : 2 ≤ r) : r+1 < 2^r := by
  induction r, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    omega

theorem OMA.solution : type_of% @OMA.S_arxiv_2202_08565_c2.main := by
  classical
  intro K V J _ _ _ _ d r hd hr x nz sep bound
  have card : Fintype.card J ≤ r+1 := by
    by_contra fail
    have many : r+2 ≤ (univ : Finset J).card := by rw [card_univ]; omega
    obtain ⟨S,_,hs⟩ := exists_subset_card_eq many
    obtain ⟨c,⟨i,hi,hc⟩,rel⟩ := bound S hs
    obtain ⟨h,hh⟩ := nz i
    have chooseForm : ∀ j, ∃ l : V →ₗ[K] K, l (x i) ≠ 0 ∧ (i ≠ j → l (x j) = 0) := by
      intro j
      by_cases e : i = j
      · exact ⟨h,hh,fun hn => False.elim (hn e)⟩
      obtain ⟨l,a,b⟩ := sep i j e
      exact ⟨l,a,fun _ => b⟩
    choose l hl using chooseForm
    have ht : (S.erase i).card = r+1 := by rw [card_erase_of_mem hi,hs]; omega
    have eq := rel (S.erase i) ht l h
    rw [Finset.sum_eq_single_of_mem i hi] at eq
    · have non : (∏ j ∈ S.erase i, l j (x i)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun j _ => (hl j).1)
      exact (mul_ne_zero hc (mul_ne_zero non (pow_ne_zero _ hh))) eq
    · intro j hj ne
      rw [Finset.prod_eq_zero (mem_erase.mpr ⟨ne,hj⟩) ((hl j).2 ne.symm),zero_mul,mul_zero]
  refine ⟨card,?_⟩
  intro a ha count
  have power : 2^r ≤ Fintype.card J := by
    have e := Finset.prod_le_prod (s := univ) (f := fun _ : Fin r => 2)
      (g := a) (fun i _ => Nat.zero_le _) (fun i _ => ha i)
    simpa [count] using e
  have small : r ≤ 1 := by
    by_contra h
    have := growth r (by omega)
    omega
  rcases Nat.eq_zero_or_pos r with hz|hp
  · subst r
    exact Or.inl ⟨rfl,by simpa using count⟩
  · have : r = 1 := by omega
    subst r
    simp only [pow_one] at power
    refine Or.inr ⟨rfl,by omega,?_⟩
    intro i
    have e : (∏ i : Fin 1, a i) = a i := by simp [Subsingleton.elim i 0]
    omega
