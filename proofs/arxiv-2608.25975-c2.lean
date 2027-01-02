import OMAStatements.S_arxiv_2608_25975_c2

open OMA.S_arxiv_2608_25975_c2

private theorem parity {R : Type} [CommRing R] [NoZeroDivisors R]
    (two : (2:R) ≠ 0) (E : Data R) (h : valid E) :
    E.order % 2 = if E.negative then 1 else 0 := by
  obtain ⟨unit,lead,below,sym⟩ := h
  have vanish (k : Nat) (hk : k ≤ E.order) :
      convolution E.series E.completion E.order k = 0 := by
    induction k with
    | zero => rfl
    | succ i ih =>
      rw [convolution, ih (by omega), below i (by omega), zero_mul, zero_add]
  have nz : coefficient E E.order ≠ 0 := by
    rw [coefficient, convolution, vanish _ (Nat.le_refl _), Nat.sub_self, zero_add]
    exact mul_ne_zero lead unit
  have distinct : coefficient E E.order ≠ -coefficient E E.order := by
    intro he
    apply mul_ne_zero two nz
    rw [two_mul, ← sub_neg_eq_add, sub_eq_zero]
    exact he
  have eq := sym E.order
  cases sgn : E.negative <;> by_cases even : E.order % 2 = 0 <;>
    simp [sgn, even, distinct, Ne.symm distinct] at eq ⊢ <;> omega

private theorem aggregate {R : Type} (family : List (Data R))
    (h : ∀ E ∈ family, E.order % 2 = if E.negative then 1 else 0)
    (k : ∀ E ∈ family, E.order ≤ 1 → E.rank = E.order) :
    2*family.length + (family.filter Data.negative).length ≤
      2*(family.filter fun E => E.rank == E.order).length + (family.map Data.order).sum := by
  induction family with
  | nil => simp
  | cons E tail ih =>
    have parityE := h E (List.mem_cons_self ..)
    have small := k E (List.mem_cons_self ..)
    have rest := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      (fun x hx => k x (List.mem_cons_of_mem _ hx))
    cases hn : E.negative <;> by_cases eq : E.rank = E.order <;>
      simp [hn, eq] at parityE ⊢ <;> omega

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_25975_c2.main := by
  intro R _ _ two family h k good minus total
  have sign := fun E he => parity two E (h E he)
  have bound : 2*family.length + minus ≤ 2*good + total := aggregate family sign k
  refine ⟨sign,bound,?_⟩
  omega
