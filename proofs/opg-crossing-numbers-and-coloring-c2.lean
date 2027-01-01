import OMAStatements.S_opg_crossing_numbers_and_coloring_c2
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_opg_crossing_numbers_and_coloring_c2
open Finset

variable {V C : Type} [Fintype V] [Fintype C] {k : ℕ}

private theorem degCrit {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} (h : critical G r) (x : V) : r ≤ (nbrs G x).card := by
  classical
  by_contra! hs
  obtain ⟨f, hf⟩ := h.2 x
  have ht : ((nbrs G x).image f).card < (univ : Finset (Fin r)).card := by
    rw [card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt card_image_le hs
  obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card ht
  have ho (y : V) (e : G.Adj x y) : f y ≠ i := fun he =>
    hi (mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_univ y,e⟩,he⟩)
  apply h.1
  refine ⟨fun v => if v = x then i else f v, ?_⟩
  intro v w edge
  by_cases hv : v = x
  · subst v
    simpa only [if_true, if_neg (Ne.symm edge.ne)] using (ho w edge).symm
  by_cases hw : w = x
  · subst w
    simpa only [if_true, if_neg hv] using ho v edge.symm
  simpa only [if_neg hv, if_neg hw] using hf v w hv hw edge

variable [DecidableEq V]

-- Sum out one free label while keeping the others fixed.
private theorem peel {u x : V} (ne : u ≠ x) (w : (V → Fin k) → ℕ)
    (hw : ∀ f g, (∀ y, y ≠ x → f y = g y) → w f = w g) :
    k * (∑ f, w f * hit f u x) = ∑ f, w f := by
  classical
  let e := Equiv.funSplitAt x (Fin k)
  rw [← Equiv.sum_comp e.symm (fun f => w f * hit f u x),
    ← Equiv.sum_comp e.symm w, Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [sum_comm, mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro g _
  let a := g ⟨u,ne⟩
  let b := w (e.symm (a,g))
  have he (j : Fin k) : w (e.symm (j,g)) = b := by
    apply hw
    intro y hy
    simp [e, Equiv.funSplitAt, Equiv.piSplitAt, hy]
  have hh (j : Fin k) : hit (e.symm (j,g)) u x = if a = j then 1 else 0 := by
    simp [e, Equiv.funSplitAt, Equiv.piSplitAt, hit, ne, a]
  simp only [he, hh, mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq,
    sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]

private theorem oneHit {x y : V} (ne : x ≠ y) :
    k * (∑ f : V → Fin k, hit f x y) = Fintype.card (V → Fin k) := by
  simpa using peel (k := k) ne (fun _ => 1) (fun _ _ _ => rfl)

private theorem fourHit (u : Fin 4 → V) (hu : Function.Injective u) :
    k^3 * (∑ f : V → Fin k, mono f u) = Fintype.card (V → Fin k) := by
  have nn {a b : Fin 4} (h : a ≠ b) : u a ≠ u b := hu.ne h
  have drop3 := peel (k := k) (u := u 0) (x := u 3) (nn (by decide))
    (fun f => hit f (u 0) (u 1) * hit f (u 0) (u 2)) (by
      intro f g h
      simp only [hit, h (u 0) (nn (by decide)), h (u 1) (nn (by decide)), h (u 2) (nn (by decide))])
  have drop2 := peel (k := k) (u := u 0) (x := u 2) (nn (by decide))
    (fun f => hit f (u 0) (u 1)) (by
      intro f g h
      simp only [hit, h (u 0) (nn (by decide)), h (u 1) (nn (by decide))])
  unfold mono
  rw [show k^3 = k*(k*k) by ring, mul_assoc, mul_assoc, drop3, drop2]
  exact oneHit (nn (by decide))

private theorem countPairs (G : SimpleGraph V) [DecidableRel G.Adj] :
    k * (∑ f : V → Fin k, ∑ v, ∑ w ∈ nbrs G v, hit f v w) =
      (∑ v, (nbrs G v).card) * Fintype.card (V → Fin k) := by
  rw [sum_comm, mul_sum, sum_mul]
  apply sum_congr rfl
  intro x _
  rw [sum_comm, mul_sum]
  calc
    _ = ∑ _y ∈ nbrs G x, Fintype.card (V → Fin k) := by
      refine sum_congr rfl fun y hy => oneHit ?_
      have h : G.Adj x y := (mem_filter.mp hy).2
      exact h.ne
    _ = _ := by rw [sum_const, Nat.nsmul_eq_mul]

private theorem countCross (u : C → Fin 4 → V) (hu : ∀ c, Function.Injective (u c)) :
    k^3 * (∑ f : V → Fin k, ∑ c, mono f (u c)) =
      Fintype.card C * Fintype.card (V → Fin k) := by
  rw [sum_comm, mul_sum]
  simp only [fourHit _ (hu _), sum_const, card_univ, Nat.nsmul_eq_mul]

theorem OMA.solution : type_of% @OMA.S_opg_crossing_numbers_and_coloring_c2.main := by
  intro V C _ _ G _ k hk hcrit u hu he
  classical
  let total := Fintype.card (V → Fin k)
  have good : 0 < total := by
    haveI : Nonempty (V → Fin k) := ⟨fun _ => ⟨0,hk⟩⟩
    exact Fintype.card_pos
  have deg : (9*k) * Fintype.card V ≤ ∑ v, (nbrs G v).card := by
    have HH := sum_le_sum (s := univ) (fun x _ => degCrit hcrit x)
    rw [sum_const, card_univ, Nat.nsmul_eq_mul, mul_comm] at HH
    exact HH
  have raw := Nat.mul_le_mul_left (k^3) (sum_le_sum (s := univ) (fun f _ => he f))
  rw [sum_add_distrib, sum_const, card_univ, Nat.nsmul_eq_mul, ← mul_sum] at raw
  have pairs := countPairs (k := k) G
  have cr := countCross (k := k) u hu
  have mainBound : 3*k^3*Fintype.card V ≤ 2*Fintype.card C := by
    apply Nat.le_of_mul_le_mul_left _ good
    unfold total
    nlinarith only [raw, congrArg (fun x : ℕ => k^2*x) pairs, cr,
      Nat.mul_le_mul_left (k^2 * Fintype.card (V → Fin k)) deg]
  refine ⟨mainBound, ?_⟩
  intro size K hK
  nlinarith only [hK, mainBound, Nat.mul_le_mul_left (3*k^3) size,
    Nat.zero_le (k^4), Nat.zero_le (k^3)]
