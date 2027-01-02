import OMAStatements.S_mo_222079_c2
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_222079_c2

set_option maxHeartbeats 1000000 in
private lemma dist :
    ∀ x : X, (∑ p : Handle, if shift p + x = 0 then 1 else 0 : ℕ)
      = 9 + 9 * (if x = 0 then 1 else 0) := by decide +kernel

private def closedTuple (h : ℕ) :=
  ∑ f : Tuple h, if total f = 0 then 1 else 0

set_option maxHeartbeats 850000 in
private lemma count_all (h : ℕ) : 3 * closedTuple h = 36^h + 2 * 9^h := by
  induction h with
  | zero => simp [closedTuple, total]
  | succ h ih =>
    have n : Fintype.card (Tuple h) = 36^h := by
      rw [Fintype.card_fun, Fintype.card_fin]
      congr 1
    have step : closedTuple (h+1) = 36^h * 9 + 9 * closedTuple h := by
      unfold closedTuple
      rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (h+1) => Handle)),
        Fintype.sum_prod_type, Finset.sum_comm]
      have e (f : Tuple h) :
          (∑ p : Handle, if total (Fin.cons p f) = 0 then 1 else 0 : ℕ)
          = 9 + 9 * (if total f = 0 then 1 else 0) := by
        have add (p : Handle) : total (Fin.cons p f) = shift p + total f := by
          simp only [total, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
        simp_rw [add]
        exact dist (total f)
      change (∑ f : Tuple h, ∑ p : Handle, if total (Fin.cons p f) = 0 then 1 else 0 : ℕ) = _
      simp_rw [e]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, n, smul_eq_mul,
        Finset.mul_sum]
    rw [step, pow_succ, pow_succ]
    linarith

set_option maxHeartbeats 1000000 in
private lemma fixedDist : ∀ x : X,
    (∑ p : Handle, if fixes x p then 1 else 0 : ℕ) = 4 := by decide +kernel

private lemma fixedCount (h : ℕ) (x : X) :
    (∑ f : Tuple h, if common x f then 1 else 0 : ℕ) = 4^h := by
  have e (f : Tuple h) : (∏ i, if fixes x (f i) then 1 else 0 : ℕ) =
      if common x f then 1 else 0 := by
    by_cases hf : common x f
    · rw [if_pos hf]
      exact Finset.prod_eq_one (fun i _ => if_pos (hf i))
    · rw [if_neg hf]
      obtain ⟨i,hi⟩ := not_forall.mp hf
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  have ee := Fintype.prod_sum (fun (_ : Fin h) (p : Handle) =>
    if fixes x p then (1:ℕ) else 0)
  simp only [fixedDist, Finset.prod_const, Finset.card_univ, Fintype.card_fin, e] at ee
  exact ee.symm

private def base : Handle := ((0,false),(0,false))

set_option maxHeartbeats 1000000 in
private lemma baseOnly : ∀ p : Handle, ∀ x y : X, x ≠ y → fixes x p → fixes y p →
    p = base := by decide +kernel

private lemma relation : ∀ (p : Handle) (x : X),
    act p.1 (act p.2 x) = shift p + act p.2 (act p.1 x) := by decide +kernel

private lemma point {h : ℕ} (f : Tuple h) :
    (if total f = 0 then 1 else 0) + 2 * (if f = (fun _ => base) then 1 else 0) =
    (if total f = 0 ∧ (∀ x, ¬ common x f) then 1 else 0) +
      (∑ x : X, if common x f then 1 else 0 : ℕ) := by
  by_cases he : f = fun _ => base
  · subst f
    have hh (x : X) : common x (fun _ : Fin h => base) := by
      intro i
      simp [fixes, act, base]
    have hb : shift base = 0 := by decide +kernel
    have hc : total (fun _ : Fin h => base) = 0 := by simp [total,hb]
    have hee : ¬ (total (fun _ : Fin h => base) = 0 ∧
        ∀ x, ¬common x (fun _ : Fin h => base)) := fun e => e.2 0 (hh 0)
    rw [if_pos hc, if_pos rfl, if_neg hee]
    have ef (x : X) : (if common x (fun _ : Fin h => base) then 1 else 0 : ℕ) = 1 :=
      if_pos (hh x)
    simp_rw [ef]
    rw [Finset.sum_const, Finset.card_univ]
    decide
  rw [if_neg he]
  by_cases hg : ∀ x, ¬ common x f
  · simp [hg]
  obtain ⟨x,hx⟩ : ∃ x, common x f := Classical.byContradiction fun a =>
    hg (fun x hx => a ⟨x,hx⟩)
  have ht : total f = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hrel := relation (f i) x
    rw [(hx i).2, (hx i).1, (hx i).2] at hrel
    exact add_right_cancel (hrel.symm.trans (zero_add x).symm)
  rw [Finset.sum_eq_single x]
  · have hh : ¬ (total f = 0 ∧ (∀ y, ¬ common y f)) := fun z => hg z.2
    rw [if_pos ht, if_neg hh, if_pos hx]
  · intro y _ hne
    exact if_neg fun hy => he (funext fun i => baseOnly (f i) y x hne (hy i) (hx i))
  · exact fun hn => (hn (Finset.mem_univ x)).elim

theorem OMA.solution : type_of% @OMA.S_mo_222079_c2.main := by
  refine ⟨relation, ?_⟩
  intro h
  have hh := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
    (fun (f : Tuple h) _ => point f)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_comm (f := fun (f : Tuple h) x => if common x f then 1 else (0:ℕ))] at hh
  simp only [fixedCount, Finset.sum_const, Finset.card_univ, X, ZMod.card, smul_eq_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at hh
  unfold labelled
  have hi := count_all h
  unfold closedTuple at hi
  linarith
