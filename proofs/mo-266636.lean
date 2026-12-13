import OMAStatements.S_mo_266636
import Mathlib

-- Credit: @pankajarm

namespace X213w1G

open OMA.S_mo_266636

lemma cons_comp_succ_succAbove {p : ℕ} (n : ℤ) (e : Fin (p + 1) → ℤ) (j : Fin (p + 1)) :
    (Fin.cons n e : Fin (p + 2) → ℤ) ∘ j.succ.succAbove = Fin.cons n (e ∘ j.succAbove) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp
  · simp [Fin.succ_succAbove_succ]

lemma cons_comp_castSucc {p : ℕ} (n : ℤ) (e : Fin (p + 1) → ℤ) :
    (Fin.cons n e : Fin (p + 2) → ℤ) ∘ Fin.castSucc = Fin.cons n (e ∘ Fin.castSucc) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp
  · simp

lemma cons_comp_succ {p : ℕ} (n : ℤ) (e : Fin (p + 1) → ℤ) :
    (Fin.cons n e : Fin (p + 2) → ℤ) ∘ Fin.succ = e := by
  funext i; simp

lemma homotopy {k : Type*} [CommRing k] (n : ℤ) (p : ℕ) (f : (Fin (p + 1) → ℤ) → k)
    (e : Fin (p + 1) → ℤ) :
    barDiff n (p + 1) f (Fin.cons n e) + barDiff n p (fun e' => f (Fin.cons n e')) e = f e := by
  unfold barDiff
  rw [Fin.sum_univ_succ]
  simp only [cons_comp_succ_succAbove, cons_comp_castSucc, cons_comp_succ, Fin.cons_succ,
    Fin.cons_zero, Fin.castSucc_zero, ← Fin.succ_castSucc, ← Fin.succ_last, if_true,
    Fin.succAbove_zero, Fin.val_succ, Fin.val_zero]
  have hs : (∑ x : Fin p, (-1 : k) ^ ((x : ℕ) + 1 + 1) *
      (if e x.castSucc = e x.succ then f (Fin.cons n (e ∘ x.succ.succAbove)) else 0)) =
      -∑ x : Fin p, (-1 : k) ^ ((x : ℕ) + 1) *
      (if e x.castSucc = e x.succ then f (Fin.cons n (e ∘ x.succ.succAbove)) else 0) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [pow_succ]; ring
  rw [hs]
  have hc : (n = e 0) ↔ (e 0 = n) := eq_comm
  simp only [hc]
  split_ifs <;> ring

end X213w1G

theorem OMA.solution : type_of% @OMA.S_mo_266636.main := by
  intro k _ n hn
  have h2 : ∀ (p : ℕ) (f : (Fin (p + 1) → ℤ) → k),
      (fun e : Fin (p + 1) → ℤ =>
        OMA.S_mo_266636.barDiff n (p + 1) f (Fin.cons n e) +
        OMA.S_mo_266636.barDiff n p (fun e' => f (Fin.cons n e')) e) = f :=
    fun p f => funext fun e => X213w1G.homotopy n p f e
  refine ⟨fun f hf => ?_, h2, fun p f hf => ⟨fun e' => f (Fin.cons n e'), ?_⟩⟩
  · funext x
    have := congrFun hf (fun _ => n)
    unfold OMA.S_mo_266636.barDiff at this
    simp [hn] at this
    rw [Subsingleton.elim x ((fun _ => n) ∘ Fin.succ)]
    exact this
  · have := h2 p f
    funext e
    have h := congrFun this e
    simp only [hf, Pi.zero_apply, zero_add] at h
    exact h
