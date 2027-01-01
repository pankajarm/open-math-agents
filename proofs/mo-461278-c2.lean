import OMAStatements.S_mo_461278_c2
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_461278_c2

private theorem rotateI (q : Q) (t : V) :
    rotate (leftI q) t = ((rotate q t).1, -(rotate q t).2.1, -(rotate q t).2.2) := by
  rcases q with ⟨a,b,c,d⟩
  rcases t with ⟨x,y,z⟩
  simp only [rotate, leftI, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ring

private theorem muI {m : ℕ} (q : Fin m → Q) (t : V) :
    mu (leftI ∘ q) t = ((mu q t).1, -(mu q t).2.1, -(mu q t).2.2) := by
  simp only [mu, Function.comp_apply, rotateI, Finset.sum_neg_distrib]

private theorem rotateJ (q : Q) (t : V) :
    rotate (leftJ q) t = (-(rotate q t).1, (rotate q t).2.1, -(rotate q t).2.2) := by
  rcases q with ⟨a,b,c,d⟩
  rcases t with ⟨x,y,z⟩
  simp only [rotate, leftJ, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ring

private theorem muJ {m : ℕ} (q : Fin m → Q) (t : V) :
    mu (leftJ ∘ q) t = (-(mu q t).1, (mu q t).2.1, -(mu q t).2.2) := by
  simp only [mu, Function.comp_apply, rotateJ, Finset.sum_neg_distrib]

theorem OMA.solution : type_of% @OMA.S_mo_461278_c2.main := by
  intro m c
  constructor
  · rintro ⟨⟨q,hq⟩, stable⟩ t
    obtain ⟨hi,hj⟩ := stable q hq
    have i := muI q t
    have j := muJ q t
    rw [hi,hq] at i
    rw [hj,hq] at j
    rcases h : c t with ⟨x,y,z⟩
    rw [h] at i j
    simp only [Prod.mk.injEq] at i j ⊢
    obtain ⟨_,hy,hz⟩ := i
    obtain ⟨hx,_,_⟩ := j
    exact ⟨by linarith, by linarith, by linarith⟩
  intro hc
  constructor
  · refine ⟨fun _ => (0,0,0,0), ?_⟩
    funext t
    rcases t with ⟨x,y,z⟩
    rw [hc]
    simp [mu, rotate]
  intro q hq
  constructor
  · funext t
    rw [muI, hq, hc]
    simp
  · funext t
    rw [muJ, hq, hc]
    simp
