import OMAStatements.S_mo_476811
import Mathlib
-- Credit: @pankajarm

open Polynomial

namespace OMA.X266w1

theorem coeffEx (n : ℕ) (R : Type) [CommRing R] (a : Fin n → R) :
    ∃ f : R[X], ∀ i : Fin n, f.coeff i.val = a i := by
  refine ⟨∑ j : Fin n, monomial j.val (a j), fun i => ?_⟩
  rw [finsetSum_coeff]
  simp only [coeff_monomial, Fin.val_inj]
  simp

theorem dvdIff (n : ℕ) (R : Type) [CommRing R] (f g : R[X]) :
    X^n ∣ f-g ↔ ∀ i : Fin n, f.coeff i.val = g.coeff i.val := by
  rw [X_pow_dvd_iff]
  constructor
  · intro h i
    have := h i.val i.isLt
    rwa [coeff_sub, sub_eq_zero] at this
  · intro h d hd
    rw [coeff_sub, sub_eq_zero]
    exact h ⟨d, hd⟩

theorem notDvdC (n : ℕ) (hn : 2 ≤ n) (k : Type) [Field k] (c : k) (hc : c ≠ 0) :
    ¬ (X : k[X])^n ∣ C c := by
  rw [X_pow_dvd_iff]
  intro h
  have := h 0 (by omega)
  simp at this
  exact hc this

end OMA.X266w1

theorem OMA.solution : type_of% @OMA.S_mo_476811.main := by
  intro n hn
  refine ⟨fun R _ => ⟨OMA.X266w1.coeffEx n R, OMA.X266w1.dvdIff n R⟩, ?_⟩
  intro k _
  refine ⟨?_, dvd_refl _, ?_, ?_⟩
  · rw [X_pow_dvd_iff]
    intro h
    have := h 1 (by omega)
    simp at this
  · intro t a b
    rw [sub_eq_zero, pow_eq_zero_iff (by omega)]
  · intro s t h
    by_contra hst
    have h1 : OMA.S_mo_476811.inFiber n s (C (X - C s)) := by
      unfold OMA.S_mo_476811.inFiber
      simp
    have h2 := (h _).1 h1
    unfold OMA.S_mo_476811.inFiber at h2
    simp only [Polynomial.map_C, coe_evalRingHom, eval_sub, eval_X, eval_C] at h2
    exact OMA.X266w1.notDvdC n hn k (t - s) (sub_ne_zero.2 (Ne.symm hst)) h2
