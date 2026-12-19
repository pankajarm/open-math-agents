import OMAStatements.S_mo_470195
import Mathlib
-- Credit: @pankajarm

namespace OMA.P470195
open OMA.S_mo_470195

theorem dot_zero {K : Type} [Lean.Grind.Field K] : ∀ {m : Nat} (y : Fin m → K),
    dot (fun _ => (0 : K)) y = 0 := by
  intro m
  induction m with
  | zero => intro y; rfl
  | succ m ih =>
    intro y
    show (0 : K) * y 0 + dot (fun _ => (0 : K)) (fun i => y i.succ) = 0
    rw [ih]
    grind

theorem dot_patch {K : Type} [Lean.Grind.Field K] : ∀ {m : Nat} (d y : Fin m → K) (i : Fin m) (c : K),
    dot d (patch y i c) = dot d (patch y i 0) + d i * c := by
  intro m
  induction m with
  | zero => intro d y i; exact i.elim0
  | succ m ih =>
    intro d y i c
    show d 0 * patch y i c 0 + dot (fun j => d j.succ) (fun j => patch y i c j.succ)
      = (d 0 * patch y i 0 0 + dot (fun j => d j.succ) (fun j => patch y i 0 j.succ)) + d i * c
    cases i using Fin.cases with
    | zero =>
      have h1 : (fun j : Fin m => patch y 0 c j.succ) = fun j => y j.succ := by
        funext j; simp [patch, Fin.succ_ne_zero]
      have h2 : (fun j : Fin m => patch y 0 (0 : K) j.succ) = fun j => y j.succ := by
        funext j; simp [patch, Fin.succ_ne_zero]
      rw [h1, h2]
      simp only [patch]
      grind
    | succ i =>
      have h1 : ∀ c' : K, (fun j : Fin m => patch y i.succ c' j.succ)
          = patch (fun j => y j.succ) i c' := by
        intro c'; funext j; simp [patch, Fin.succ_inj]
      rw [h1, h1, ih (fun j => d j.succ) (fun j => y j.succ) i c]
      have h0 : ∀ c' : K, patch y i.succ c' 0 = y 0 := by
        intro c'; simp [patch, (Fin.succ_ne_zero i).symm]
      rw [h0, h0]
      grind

theorem patch_self {K : Type} {m : Nat} (y : Fin m → K) (i : Fin m) :
    patch y i (y i) = y := by
  funext j; unfold patch; split_ifs with h
  · rw [h]
  · rfl

theorem patch_patch {K : Type} {m : Nat} (y : Fin m → K) (i : Fin m) (a b : K) :
    patch (patch y i a) i b = patch y i b := by
  funext j; unfold patch; split_ifs <;> rfl

end OMA.P470195

open Lean.Grind OMA.S_mo_470195 in
theorem OMA.solution : type_of% @OMA.S_mo_470195.main := by
  intro K _ n m l r o F hconn x
  refine ⟨?_, ?_⟩
  · intro hx y
    have hfx : (fun _ : Fin n => x o) = x := by funext j; exact (hx j).symm
    unfold eqn
    have hd : (fun j => x (l j) - x (r j)) = fun _ => (0 : K) := by
      funext j; rw [hx (l j), hx (r j)]; grind
    rw [hd, OMA.P470195.dot_zero, hfx]
    grind
  · intro hx
    have : ∃ i, x (l i) ≠ x (r i) := by
      by_contra h
      push Not at h
      exact hx (hconn x h)
    obtain ⟨i, hi⟩ := this
    have hdi : x (l i) - x (r i) ≠ 0 := by
      intro h; apply hi; grind
    refine ⟨i, fun y => patch y i
      (((F (fun _ => x o) - F x) - dot (fun j => x (l j) - x (r j)) (patch y i 0))
        / (x (l i) - x (r i))), ?_, ?_⟩
    · intro y hy
      refine ⟨?_, ?_⟩
      · unfold eqn
        rw [OMA.P470195.dot_patch]
        grind
      · beta_reduce
        rw [OMA.P470195.patch_patch]
        rw [← hy, OMA.P470195.patch_self]
    · intro y hy
      refine ⟨by simp [patch], ?_⟩
      unfold eqn at hy
      beta_reduce
      rw [OMA.P470195.patch_patch]
      have h2 := OMA.P470195.dot_patch (fun j => x (l j) - x (r j)) y i (y i)
      rw [OMA.P470195.patch_self, hy] at h2
      have : ((F (fun _ => x o) - F x) - dot (fun j => x (l j) - x (r j)) (patch y i 0))
          / (x (l i) - x (r i)) = y i := by
        rw [h2]; grind
      rw [OMA.P470195.patch_patch y i 0 0, this, OMA.P470195.patch_self]
