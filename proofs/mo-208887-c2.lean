import OMAStatements.S_mo_208887_c2
import Mathlib.Data.Set.Basic

open OMA.S_mo_208887_c2

namespace WilsonGames

private theorem tail_iff (A : Payoff) (x : Play) :
    (fun n => x (n+1)) ∈ after A (x 0) ↔ x ∈ A := by
  have hx : (fun n => match n with | 0 => x 0 | i+1 => x (i+1)) = x := by
    funext n
    cases n <;> rfl
  change (fun n => match n with | 0 => x 0 | i+1 => x (i+1)) ∈ A ↔ _
  rw [hx]

private theorem join (A : Payoff) (h : ∀ r, Det (after A r)) : Det A := by
  classical
  by_cases hI : ∃ a : ℕ, ∀ b : ℕ, First (after A (a,b))
  · obtain ⟨a, ha⟩ := hI
    let σ := fun b => Classical.choose (ha b)
    left
    refine ⟨fun l => match l with | [] => a | r :: t => σ r.2 t, ?_⟩
    intro x hx
    have h0 : (x 0).1 = a := hx 0
    apply (tail_iff A x).mp
    have hr : x 0 = (a, (x 0).2) := Prod.ext h0 rfl
    rw [hr]
    apply Classical.choose_spec (ha (x 0).2)
    intro n
    exact hx (n+1)
  · have reply (a : ℕ) : ∃ b : ℕ, Second (after A (a,b)) := by
      by_contra hn
      exact hI ⟨a, fun b => (h (a,b)).resolve_right (fun hb => hn ⟨b, hb⟩)⟩
    let b := fun a => Classical.choose (reply a)
    have win (a : ℕ) : Second (after A (a, b a)) := Classical.choose_spec (reply a)
    let τ := fun a => Classical.choose (win a)
    right
    refine ⟨fun l => match l with | [] => b | r :: t => τ r.1 t, ?_⟩
    intro x hx hmem
    have h0 : (x 0).2 = b (x 0).1 := hx 0
    have hr : x 0 = ((x 0).1, b (x 0).1) := Prod.ext rfl h0
    have hm := (tail_iff A x).mpr hmem
    rw [hr] at hm
    exact Classical.choose_spec (win (x 0).1) (fun i => x (i+1)) (fun n => hx (n+1)) hm

private theorem branch (A : Payoff) (hA : ¬ Det A) :
    ∃ x : Play, ∀ n, ¬ Det (residual A x n) := by
  classical
  have step (B : Payoff) : ∃ r, ¬ Det B → ¬ Det (after B r) := by
    by_cases h : Det B
    · exact ⟨(0,0), fun hn => (hn h).elim⟩
    · by_contra hn
      exact h (join B (fun r => Classical.byContradiction (fun k => hn ⟨r, fun _ => k⟩)))
  let move := fun B => Classical.choose (step B)
  let seq : ℕ → Payoff := Nat.rec A (fun _ B => after B (move B))
  let x : Play := fun n => move (seq n)
  have aux (n : ℕ) : residual A x n = seq n ∧ ¬ Det (seq n) := by
    induction n with
    | zero => exact ⟨rfl, hA⟩
    | succ n ih =>
      refine ⟨?_, Classical.choose_spec (step (seq n)) ih.2⟩
      rw [residual, ih.1]
  exact ⟨x, fun n => (aux n).1.symm ▸ (aux n).2⟩

end WilsonGames

theorem OMA.solution : type_of% @OMA.S_mo_208887_c2.main := by
  intro small chang hsmall
  constructor
  · intro A _ hA
    obtain ⟨x, hx⟩ := WilsonGames.branch A hA
    exact ⟨x, fun n => ⟨hx n, fun hs => hx n (hsmall _ hs)⟩⟩
  · intro he A ha
    by_contra hn
    obtain ⟨x, hx⟩ := WilsonGames.branch A hn
    obtain ⟨n, hn'⟩ := he A ha x
    exact hx n (hsmall _ hn')
