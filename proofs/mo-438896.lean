import OMAStatements.S_mo_438896
import Mathlib

namespace OMA_H_O
open OMA.S_mo_438896

theorem step (a n : ℕ) (hn : 0 < n) : Nat.dist (a%n) ((a+1)%n) + n*(a/n) ≤ 1 + n*((a+1)/n) := by
  have h1 := Nat.div_add_mod a n
  have h2 := Nat.mod_lt a hn
  by_cases hr : a%n + 1 < n
  · have e : a + 1 = (a%n+1) + n*(a/n) := by omega
    rw [e, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hn, Nat.mod_eq_of_lt hr,
      Nat.div_eq_of_lt hr]
    simp only [Nat.dist, Nat.zero_add]
    omega
  · have e : a + 1 = 0 + n*(a/n+1) := by rw [Nat.mul_add]; omega
    rw [e, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hn]
    simp only [Nat.dist, Nat.zero_mod, Nat.zero_div, Nat.mul_add]
    omega

theorem key (n s : ℕ) (hn : 0 < n) : ∀ k, (∑ i ∈ Finset.range k, (1 + Nat.dist ((i+s)%n) ((i+1+s)%n)))
    + n*(s/n) ≤ 2*k + n*((k+s)/n) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have := step (k+s) n hn
    have e : k+1+s = k+s+1 := by omega
    rw [e]
    omega

theorem runl {n : ℕ} (h : ℕ) : ∀ (j : ℕ) (b : Bool) (x : ZMod n), run h (b,x) j =
    (b, if b then x - ((h % 2^j : ℕ) : ZMod n) else x + ((h % 2^j : ℕ) : ZMod n)) := by
  intro j
  induction j with
  | zero => intro b x; cases b <;> simp [run, Nat.mod_one]
  | succ j ih =>
    intro b x
    simp only [run]
    rw [ih, Nat.mod_pow_succ]
    rcases Nat.mod_two_eq_zero_or_one (h / 2^j) with hb | hb <;> cases b <;>
      simp [hb, cross] <;> ring

end OMA_H_O

open OMA.S_mo_438896 in
theorem OMA.solution : type_of% @OMA.S_mo_438896.main := by
  intro m d hmd
  have arr : ∀ (p : Pos (m+1)) (u : ZMod (m+1) × Bool),
      arrive d p u = (xor p.1 u.2, if p.1 then p.2 - u.1 else p.2 + u.1) := by
    rintro ⟨s, x⟩ ⟨u, b⟩
    simp only [arrive]
    rw [OMA_H_O.runl]
    have e : u.val % 2^d = u.val := Nat.mod_eq_of_lt (lt_of_lt_of_le (ZMod.val_lt u) hmd)
    rw [e, ZMod.natCast_zmod_val]
    cases s <;> cases b <;> simp [cross]
  have bij1 : ∀ p : Pos (m+1), Function.Bijective (arrive d p) := by
    rintro ⟨s, x⟩
    rw [Function.bijective_iff_has_inverse]
    refine ⟨fun q => (if s then x - q.2 else q.2 - x, xor s q.1), ?_, ?_⟩
    · rintro ⟨u, b⟩
      rw [arr]
      cases s <;> cases b <;> simp
    · rintro ⟨t, y⟩
      rw [arr]
      cases s <;> cases t <;> simp
  refine ⟨?_, bij1, ?_, ⟨?_, ?_, ?_⟩⟩
  · intro s hs
    unfold scanCost
    have hn : 0 < m+1 := by omega
    have hk := OMA_H_O.key (m+1) s hn (m+1-1)
    rw [Nat.div_eq_of_lt hs] at hk
    rw [Nat.mod_eq_of_lt hs]
    have h3 := Nat.mul_div_le (m+1-1+s) (m+1)
    have h4 := Nat.mod_lt (m+1-1+s) hn
    omega
  · rintro ⟨u, b⟩
    rw [Function.bijective_iff_has_inverse]
    refine ⟨fun q => (xor q.1 b, if xor q.1 b then q.2 + u else q.2 - u), ?_, ?_⟩
    · rintro ⟨s, x⟩
      simp only [arr]
      cases s <;> cases b <;> simp
    · rintro ⟨t, y⟩
      simp only [arr]
      cases t <;> cases b <;> simp
  · intro x y s t
    exact (bij1 (s, x)).existsUnique (t, y)
  · intro passes i j
    unfold visitCost
    apply Nat.mul_le_mul_left
    have := i.isLt
    have := j.isLt
    omega
  · intro passes
    unfold visitBudget visitCost
    ring
