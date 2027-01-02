import OMAStatements.S_mo_404951_c2
import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Ring
import Mathlib.Logic.ExistsUnique

open OMA.S_mo_404951_c2

private def splitAt (a : ℕ → ℤ) : S → ℕ → ℤ
  | none, _ => 0
  | some k, i => if i ≤ k then (2:ℤ)^(k-i) * a k else 0

private theorem ok (a : ℕ → ℤ) (t : S) : lifts a t (splitAt a t) := by
  intro i
  cases t with
  | none => simp [splitAt,defect]
  | some k =>
    rcases lt_trichotomy i k with h|h|h
    · have ex : k - i = k - (i+1) + 1 := by omega
      simp only [splitAt,defect,if_pos (by omega : i ≤ k),if_pos (by omega : i+1 ≤ k),
        if_neg (by simp [h.ne'] : some k ≠ some i),ex,pow_succ]
      ring
    · subst k
      simp [splitAt,defect]
    · have hn : ¬ i ≤ k := by omega
      have hm : ¬ i+1 ≤ k := by omega
      simp [defect,splitAt,h.ne,hn,hm]

private theorem uniqueSplit {a : ℕ → ℤ} {t : S} {x : ℕ → ℤ}
    (hx : lifts a t x) : x = splitAt a t := by
  let y := splitAt a t
  have hy : lifts a t y := ok a t
  funext i
  change x i = y i
  by_contra h
  have step (k : ℕ) : x k - y k = 2 * (x (k+1) - y (k+1)) := by
    have e := hx k
    have f := hy k
    omega
  have descent (n : ℕ) : x (i+n) ≠ y (i+n) ∧
      (x (i+n)-y (i+n)).natAbs + n ≤ (x i-y i).natAbs := by
    induction n with
    | zero => exact ⟨h,le_rfl⟩
    | succ n ih =>
      have r := step (i+n)
      rw [← Nat.add_assoc i n 1]
      constructor <;> omega
  have := descent ((x i-y i).natAbs+1)
  omega
private theorem boundOnFinite (f : ℕ → ℕ) (N : ℕ) :
    ∃ B, ∀ n < N, f n ≤ B := by
  induction N with
  | zero => exact ⟨0, fun n h => (Nat.not_lt_zero n h).elim⟩
  | succ N ih =>
    obtain ⟨B,h⟩ := ih
    refine ⟨B + f N, ?_⟩
    intro n hn
    by_cases eq : n = N
    · subst n; omega
    · have := h n (by omega)
      omega

theorem OMA.solution : type_of% @OMA.S_mo_404951_c2.main := by
  intro a
  have tail (k : ℕ) (h : a k = 0) (i : ℕ) : splitAt a (some k) i = 0 := by
    simp [splitAt,h]
  have grow (k : ℕ) (h : a k ≠ 0) : k < (splitAt a (some k) 0).natAbs := by
    have g : 1 ≤ (a k).natAbs := by omega
    simp only [splitAt, if_pos (Nat.zero_le k), Nat.sub_zero, Int.natAbs_mul, Int.natAbs_pow]
    exact lt_of_lt_of_le k.lt_two_pow_self (Nat.le_mul_of_pos_right _ g)
  refine ⟨?_,fun t => ⟨_,ok a t,fun _ hx => uniqueSplit hx⟩,?_,?_⟩
  · intro i
    refine ⟨i+1, ?_⟩
    intro n hn
    simp [defect]
    omega
  · constructor
    · rintro ⟨F,hx,hc⟩
      obtain ⟨N,hN⟩ := hc 0
      refine ⟨N,?_⟩
      intro n hn
      have e : F (some n) 0 = F none 0 := hN n hn
      rw [uniqueSplit (hx _),uniqueSplit (hx none)] at e
      by_contra h
      have g := grow n h
      rw [e] at g
      simp [splitAt] at g
    · rintro ⟨N,hN⟩
      exact ⟨splitAt a, ok a, fun i => ⟨N,fun n hn => tail n (hN n hn) i⟩⟩
  · intro T p hp
    constructor
    · rintro ⟨F,B,hx,hb⟩
      refine ⟨B,?_⟩
      intro n hn
      obtain ⟨t,ht⟩ := hp (some n)
      have e := hb t
      rw [uniqueSplit (hx t),ht] at e
      by_contra h
      exact (not_lt_of_ge (le_trans e hn)) (grow n h)
    · rintro ⟨N,hN⟩
      obtain ⟨B,b⟩ := boundOnFinite (fun n => (splitAt a (some n) 0).natAbs) N
      refine ⟨fun t => splitAt a (p t),B,fun t => ok a _,?_⟩
      intro t
      change (splitAt a (p t) 0).natAbs ≤ B
      cases p t with
      | none => exact Nat.zero_le _
      | some n =>
        by_cases l : n < N
        · exact b n l
        · rw [tail n (hN n (by omega))]
          exact Nat.zero_le _
