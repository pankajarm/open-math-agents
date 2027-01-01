import OMAStatements.S_oeis_a289018_c2
import Mathlib

/-!
One pass of the rules keeps a prefix a prefix as long as the prefix ends in 0: the parse of the
prefix is independent of what follows it, and a single leftover 0 is replaced by a block that again
begins with 0. Every iterate ends in 0 and begins with 0, 0, so the iterates form a chain of prefixes
and letter i is settled by iterate i + 1. The first three terms are then read off by Nat.nth_count.
-/

namespace OMAproof289018

open OMA.S_oeis_a289018_c2

private def EZ (u : List ℕ) : Prop := ∀ x, u.getLast? = some x → x = 0

private lemma ez_cons (x : ℕ) (u : List ℕ) (h : EZ u) (hx : u = [] → x = 0) :
    EZ (x :: u) := by
  intro y hy
  match u with
  | [] => simp at hy; rw [← hy]; exact hx rfl
  | z :: t => rw [List.getLast?_cons_cons] at hy; exact h y hy

private lemma ez_tail (x : ℕ) (u : List ℕ) (h : EZ (x :: u)) : EZ u := by
  intro y hy
  match u with
  | [] => simp at hy
  | z :: t => exact h y (by rw [List.getLast?_cons_cons]; exact hy)

private lemma step_cons (x : ℕ) (l : List ℕ)
    (h1 : ∀ (l' : List ℕ), x = 0 → l = 0 :: l' → False)
    (h2 : ∀ (l' : List ℕ), x = 0 → l = 1 :: l' → False)
    (h3 : ∀ (l' : List ℕ), x = 1 → l = 0 :: l' → False) :
    step (x :: l) = x :: step l := by
  match x, l with
  | 0, [] => rfl
  | 1, [] => rfl
  | (x+2), [] => rfl
  | 0, 0 :: l' => exact absurd rfl (fun h => h1 l' rfl h)
  | 0, 1 :: l' => exact absurd rfl (fun h => h2 l' rfl h)
  | 1, 0 :: l' => exact absurd rfl (fun h => h3 l' rfl h)
  | 0, (y+2) :: l' => rfl
  | 1, (y+1) :: l' => rfl
  | (x+2), y :: l' => rfl

private lemma step_ne_nil : ∀ u : List ℕ, u ≠ [] → step u ≠ [] := by
  intro u
  induction u using step.induct with
  | case1 l ih => intro _; show (0 :: 0 :: 1 :: 0 :: step l) ≠ []; simp
  | case2 l ih => intro _; show (0 :: 1 :: 0 :: step l) ≠ []; simp
  | case3 l ih => intro _; show (0 :: 0 :: 0 :: step l) ≠ []; simp
  | case4 x l h1 h2 h3 ih => intro _; rw [step_cons x l h1 h2 h3]; simp
  | case5 => intro h; exact absurd rfl h

private lemma step_ez : ∀ u : List ℕ, EZ u → EZ (step u) := by
  intro u
  induction u using step.induct with
  | case1 l ih =>
    intro h
    show EZ (0 :: 0 :: 1 :: 0 :: step l)
    have hl := ih (ez_tail _ _ (ez_tail _ _ h))
    exact ez_cons _ _ (ez_cons _ _ (ez_cons _ _ (ez_cons _ _ hl (by simp)) (by simp))
      (by simp)) (by simp)
  | case2 l ih =>
    intro h
    show EZ (0 :: 1 :: 0 :: step l)
    have hl := ih (ez_tail _ _ (ez_tail _ _ h))
    exact ez_cons _ _ (ez_cons _ _ (ez_cons _ _ hl (by simp)) (by simp)) (by simp)
  | case3 l ih =>
    intro h
    show EZ (0 :: 0 :: 0 :: step l)
    have hl := ih (ez_tail _ _ (ez_tail _ _ h))
    exact ez_cons _ _ (ez_cons _ _ (ez_cons _ _ hl (by simp)) (by simp)) (by simp)
  | case4 x l h1 h2 h3 ih =>
    intro h
    rw [step_cons x l h1 h2 h3]
    refine ez_cons _ _ (ih (ez_tail _ _ h)) ?_
    intro hnil
    have hlnil : l = [] := by
      by_contra hc
      exact step_ne_nil l hc hnil
    subst hlnil
    exact h x (by simp)
  | case5 => intro _; intro y hy; simp [step] at hy

private lemma step_prefix : ∀ u : List ℕ, EZ u → ∀ r : List ℕ, step u <+: step (u ++ r) := by
  intro u
  induction u using step.induct with
  | case1 l ih =>
    intro h r
    obtain ⟨w, hw⟩ := ih (ez_tail _ _ (ez_tail _ _ h)) r
    refine ⟨w, ?_⟩
    show (0 :: 0 :: 1 :: 0 :: step l) ++ w = step (0 :: 0 :: (l ++ r))
    show (0 :: 0 :: 1 :: 0 :: (step l ++ w)) = 0 :: 0 :: 1 :: 0 :: step (l ++ r)
    rw [hw]
  | case2 l ih =>
    intro h r
    obtain ⟨w, hw⟩ := ih (ez_tail _ _ (ez_tail _ _ h)) r
    refine ⟨w, ?_⟩
    show (0 :: 1 :: 0 :: (step l ++ w)) = 0 :: 1 :: 0 :: step (l ++ r)
    rw [hw]
  | case3 l ih =>
    intro h r
    obtain ⟨w, hw⟩ := ih (ez_tail _ _ (ez_tail _ _ h)) r
    refine ⟨w, ?_⟩
    show (0 :: 0 :: 0 :: (step l ++ w)) = 0 :: 0 :: 0 :: step (l ++ r)
    rw [hw]
  | case4 x l h1 h2 h3 ih =>
    intro h r
    match l with
    | [] =>
      have hx : x = 0 := h x (by simp)
      subst hx
      have key : ∀ s : List ℕ, step [0] <+: step (0 :: s) := by
        intro s
        match s with
        | [] => exact List.prefix_rfl
        | 0 :: l' => exact ⟨0 :: 1 :: 0 :: step l', rfl⟩
        | 1 :: l' => exact ⟨1 :: 0 :: step l', rfl⟩
        | (y+2) :: l' =>
          refine ⟨step ((y+2) :: l'), ?_⟩
          rw [step_cons 0 ((y+2) :: l') (by simp) (by simp) (by simp)]
          rfl
      simpa using key r
    | y :: l' =>
      obtain ⟨w, hw⟩ := ih (ez_tail _ _ h) r
      refine ⟨w, ?_⟩
      rw [step_cons x (y :: l') h1 h2 h3]
      have hcons : (x :: y :: l') ++ r = x :: (y :: l' ++ r) := by simp
      rw [hcons, step_cons x (y :: l' ++ r) (by
        intro l'' hx0 hcon; exact h1 l' hx0 (by simpa using congrArg (fun t => t.take 1) hcon)) (by
        intro l'' hx0 hcon; exact h2 l' hx0 (by simpa using congrArg (fun t => t.take 1) hcon)) (by
        intro l'' hx1 hcon; exact h3 l' hx1 (by simpa using congrArg (fun t => t.take 1) hcon))]
      show x :: (step (y :: l') ++ w) = x :: step ((y :: l') ++ r)
      rw [hw]
  | case5 => intro _ r; simp [step]

private lemma len_le : ∀ u : List ℕ, u.length ≤ (step u).length := by
  intro u
  induction u using step.induct with
  | case1 l ih => show (0 :: 0 :: l).length ≤ (0 :: 0 :: 1 :: 0 :: step l).length; simp; omega
  | case2 l ih => show (0 :: 1 :: l).length ≤ (0 :: 1 :: 0 :: step l).length; simp; omega
  | case3 l ih => show (1 :: 0 :: l).length ≤ (0 :: 0 :: 0 :: step l).length; simp; omega
  | case4 x l h1 h2 h3 ih => rw [step_cons x l h1 h2 h3]; simp; omega
  | case5 => simp [step]

private lemma iter_zz : ∀ n : ℕ, ∃ l : List ℕ, iter n = 0 :: 0 :: l := by
  intro n
  induction n with
  | zero => exact ⟨[], rfl⟩
  | succ n ih =>
    obtain ⟨l, hl⟩ := ih
    exact ⟨1 :: 0 :: step l, by rw [iter, hl]; rfl⟩

private lemma iter_ez : ∀ n : ℕ, EZ (iter n) := by
  intro n
  induction n with
  | zero => intro x hx; simp [iter] at hx; omega
  | succ n ih => exact step_ez _ ih

private lemma iter_len : ∀ n : ℕ, 2 * n + 2 ≤ (iter n).length := by
  intro n
  induction n with
  | zero => simp [iter]
  | succ n ih =>
    obtain ⟨l, hl⟩ := iter_zz n
    have h1 : (iter (n+1)).length = 4 + (step l).length := by
      rw [iter, hl]; show (0 :: 0 :: 1 :: 0 :: step l).length = 4 + (step l).length; simp; omega
    have h2 := len_le l
    have h3 : (iter n).length = 2 + l.length := by rw [hl]; simp; omega
    omega

private lemma iter_prefix_succ : ∀ n : ℕ, iter n <+: iter (n + 1) := by
  intro n
  induction n with
  | zero => show ([0, 0] : List ℕ) <+: step [0, 0]; exact ⟨[1, 0], rfl⟩
  | succ n ih =>
    obtain ⟨w, hw⟩ := ih
    have := step_prefix (iter n) (iter_ez n) w
    rw [hw] at this
    exact this

private lemma iter_prefix : ∀ n m : ℕ, n ≤ m → iter n <+: iter m := by
  intro n m h
  induction m with
  | zero => obtain rfl : n = 0 := by omega
            exact List.prefix_rfl
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le h with heq | hlt
    · rw [heq]
    · exact (ih (by omega)).trans (iter_prefix_succ m)

private lemma W_eq : ∀ i m : ℕ, i + 1 ≤ m → (iter m).getD i 0 = W i := by
  intro i m h
  obtain ⟨w, hw⟩ := iter_prefix (i + 1) m h
  have hlt : i < (iter (i + 1)).length := by
    have := iter_len (i + 1)
    omega
  rw [← hw, W]
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]

private lemma a_one : a 1 = 3 := by
  have h : Nat.nth (fun i => W i = 1) (Nat.count (fun i => W i = 1) 2) = 2 :=
    Nat.nth_count (by rfl)
  rw [show Nat.count (fun i => W i = 1) 2 = 0 from by rfl] at h
  simp [a, h]

private lemma a_two : a 2 = 10 := by
  have h : Nat.nth (fun i => W i = 1) (Nat.count (fun i => W i = 1) 9) = 9 :=
    Nat.nth_count (by rfl)
  rw [show Nat.count (fun i => W i = 1) 9 = 1 from by rfl] at h
  simp [a, h]

private lemma a_three : a 3 = 14 := by
  have h : Nat.nth (fun i => W i = 1) (Nat.count (fun i => W i = 1) 13) = 13 :=
    Nat.nth_count (by rfl)
  rw [show Nat.count (fun i => W i = 1) 13 = 2 from by rfl] at h
  simp [a, h]

end OMAproof289018

open OMAproof289018 OMA.S_oeis_a289018_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a289018_c2.main := by
  refine ⟨iter_zz, iter_len, iter_prefix, W_eq, ⟨a_one, a_two, a_three⟩, ?_, ?_⟩
  · intro m
    rw [a_one]
    norm_num
  · intro m h1 h2 n hn1 hn2
    interval_cases n
    · rw [a_two]; norm_num; constructor <;> linarith
    · rw [a_three]; norm_num; constructor <;> linarith
