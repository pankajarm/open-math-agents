import OMAStatements.S_mo_94954_c2
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open OMA.S_mo_94954_c2

private lemma splitAdd (w : Word) (f g : Word → Word → ℕ) :
    splitSum w (fun a b => f a b + g a b) = splitSum w f + splitSum w g := by
  induction w generalizing f g with
  | nil => rfl
  | cons j w ih => simp only [splitSum, ih]; ring

private lemma splitMul (w : Word) (f : Word → Word → ℕ) (k : ℕ) :
    splitSum w (fun a b => f a b * k) = splitSum w f * k := by
  induction w generalizing f with
  | nil => rfl
  | cons j w ih => simp only [splitSum, ih, add_mul]

private lemma mulSplit (w : Word) (k : ℕ) (f : Word → Word → ℕ) :
    splitSum w (fun a b => k * f a b) = k * splitSum w f := by
  induction w generalizing f with
  | nil => rfl
  | cons j w ih => simp only [splitSum, ih, mul_add]

private lemma negligible (w : Word) (f : Word → Word → ℕ)
    (h : ∀ a b, wt a + wt b = wt w → f a b = 0) : splitSum w f = 0 := by
  induction w generalizing f with
  | nil => exact h [] [] rfl
  | cons j w ih =>
    rw [splitSum, ih _ (fun a b hab => h (j::a) b (by simp only [wt]; omega)),
        ih _ (fun a b hab => h a (j::b) (by simp only [wt]; omega))]

private lemma unitLaw (f : Word → ℕ) : shuffle (ladder 0) f = f := by
  funext w
  induction w generalizing f with
  | nil => simp [shuffle, splitSum, ladder, wt]
  | cons j w ih =>
    rw [shuffle, splitSum, negligible w _ (by
      intro a b _
      have h : wt (j::a) ≠ 0 := by simp only [wt]; omega
      simp [ladder, h]), zero_add]
    exact ih (fun b => f (j::b))

private lemma splitSwap (w : Word) (f : Word → Word → ℕ) :
    splitSum w f = splitSum w (fun a b => f b a) := by
  induction w generalizing f with
  | nil => rfl
  | cons j w ih =>
    rw [splitSum, splitSum, add_comm]
    exact congrArg₂ (· + ·) (ih _) (ih _)

private lemma commute (f g : Word → ℕ) : shuffle f g = shuffle g f := by
  funext w
  rw [shuffle, splitSwap, shuffle]
  simp only [mul_comm]

private lemma triple (w : Word) (f : Word → Word → Word → ℕ) :
    splitSum w (fun u v => splitSum u (fun a b => f a b v)) =
    splitSum w (fun u v => splitSum v (fun b c => f u b c)) := by
  induction w generalizing f with
  | nil => rfl
  | cons j w ih =>
    simp only [splitSum, splitAdd]
    rw [ih (fun a b c => f (j::a) b c), ih (fun a b c => f a (j::b) c),
      ih (fun a b c => f a b (j::c)), add_assoc]

private lemma assoc (f g h : Word → ℕ) :
    shuffle (shuffle f g) h = shuffle f (shuffle g h) := by
  funext w
  simp only [shuffle, ← splitMul, ← mulSplit]
  simpa only [mul_assoc] using triple w (fun a b c => f a * g b * h c)

private lemma wtAppend (u v : Word) : wt (u ++ v) = wt u + wt v := by
  induction u <;> simp_all [wt, add_assoc]

private lemma splitAppend (u v : Word) (f : Word → Word → ℕ) :
    splitSum (u ++ v) f =
      splitSum u (fun a b => splitSum v (fun c d => f (a ++ c) (b ++ d))) := by
  induction u generalizing f with
  | nil => rfl
  | cons j u ih => simp only [List.cons_append, splitSum, ih]

private lemma cutsAdd (l : Forest) (f g : Forest → Forest → ℕ) :
    cuts l (fun a b => f a b + g a b) = cuts l f + cuts l g := by
  induction l generalizing f g with
  | nil => rfl
  | cons n l ih => simp only [cuts, ih, Finset.sum_add_distrib]

private lemma mulCuts (l : Forest) (k : ℕ) (f : Forest → Forest → ℕ) :
    cuts l (fun a b => k * f a b) = k * cuts l f := by
  induction l generalizing f with
  | nil => rfl
  | cons n l ih => simp only [cuts, ih, Finset.mul_sum]

private lemma interchange (w : Word) (l : Forest) (f : Word → Word → Forest → Forest → ℕ) :
    splitSum w (fun a b => cuts l (f a b)) =
    cuts l (fun p q => splitSum w (fun a b => f a b p q)) := by
  induction w generalizing f with
  | nil => rfl
  | cons j w ih =>
    simp only [splitSum, cutsAdd]
    exact congrArg₂ (· + ·) (ih (fun a b => f (j::a) b)) (ih (fun a b => f a (j::b)))

private lemma ladderLaw (n : ℕ) (a c : Word) :
    ladder n (a ++ c) =
      ∑ i ∈ Finset.range (n+1), ladder i a * ladder (n-i) c := by
  simp only [ladder, wtAppend, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs <;> omega

private def block : Forest → Word → Word → ℕ
  | [] => fun a b => ladder 0 a * ladder 0 b
  | n :: l => fun a b => ladder n a * image l b

private lemma splitBlock (w : Word) (l : Forest) : splitSum w (block l) = image l w := by
  cases l with
  | nil => exact congrFun (unitLaw (ladder 0)) w
  | cons => rfl

private lemma component (n : ℕ) (l : Forest) (a b c d : Word)
    (h : image l (b ++ d) = cuts l (fun p q => image p b * image q d)) :
    ladder n (a ++ c) * image l (b ++ d) =
      cuts (n::l) (fun p q => block p a b * block q c d) := by
  rw [ladderLaw, h, Finset.sum_mul, cuts]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [← mulCuts]
  apply congrArg (cuts l)
  funext p q
  simp only [block]
  ring

private lemma coalgebra (l : Forest) (u v : Word) :
    image l (u ++ v) = cuts l (fun p q => image p u * image q v) := by
  induction l generalizing u v with
  | nil => simp [image, cuts, ladder, wtAppend, Nat.add_eq_zero_iff]; split_ifs <;> omega
  | cons n l ih =>
    rw [image, shuffle, splitAppend]
    simp_rw [fun a b c d => component n l a b c d (ih b d)]
    simp_rw [interchange]
    apply congrArg (cuts (n::l))
    funext p q
    simp only [mulSplit, splitMul, splitBlock]

theorem OMA.solution : type_of% @OMA.S_mo_94954_c2.main := by
  refine ⟨?_, fun l => unitLaw _, ?_, ?_, ?_, coalgebra⟩
  · intro l m h
    induction h with
    | nil => rfl
    | cons j _ ih => rw [image, image, ih]
    | swap i j l =>
      simp only [image, ← assoc]
      rw [commute (ladder j) (ladder i)]
    | trans _ _ h₁ h₂ => exact h₁.trans h₂
  · intro l m
    induction l with
    | nil => exact (unitLaw _).symm
    | cons j l ih => rw [List.cons_append, image, ih, image, assoc]
  · intro l
    induction l with
    | nil =>
      intro w h
      by_contra hn
      exact h (by simp [image, ladder, show wt w ≠ 0 from hn])
    | cons n l ih =>
      intro w h
      by_contra hn
      apply h
      rw [image, shuffle]
      apply negligible
      intro a b hab
      by_cases ha : wt a = n
      · have hb : image l b = 0 := by
          by_contra hz
          exact hn (by rw [← hab, ha, ih b hz, List.sum_cons])
        simp [hb]
      · simp [ladder, ha]
  · intro n
    rw [image, image, commute, unitLaw]
    simp [ladder, wt]
