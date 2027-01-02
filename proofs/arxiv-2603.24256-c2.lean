import OMAStatements.S_arxiv_2603_24256_c2

open OMA.S_arxiv_2603_24256_c2

private lemma transport {A : Type} [AddCommGroup A] (ψ : A → A)
    (hψ : ∀ x y, ψ (x + y) = ψ x + ψ y) (f g : ℕ → A) (n : ℕ)
    (h : ∀ i, i ≤ n → f i = ψ (g i)) :
    sumThrough f n = ψ (sumThrough g n) := by
  induction n with
  | zero => exact h 0 (Nat.le_refl _)
  | succ n ih =>
    change sumThrough f n + f (n + 1) = ψ (sumThrough g n + g (n + 1))
    rw [hψ, ih (fun i hi => h i (Nat.le.step hi)),
      h (n + 1) (Nat.le_refl _)]

private lemma splitCovers {A : Type} [AddCommGroup A] (p : ℕ) (ψ : A → A)
    (hψ : ∀ x y, ψ (x + y) = ψ x + ψ y) (Ω : ℕ → A) (n : ℕ) :
    coverSum p ψ Ω (n+1) = ψ (coverSum p ψ Ω n) + (p ^ (n+1)) • Ω (n+1) := by
  unfold coverSum
  rw [sumThrough, Nat.sub_self, Function.iterate_zero_apply]
  apply congrArg (· + (p ^ (n+1)) • Ω (n+1))
  apply transport ψ hψ
  intro i hi
  rw [show n + 1 - i = (n - i).succ by omega, Function.iterate_succ_apply']

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_24256_c2.main := by
  intro A _ _ p hp ψ F hψ
  have base (Ω : ℕ → A) : coverSum p ψ Ω 0 = Ω 0 := by
    simp [coverSum, sumThrough, one_nsmul]
  have step (Ω : ℕ → A) (h : ∀ n, F n = coverSum p ψ Ω n) (n : ℕ) :
      F (n+1) = ψ (F n) + (p ^ (n+1)) • Ω (n+1) := by
    rw [h (n+1), h n, splitCovers p ψ hψ]
  constructor
  · rintro ⟨Ω, h, _⟩ n
    exact ⟨Ω (n+1), step Ω h n⟩
  · intro h
    let Ω : ℕ → A := fun n =>
      match n with
      | 0 => F 0
      | k+1 => Classical.choose (h k)
    have fit : ∀ n, F n = coverSum p ψ Ω n := by
      intro n
      induction n with
      | zero => rw [base]
      | succ k ih =>
        rw [splitCovers p ψ hψ, ← ih]
        exact Classical.choose_spec (h k)
    refine ⟨Ω, fit, ?_⟩
    intro Ξ hΞ
    funext n
    cases n with
    | zero =>
      rw [← base Ξ, ← hΞ]
    | succ n =>
      have hn : 0 < p ^ (n+1) := Nat.pow_pos (Nat.pos_of_ne_zero hp)
      exact IsAddTorsionFree.nsmul_right_injective (Nat.ne_of_gt hn)
        (add_left_cancel ((step Ξ hΞ n).symm.trans (step Ω fit n)))
