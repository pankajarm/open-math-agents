import OMAStatements.S_mo_433382_c2
import Mathlib.Init

open OMA.S_mo_433382_c2

private theorem inject {A B C : Type} {n : Nat} (hn : 2 ≤ n)
    (X : Levels A B C n) (i : Nat) (hi : i ≤ n) : Function.Injective (X.D i) := by
  intro a b e
  have r := X.retract (i-1) i (by omega) (by omega)
  exact (r a).symm.trans ((congrArg (X.S (i-1)) e).trans (r b))

private theorem intersectFaces {A B C : Type} {n : Nat} (hn : 2 ≤ n)
    (X : Levels A B C n) (i j : Nat) (lt : i < j) (hj : j ≤ n)
    (a b : B) (eq : X.D i a = X.D j b) :
    ∃ z, a = X.d (j-1) z ∧ b = X.d i z := by
  by_cases first : i = 0 ∧ j = 1
  · rcases first with ⟨rfl,rfl⟩
    have hb : b = X.d 0 (X.s 0 a) := by
      rw [← X.retract 1 1 (by omega) (Or.inl rfl) b, ← eq]
      exact X.left 0 1 (by omega) (by omega) a
    refine ⟨X.s 0 a, inject hn X 0 (by omega) ?_, hb⟩
    rw [eq, hb, X.faces 0 1 lt hj]
  · let k := i-1
    have r := X.retract k i (by dsimp [k]; omega) (by dsimp [k]; omega) a
    have h := X.right k j (by dsimp [k]; omega) hj b
    have e := r.symm.trans ((congrArg (X.S k) eq).trans h)
    refine ⟨X.s k b, e, inject hn X j hj ?_⟩
    rw [← eq, e, X.faces i j lt hj]

theorem OMA.solution : type_of% @OMA.S_mo_433382_c2.main := by
  constructor
  · intro B C Y e r h f
    exact ⟨fun c => f (r c), fun x => congrArg f (h x)⟩
  intro A B C Y n hn X P someP bound f compat
  obtain ⟨k,_⟩ := someP
  have pair (i j : Nat) (pi : P i) (pj : P j) (lt : i < j)
      (a b : B) (eq : X.D i a = X.D j b) : f i a = f j b := by
    obtain ⟨z,rfl,rfl⟩ := intersectFaces hn X i j lt (bound j pj) a b eq
    exact compat i j pi pj lt z
  have existsAt (c : C) : ∃ y, ∀ i, P i → ∀ a, X.D i a = c → y = f i a := by
    by_cases has : ∃ i, P i ∧ ∃ a, X.D i a = c
    · obtain ⟨i,pi,a,ha⟩ := has
      refine ⟨f i a, ?_⟩
      intro j pj b hb
      have e := ha.trans hb.symm
      rcases Nat.lt_trichotomy i j with lt | rfl | lt
      · exact pair i j pi pj lt a b e
      · exact congrArg _ (inject hn X i (bound i pi) e)
      · exact (pair j i pj pi lt b a e.symm).symm
    · exact ⟨f k (X.S 0 c), fun i h a e => False.elim (has ⟨i,h,a,e⟩)⟩
  exact ⟨fun c => Classical.choose (existsAt c), fun i h a =>
    Classical.choose_spec (existsAt (X.D i a)) i h a rfl⟩
