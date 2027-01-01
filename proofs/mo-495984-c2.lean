import OMAStatements.S_mo_495984_c2
import Mathlib.Data.Nat.Find

open OMA.S_mo_495984_c2

open scoped Classical

private lemma cap (n : ℕ) (x : Baire) : peak n x ≤ n :=
  Nat.findGreatest_le _

private lemma hit (n : ℕ) (x : Baire) : ∃ i, peak n x ≤ x i :=
  Nat.findGreatest_spec (P := fun j => ∃ i, j ≤ x i) (Nat.zero_le n) ⟨0, Nat.zero_le _⟩

private lemma high {n j : ℕ} {x : Baire} (i : ℕ) (hn : j ≤ n) (hi : j ≤ x i) :
    j ≤ peak n x := Nat.le_findGreatest hn ⟨i,hi⟩

private def osc (U : Baire → Prop) : ℕ → Baire → Prop
  | 0, _ => True
  | k+1, x => ∀ m, ∃ y, agree m x y ∧ ¬(U x ↔ U y) ∧ osc U k y

private lemma bound (n k : ℕ) (x : Baire) (h : osc (A n) k x) : peak n x + k ≤ n := by
  induction k generalizing x with
  | zero => exact cap n x
  | succ k ih =>
    obtain ⟨i,t⟩ := hit n x
    obtain ⟨y,e,d,o⟩ := h (i+1)
    have h1 := high (x := y) i (cap n x) (by rw [← e i (Nat.lt_succ_self i)]; exact t)
    have hn : peak n x ≠ peak n y := fun he => d (by unfold A; rw [he])
    have := ih y o
    omega

private lemma lower (n k : ℕ) (x : Baire) (h : peak n x + k ≤ n) : osc (A n) k x := by
  induction k generalizing x with
  | zero => trivial
  | succ k ih =>
    intro m
    let y := fun i => if i < m then x i else peak n x + 1
    have py : peak n y = peak n x + 1 := by
      apply le_antisymm
      · obtain ⟨i,t⟩ := hit n y
        have u := cap n y
        unfold y at t
        split at t
        · have := high i u t
          omega
        · exact t
      · exact high m (by omega) (by simp [y])
    refine ⟨y,fun i hi => (if_pos hi).symm,?_,ih y (by omega)⟩
    unfold A
    omega

theorem OMA.solution : type_of% @OMA.S_mo_495984_c2.main := by
  intro m n
  constructor
  · rintro ⟨f,h,e⟩
    have liftOsc (k : ℕ) (x : Baire) (o : osc (A m) k x) : osc (A n) k (f x) := by
      induction k generalizing x with
      | zero => trivial
      | succ k ih =>
        intro j
        obtain ⟨l,hl⟩ := h x j
        obtain ⟨y,hy,d,t⟩ := o l
        exact ⟨f y,hl _ hy,fun q => d ((e x).trans (q.trans (e y).symm)),ih y t⟩
    let z : Baire := fun _ => 0
    obtain ⟨i,hi⟩ := hit m z
    change peak m z ≤ 0 at hi
    have := bound n m _ (liftOsc m z (lower _ _ _ (by omega)))
    omega
  · intro h
    let f := fun (x : Baire) i => min m (x i)
    refine ⟨f,fun x k => ⟨k,fun y hy i hi => congrArg (min m) (hy i hi)⟩,?_⟩
    intro x
    have he : peak m x = peak n (f x) := by
      apply le_antisymm
      · obtain ⟨i,hi⟩ := hit m x
        exact high i (Nat.le_trans (cap m x) h) (Nat.le_min.mpr ⟨cap _ _,hi⟩)
      · obtain ⟨i,hi⟩ := hit n (f x)
        exact high i (Nat.le_min.mp hi).1 (Nat.le_min.mp hi).2
    unfold A
    rw [he]
