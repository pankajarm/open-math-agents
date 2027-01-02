import OMAStatements.S_mo_456171_c2
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.Tactic.SplitIfs

open OMA.S_mo_456171_c2

open CategoryTheory

private def jump (x y : ℕ) := if x = 0 ∧ y = 2 then 1 else 0

theorem OMA.solution : type_of% @OMA.S_mo_456171_c2.main := by
  intro I T _ faithful full
  have arrow : ∃ i, ∃ a : Ranking (T i) 1, ∃ x y, Nonempty (x ⟶ y) ∧
      a.v x = 0 ∧ a.v y = 1 := by
    apply Classical.byContradiction
    intro bad
    let diff := fun x y : ℕ => y - x
    let zeroW := fun _ _ : ℕ => 0
    have h : additive 1 diff := by
      unfold additive diff
      constructor <;> intros <;> omega
    have z : additive 1 zeroW := by simp [additive,zeroW]
    have eq : agree T 1 diff zeroW := by
      intro i a x y f
      have na : ¬ (a.v x = 0 ∧ a.v y = 1) :=
        fun hh => bad ⟨i,a,x,y,⟨f⟩,hh⟩
      have b := a.top y
      unfold diff zeroW
      omega
    have fail : 1 = (0 : ℕ) := faithful _ _ h z eq
    omega
  obtain ⟨i,a,x,y,⟨f⟩,hx,hy⟩ := arrow
  apply Classical.byContradiction
  intro missed
  have legal : valid T 2 jump := by
    intro j b
    constructor
    · intro t
      unfold jump
      split <;> omega
    · intro l m r u v
      have h := b.mono u
      have k := b.mono v
      have p := b.top r
      have na : ¬ (b.v l = 0 ∧ b.v m = 1 ∧ b.v r = 2) :=
        fun hh => missed ⟨j,b,l,m,r,⟨u⟩,⟨v⟩,hh⟩
      unfold jump
      split_ifs <;> omega
  obtain ⟨w,hw,eq⟩ := full jump legal
  have read (s t : ℕ) (hs : s ≤ t) (ht : t ≤ 2) : jump s t = w s t := by
    let b : Ranking (T i) 2 :=
      { v := fun p => if a.v p = 0 then s else t
        top := by intro p; split <;> omega
        mono := by
          intro p q g
          have hg := a.mono g
          split_ifs <;> omega }
    simpa [b,hx,hy] using eq i b x y f
  have h := hw.2 0 1 2 (by decide) (by decide) (Nat.le_refl 2)
  rw [← read 0 2 (by decide) (Nat.le_refl 2),← read 0 1 (by decide) (by decide),
    ← read 1 2 (by decide) (Nat.le_refl 2)] at h
  simp [jump] at h
