import OMAStatements.S_mo_436622_c2
import Mathlib.Algebra.Group.Hom.Basic

open OMA.S_mo_436622_c2

theorem OMA.solution : type_of% @OMA.S_mo_436622_c2.main := by
  intro G A _ _ H _ f j ρ step cover act _
  have fix (g : G) (a b : A) :
      ρ g (a - b) = a - b ↔ ρ g a - a = ρ g b - b := by
    rw [map_sub, sub_eq_sub_iff_sub_eq_sub]
  constructor
  · intro b
    constructor
    · intro hb
      let a : ℕ → A := Nat.rec 0 (fun n x => x - b n)
      have diff (n : ℕ) : b n = a n - a (n+1) := by
        change b n = a n - (a n - b n)
        rw [sub_sub_cancel]
      have up (n m : ℕ) (h : n ≤ m) (x : H n) :
          ∃ y : H m, j m y = j n x ∧
            ρ (j n x) (a m) - a m = ρ (j n x) (a n) - a n := by
        induction h with
        | refl => exact ⟨x, rfl, rfl⟩
        | @step k _ ih =>
          obtain ⟨y, hy, he⟩ := ih
          refine ⟨f k y, (step k y).trans hy, ?_⟩
          have hs := hb k y
          rw [hy, diff k] at hs
          exact ((fix _ _ _).mp hs).symm.trans he
      let N : G → ℕ := fun g => Classical.choose (cover g)
      let c : G → A := fun g => ρ g (a (N g)) - a (N g)
      have loc : LocalPrimitives j ρ c a := by
        intro n x
        let m := N (j n x)
        obtain ⟨y, hy⟩ : ∃ y : H m, j m y = j n x := Classical.choose_spec (cover (j n x))
        change ρ (j n x) (a m) - a m = _
        rcases Nat.le_total n m with h | h
        · exact (up n m h x).choose_spec.2
        · rw [← hy]
          exact (up m n h y).choose_spec.2.symm
      refine ⟨c, a, ?_, loc, diff⟩
      have same (n : ℕ) (x y : H n) :
          c (j n x * j n y) = c (j n x) + ρ (j n x) (c (j n y)) := by
        rw [← map_mul, loc, map_mul, act, loc, loc, map_sub, add_comm, sub_add_sub_cancel]
      intro g h
      obtain ⟨n, x, rfl⟩ := cover g
      obtain ⟨m, y, rfl⟩ := cover h
      rcases Nat.le_total n m with hnm | hmn
      · obtain ⟨t, ht, _⟩ := up n m hnm x
        rw [← ht]
        exact same m t y
      · obtain ⟨t, ht, _⟩ := up m n hmn y
        rw [← ht]
        exact same n x t
    · rintro ⟨c, a, _, loc, diff⟩ n x
      rw [diff, fix, ← loc]
      have hn := loc (n+1) (f n x)
      rw [step] at hn
      exact hn
  · intro c a loc
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨fun n => a n - z, ?_, ?_⟩
      · intro n x
        rw [fix, ← loc, hz]
      · intro n
        rw [sub_sub_sub_comm (a n) z, sub_self, sub_zero]
    · rintro ⟨u, hu, hd⟩
      have flat (n : ℕ) : a n - u n = a 0 - u 0 := by
        induction n with
        | zero => rfl
        | succ n ih => exact (sub_eq_sub_iff_sub_eq_sub.mp (hd n)).symm.trans ih
      refine ⟨a 0 - u 0, ?_⟩
      intro g
      obtain ⟨n, x, rfl⟩ := cover g
      rw [← flat n, loc, map_sub, hu n x, sub_sub_sub_comm (ρ (j n x) (a n)) (u n),
        sub_self, sub_zero]
