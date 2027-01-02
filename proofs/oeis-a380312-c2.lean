import OMAStatements.S_oeis_a380312_c2
import Mathlib

open OMA.S_oeis_a380312_c2

namespace OMA_P_a380312

open Classical

theorem fv (p n : ℕ) (l : List ℕ) (h : 2 * p - 1 = n) (hl : Nat.primeFactorsList n = l) :
    f p = l.toFinset.sup id := by
  rw [f, h, ← hl]
  rfl

theorem f2 : f 2 = 3 := by
  rw [fv 2 3 [3] rfl (by simp only [Nat.primeFactorsList_ofNat])]
  decide
theorem f3 : f 3 = 5 := by
  rw [fv 3 5 [5] rfl (by simp only [Nat.primeFactorsList_ofNat])]
  decide
theorem f5 : f 5 = 3 := by
  rw [fv 5 9 [3, 3] rfl (by simp only [Nat.primeFactorsList_ofNat])]
  decide
theorem f7 : f 7 = 13 := by
  rw [fv 7 13 [13] rfl (by simp only [Nat.primeFactorsList_ofNat])]
  decide
theorem f11 : f 11 = 7 := by
  rw [fv 11 21 [3, 7] rfl (by simp only [Nat.primeFactorsList_ofNat])]
  decide
theorem f13 : f 13 = 5 := by
  rw [fv 13 25 [5, 5] rfl (by simp only [Nat.primeFactorsList_ofNat])]
  decide
theorem f17 : f 17 = 11 := by
  rw [fv 17 33 [3, 11] rfl (by simp only [Nat.primeFactorsList_ofNat])]
  decide
theorem f19 : f 19 = 37 := by
  rw [fv 19 37 [37] rfl (by simp only [Nat.primeFactorsList_ofNat])]
  decide
theorem f23 : f 23 = 5 := by
  rw [fv 23 45 [3, 3, 5] rfl (by simp only [Nat.primeFactorsList_ofNat])]
  decide
theorem f29 : f 29 = 19 := by
  rw [fv 29 57 [3, 19] rfl (by simp only [Nat.primeFactorsList_ofNat])]
  decide
theorem f31 : f 31 = 61 := by
  rw [fv 31 61 [61] rfl (by simp only [Nat.primeFactorsList_ofNat])]
  decide
theorem f37 : f 37 = 73 := by
  rw [fv 37 73 [73] rfl (by simp only [Nat.primeFactorsList_ofNat])]
  decide
theorem f41 : f 41 = 3 := by
  rw [fv 41 81 [3, 3, 3, 3] rfl (by simp only [Nat.primeFactorsList_ofNat])]
  decide
theorem f43 : f 43 = 17 := by
  rw [fv 43 85 [5, 17] rfl (by simp only [Nat.primeFactorsList_ofNat])]
  decide
theorem f47 : f 47 = 31 := by
  rw [fv 47 93 [3, 31] rfl (by simp only [Nat.primeFactorsList_ofNat])]
  decide
theorem f53 : f 53 = 7 := by
  rw [fv 53 105 [3, 5, 7] rfl (by simp only [Nat.primeFactorsList_ofNat])]
  decide
theorem f59 : f 59 = 13 := by
  rw [fv 59 117 [3, 3, 13] rfl (by simp only [Nat.primeFactorsList_ofNat])]
  decide
theorem f61 : f 61 = 11 := by
  rw [fv 61 121 [11, 11] rfl (by simp only [Nat.primeFactorsList_ofNat])]
  decide
theorem f67 : f 67 = 19 := by
  rw [fv 67 133 [7, 19] rfl (by simp only [Nat.primeFactorsList_ofNat])]
  decide
theorem f73 : f 73 = 29 := by
  rw [fv 73 145 [5, 29] rfl (by simp only [Nat.primeFactorsList_ofNat])]
  decide

/-- The orbit of `p` meets 3. -/
def R (p : ℕ) : Prop := ∃ k : ℕ, f^[k] p = 3

theorem r3 : R 3 := ⟨0, rfl⟩

theorem R_of {p q : ℕ} (h : f p = q) (hq : R q) : R p := by
  obtain ⟨k, hk⟩ := hq
  refine ⟨k + 1, ?_⟩
  rw [Function.iterate_succ_apply, h, hk]

theorem r2 : R 2 := R_of f2 r3
theorem r5 : R 5 := R_of f5 r3
theorem r41 : R 41 := R_of f41 r3
theorem r13 : R 13 := R_of f13 r5
theorem r23 : R 23 := R_of f23 r5
theorem r7 : R 7 := R_of f7 r13
theorem r59 : R 59 := R_of f59 r13
theorem r11 : R 11 := R_of f11 r7
theorem r53 : R 53 := R_of f53 r7
theorem r17 : R 17 := R_of f17 r11
theorem r61 : R 61 := R_of f61 r11
theorem r43 : R 43 := R_of f43 r17
theorem r31 : R 31 := R_of f31 r61
theorem r47 : R 47 := R_of f47 r31

theorem notS {p : ℕ} (h : R p) : p ∉ S := by
  rintro ⟨_, hs⟩
  obtain ⟨k, hk⟩ := h
  exact hs k hk

/-- The cycle. -/
def C : Set ℕ := {19, 37, 73, 29}

theorem cyc : ∀ (k : ℕ) (q : ℕ), q ∈ C → f^[k] q ∈ C := by
  intro k
  induction k with
  | zero => intro q hq; simpa using hq
  | succ k ih =>
    intro q hq
    rw [Function.iterate_succ_apply]
    apply ih
    simp only [C, Set.mem_insert_iff, Set.mem_singleton_iff] at hq ⊢
    rcases hq with rfl | rfl | rfl | rfl
    · right; left; exact f19
    · right; right; left; exact f37
    · right; right; right; exact f73
    · left; exact f29

theorem inS_C (q : ℕ) (hq : q ∈ C) (hp : q.Prime) : q ∈ S := by
  refine ⟨hp, fun k hk => ?_⟩
  have := cyc k q hq
  rw [hk] at this
  simp [C] at this

theorem closure (p : ℕ) (hp : p.Prime) (h : f p ∈ S) : p ∈ S := by
  refine ⟨hp, fun k => ?_⟩
  cases k with
  | zero =>
    intro h3
    simp only [Function.iterate_zero, id] at h3
    subst h3
    rw [f3] at h
    exact notS r5 h
  | succ k =>
    rw [Function.iterate_succ_apply]
    exact h.2 k

theorem s19 : 19 ∈ S := inS_C 19 (by simp [C]) (by norm_num)
theorem s29 : 29 ∈ S := inS_C 29 (by simp [C]) (by norm_num)
theorem s37 : 37 ∈ S := inS_C 37 (by simp [C]) (by norm_num)
theorem s73 : 73 ∈ S := inS_C 73 (by simp [C]) (by norm_num)
theorem s67 : 67 ∈ S := closure 67 (by norm_num) (by rw [f67]; exact s19)

theorem below (p : ℕ) (hp : p < 67) (hS : p ∈ S) : p = 19 ∨ p = 29 ∨ p = 37 := by
  have hpr : p.Prime := hS.1
  interval_cases p
  all_goals first
      | (left; rfl)
      | (right; left; rfl)
      | (right; right; rfl)
      | exact absurd hpr (by decide)
      | exact absurd hS (notS r2)
      | exact absurd hS (notS r3)
      | exact absurd hS (notS r5)
      | exact absurd hS (notS r7)
      | exact absurd hS (notS r11)
      | exact absurd hS (notS r13)
      | exact absurd hS (notS r17)
      | exact absurd hS (notS r23)
      | exact absurd hS (notS r31)
      | exact absurd hS (notS r41)
      | exact absurd hS (notS r43)
      | exact absurd hS (notS r47)
      | exact absurd hS (notS r53)
      | exact absurd hS (notS r59)
      | exact absurd hS (notS r61)

theorem filt (n : ℕ) (hn : n ≤ 67) :
    (Finset.range n).filter (· ∈ S) =
      (Finset.range n).filter (fun p => p = 19 ∨ p = 29 ∨ p = 37) := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hk, hs⟩
    exact ⟨hk, below p (by omega) hs⟩
  · rintro ⟨hk, h | h | h⟩ <;> subst h
    · exact ⟨hk, s19⟩
    · exact ⟨hk, s29⟩
    · exact ⟨hk, s37⟩

theorem cnt (n : ℕ) (hn : n ≤ 67) :
    Nat.count (· ∈ S) n = ((Finset.range n).filter (fun p => p = 19 ∨ p = 29 ∨ p = 37)).card := by
  rw [Nat.count_eq_card_filter_range, filt n hn]

theorem nth_at (n c : ℕ) (hn : n ≤ 67) (hs : n ∈ S)
    (hc : ((Finset.range n).filter (fun p => p = 19 ∨ p = 29 ∨ p = 37)).card = c) :
    Nat.nth S c = n := by
  have h := Nat.nth_count (p := (· ∈ S)) hs
  rw [cnt n hn, hc] at h
  exact h

end OMA_P_a380312

open OMA_P_a380312 in
theorem OMA.solution : type_of% @OMA.S_oeis_a380312_c2.main := by
  refine ⟨⟨f19, f37, f73, f29⟩, ?_, closure, ?_, ?_, ?_, ?_⟩
  · intro q hq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact s19
    · exact s29
    · exact s37
    · exact s73
    · exact s67
  · exact nth_at 19 0 (by norm_num) s19 (by decide)
  · exact nth_at 29 1 (by norm_num) s29 (by decide)
  · exact nth_at 37 2 (by norm_num) s37 (by decide)
  · exact nth_at 67 3 (by norm_num) s67 (by decide)
