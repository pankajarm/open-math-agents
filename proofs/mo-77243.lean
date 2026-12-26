import OMAStatements.S_mo_77243
import Mathlib

namespace OMA_H_O
open OMA.S_mo_77243

theorem hits_split (q p : ℕ → Bool) (xs : List ℕ) :
    hits q xs = hits q (xs.filter p) + hits q (xs.filter fun x => !(p x)) := by
  induction xs with
  | nil => simp [hits]
  | cons x xs ih =>
    simp only [hits] at ih ⊢
    cases hp : p x <;> cases hq : q x <;> simp [List.filter_cons, hp, hq] at ih ⊢ <;> omega

theorem hits_append (q : ℕ → Bool) (a b : List ℕ) : hits q (a ++ b) = hits q a + hits q b := by
  simp [hits]

theorem hits_true (l : List ℕ) : hits (fun _ => true) l = l.length := by
  simp [hits]

theorem cost (d : ℕ) (ps : List (ℕ → Bool)) : ∀ xs : List ℕ,
    (splitTable d ps xs).2 = 2*ps.length*xs.length := by
  induction ps with
  | nil => intro xs; simp [splitTable]
  | cons p ps ih =>
    intro xs
    simp only [splitTable, ih, List.length_cons]
    have h := hits_split (fun _ => true) p xs
    rw [hits_true, hits_true, hits_true] at h
    rw [h]; ring

theorem mem (d : ℕ) (ps : List (ℕ → Bool)) : ∀ xs : List ℕ, ∀ x ∈ (splitTable d ps xs).1, x ∈ xs := by
  induction ps with
  | nil =>
    intro xs x hx
    simp only [splitTable, List.mem_replicate] at hx
    obtain ⟨h1, rfl⟩ := hx
    cases xs with
    | nil => simp at h1
    | cons y ys => simp
  | cons p ps ih =>
    intro xs x hx
    simp only [splitTable, List.mem_append] at hx
    rcases hx with h | h
    · exact (List.mem_filter.1 (ih _ x h)).1
    · exact (List.mem_filter.1 (ih _ x h)).1

theorem bound (d : ℕ) (hd : 0 < d) (ps : List (ℕ → Bool)) : ∀ (xs : List ℕ) (q : ℕ → Bool),
    (q ∈ ps ∨ ∀ x ∈ xs, ∀ y ∈ xs, q x = q y) →
    d * hits q (splitTable d ps xs).1 ≤ hits q xs ∧
      hits q xs < d * (hits q (splitTable d ps xs).1 + 2^ps.length) := by
  induction ps with
  | nil =>
    intro xs q hq
    rcases hq with h | h
    · simp at h
    simp only [splitTable, List.length_nil, pow_zero]
    rcases xs with _ | ⟨y, ys⟩
    · simp [hits]; exact hd
    · cases hy : q y
      · have e1 : hits q (y::ys) = 0 := by
          simp only [hits, List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro a ha
          rw [h a ha y (List.mem_cons_self ..), hy]; simp
        have e2 : hits q (List.replicate ((y::ys).length / d) ((y::ys).headD 0)) = 0 := by
          simp [hits, List.filter_replicate, hy]
        rw [e1, e2]; omega
      · have e1 : hits q (y::ys) = (y::ys).length := by
          simp only [hits]
          rw [List.filter_eq_self.2]
          intro a ha
          rw [h a ha y (List.mem_cons_self ..), hy]
        have e2 : hits q (List.replicate ((y::ys).length / d) ((y::ys).headD 0)) = (y::ys).length / d := by
          simp [hits, List.filter_replicate, hy]
        rw [e1, e2]
        have := Nat.div_add_mod (y::ys).length d
        have := Nat.mod_lt (y::ys).length hd
        constructor
        · exact Nat.mul_div_le _ _
        · rw [Nat.mul_add, mul_one]; linarith
  | cons p ps ih =>
    intro xs q hq
    have cA : q ∈ ps ∨ ∀ x ∈ xs.filter p, ∀ y ∈ xs.filter p, q x = q y := by
      rcases hq with h | h
      · rcases List.mem_cons.1 h with rfl | h
        · right; intro x hx y hy
          rw [(List.mem_filter.1 hx).2, (List.mem_filter.1 hy).2]
        · left; exact h
      · right; intro x hx y hy
        exact h x (List.mem_filter.1 hx).1 y (List.mem_filter.1 hy).1
    have cB : q ∈ ps ∨ ∀ x ∈ xs.filter (fun x => !(p x)), ∀ y ∈ xs.filter (fun x => !(p x)), q x = q y := by
      rcases hq with h | h
      · rcases List.mem_cons.1 h with rfl | h
        · right; intro x hx y hy
          have h1 := (List.mem_filter.1 hx).2
          have h2 := (List.mem_filter.1 hy).2
          simp at h1 h2
          rw [h1, h2]
        · left; exact h
      · right; intro x hx y hy
        exact h x (List.mem_filter.1 hx).1 y (List.mem_filter.1 hy).1
    have hA := ih (xs.filter p) q cA
    have hB := ih (xs.filter fun x => !(p x)) q cB
    simp only [splitTable, hits_append, List.length_cons]
    rw [hits_split q p xs, pow_succ]
    constructor <;> nlinarith [hA, hB]

end OMA_H_O

open OMA.S_mo_77243 in
theorem OMA.solution : type_of% @OMA.S_mo_77243.main := by
  refine ⟨?_, ?_⟩
  · intro V n w
    dsimp only
    have hd : 0 < 2^n := by positivity
    have htl : (tests V n w).length = n/2 := by simp [tests]
    obtain ⟨h1, h2⟩ := OMA_H_O.bound (2^n) hd (tests V n w) (List.range (2^n*2^n)) (fun _ => true)
      (Or.inr (by simp))
    simp only [OMA_H_O.hits_true, htl, List.length_range] at h1 h2
    have hcost := OMA_H_O.cost (2^n) (tests V n w) (List.range (2^n*2^n))
    have hmem := OMA_H_O.mem (2^n) (tests V n w) (List.range (2^n*2^n))
    have hq : ∀ j < n/2, 2^n * hits (query V n w j) (splitTable (2^n) (tests V n w) (List.range (2^n*2^n))).1
        ≤ hits (query V n w j) (List.range (2^n*2^n)) ∧
        hits (query V n w j) (List.range (2^n*2^n)) < 2^n * (hits (query V n w j)
          (splitTable (2^n) (tests V n w) (List.range (2^n*2^n))).1 + 2^(n/2)) := by
      intro j hj
      have hm : query V n w j ∈ tests V n w := by
        simp only [tests, List.mem_map, List.mem_range]; exact ⟨j, hj, rfl⟩
      have := OMA_H_O.bound (2^n) hd (tests V n w) (List.range (2^n*2^n)) (query V n w j) (Or.inl hm)
      rw [htl] at this
      exact this
    simp only [generate]
    generalize splitTable (2^n) (tests V n w) (List.range (2^n*2^n)) = R at *
    have hlen : R.1.length ≤ 2^n := Nat.le_of_mul_le_mul_left h1 hd
    have hpad : 2^n - R.1.length ≤ 2^(n/2) := by
      have := Nat.lt_of_mul_lt_mul_left h2
      omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp; omega
    · intro x hx
      rw [List.mem_append] at hx
      rcases hx with hx | hx
      · exact List.mem_range.1 (hmem x hx)
      · rw [(List.mem_replicate.1 hx).2]; positivity
    · rw [hcost, htl, List.length_range]
    · intro j hj
      obtain ⟨b1, b2⟩ := hq j hj
      rw [OMA_H_O.hits_append]
      have hr : hits (query V n w j) (List.replicate (2^n - R.1.length) 0) ≤ 2^n - R.1.length := by
        unfold hits
        exact (List.length_filter_le _ _).trans (by simp)
      have hr2 := Nat.mul_le_mul_left (2^n) (hr.trans hpad)
      constructor <;> nlinarith
  · intro n g hg
    dsimp only
    constructor
    · unfold hits
      rw [List.filter_eq_self.2 (by simp)]
      exact hg
    · unfold hits
      rw [← hg]
      apply List.Subperm.length_le
      apply List.Nodup.subperm
      · exact List.nodup_range.filter _
      · intro x hx
        simpa using (List.mem_filter.1 hx).2
