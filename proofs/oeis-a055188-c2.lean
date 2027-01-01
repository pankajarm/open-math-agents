import OMAStatements.S_oeis_a055188_c2
import Mathlib

namespace PfA055188
open OMA.S_oeis_a055188_c2

lemma nodup_ed : ∀ (k : ℕ) (l : List ℕ), l.length ≤ k → l.eraseDups.Nodup := by
  intro k
  induction k with
  | zero => intro l h; rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 h)]; simp
  | succ k ih =>
    intro l h
    cases l with
    | nil => simp
    | cons a l =>
      rw [List.eraseDups_cons, List.nodup_cons]
      refine ⟨by simp [List.mem_eraseDups], ih _ ?_⟩
      have := List.length_filter_le (fun b => !(b == a)) l
      rw [List.length_cons] at h; omega

lemma mem_next (xs : List ℕ) (x : ℕ) :
    x ∈ nextSegment xs ↔ ∃ y ∈ xs, x = xs.count y ∨ x = y := by
  simp [nextSegment, List.mem_flatMap, List.mem_eraseDups]

lemma count_flat (f : ℕ → ℕ) (y : ℕ) (l : List ℕ) :
    (l.flatMap fun x => [f x, x]).count y ≤ l.length + l.count y := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.count_append, List.length_cons, List.count_cons (l := l)]
    have : List.count y [f a, a] ≤ 1 + if a == y then 1 else 0 := by
      rw [List.count_cons, List.count_cons, List.count_nil]; split_ifs <;> omega
    omega

lemma count_next (xs : List ℕ) (y : ℕ) :
    (nextSegment xs).count y ≤ xs.eraseDups.length + 1 := by
  have h1 := count_flat (fun x => xs.count x) y xs.eraseDups
  have h2 := List.nodup_iff_count_le_one.1 (nodup_ed _ xs le_rfl) y
  unfold nextSegment; omega

lemma mono {n k : ℕ} (h : n ≤ k) {x : ℕ} (hx : x ∈ written n) : x ∈ written k := by
  induction k, h using Nat.le_induction with
  | base => exact hx
  | succ k _ ih => exact List.mem_append_left _ ih

lemma pos (n : ℕ) : ∀ x ∈ written n, 0 < x := by
  induction n with
  | zero => intro x hx; simp [written] at hx; omega
  | succ n ih =>
    intro x hx
    rcases List.mem_append.1 hx with h | h
    · exact ih x h
    · obtain ⟨y, hy, h | h⟩ := (mem_next _ _).1 h
      · rw [h]; exact List.count_pos_iff.2 hy
      · rw [h]; exact ih y hy

lemma bound (n : ℕ) : ∀ x ∈ written n, x = 2 ∨ ∃ y ∈ written n, x ≤ (written n).count y := by
  induction n with
  | zero => intro x hx; left; simpa [written] using hx
  | succ n ih =>
    have hc : ∀ y, (written n).count y ≤ (written (n+1)).count y := by
      intro y; rw [written, List.count_append]; omega
    intro x hx
    have hy' : ∀ y ∈ written n, y ∈ written (n+1) := fun y hy => mono (Nat.le_succ n) hy
    rcases List.mem_append.1 hx with h | h
    · rcases ih x h with h | ⟨y, hy, h⟩
      · left; exact h
      · right; exact ⟨y, hy' y hy, h.trans (hc y)⟩
    · obtain ⟨y, hy, h | h⟩ := (mem_next _ _).1 h
      · right; exact ⟨y, hy' y hy, h ▸ hc y⟩
      · subst h
        rcases ih x hy with h | ⟨z, hz, h⟩
        · left; exact h
        · right; exact ⟨z, hy' z hz, h.trans (hc z)⟩

lemma two_mem (n : ℕ) : 2 ∈ written n := mono (Nat.zero_le n) (by simp [written])

lemma count_two (n : ℕ) : n + 1 ≤ (written n).count 2 := by
  induction n with
  | zero => simp [written]
  | succ n ih =>
    rw [written, List.count_append]
    have : 0 < (nextSegment (written n)).count 2 :=
      List.count_pos_iff.2 ((mem_next _ _).2 ⟨2, two_mem n, Or.inr rfl⟩)
    omega

lemma interval (N : ℕ) (hN : 1 ≤ N) : ∃ x n : ℕ, N ≤ x ∧ x ≤ 2 * N - 1 ∧ x ∈ written n := by
  by_cases h1 : N = 1
  · subst h1; exact ⟨1, 1, le_rfl, by norm_num, by decide⟩
  by_cases h2 : N = 2
  · subst h2; exact ⟨2, 0, le_rfl, by norm_num, by decide⟩
  classical
  have hex : ∃ t, ∃ x ∈ written t, N ≤ (written t).count x :=
    ⟨N, 2, two_mem N, by have := count_two N; omega⟩
  obtain ⟨x, hx, hxN⟩ := Nat.find_spec hex
  have hmin := fun m (hm : m < Nat.find hex) => Nat.find_min hex hm
  generalize Nat.find hex = t at *
  refine ⟨(written t).count x, t+1, hxN, ?_,
    List.mem_append_right _ ((mem_next _ _).2 ⟨x, hx, Or.inl rfl⟩)⟩
  cases t with
  | zero =>
    have : (written 0).count x ≤ (written 0).length := List.count_le_length
    have h3 : (written 0).length = 1 := rfl
    omega
  | succ s =>
    have hs : ∀ y ∈ written s, (written s).count y < N := by
      intro y hy
      by_contra hc
      exact hmin s (Nat.lt_succ_self s) ⟨y, hy, by omega⟩
    have hlt : ∀ y ∈ written s, y < N := by
      intro y hy
      rcases bound s y hy with h | ⟨z, hz, h⟩
      · omega
      · exact lt_of_le_of_lt h (hs z hz)
    have hlen : (written s).eraseDups.length ≤ N - 1 := by
      rw [← List.toFinset_card_of_nodup (nodup_ed _ (written s) le_rfl)]
      have : (written s).eraseDups.toFinset ⊆ Finset.Icc 1 (N-1) := by
        intro y hy
        have hy := List.mem_eraseDups.1 (List.mem_toFinset.1 hy)
        have := pos s y hy; have := hlt y hy
        exact Finset.mem_Icc.2 (by omega)
      simpa using Finset.card_le_card this
    have h3 := count_next (written s) x
    have h4 : (written s).count x ≤ N - 1 := by
      by_cases h : x ∈ written s
      · have := hs x h; omega
      · rw [List.count_eq_zero_of_not_mem h]; omega
    rw [written, List.count_append]
    omega

end PfA055188

theorem OMA.solution : type_of% @OMA.S_oeis_a055188_c2.main :=
  ⟨PfA055188.interval,
   fun x _ hx _ hk => (PfA055188.mem_next _ _).2 ⟨x, PfA055188.mono hk hx, Or.inr rfl⟩,
   fun x n hx => PfA055188.pos n x hx, by decide +kernel⟩
