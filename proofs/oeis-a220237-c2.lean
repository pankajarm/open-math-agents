import OMAStatements.S_oeis_a220237_c2
import Mathlib

namespace L6A220237

open OMA.S_oeis_a220237_c2

/-- Positivity is preserved along the iterates. -/
private lemma pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < collatzStep^[k] n := by
  induction k with
  | zero => exact hn
  | succ k ih =>
      rw [Function.iterate_succ_apply', collatzStep]
      split
      · rename_i hev
        obtain ⟨m, hm⟩ := hev
        omega
      · omega

/-- Once two iterates agree the orbit repeats with that period. -/
private lemma per {n i d : ℕ} (hid : collatzStep^[i] n = collatzStep^[i + d] n) (m : ℕ) :
    collatzStep^[i + m * d] n = collatzStep^[i] n := by
  induction m with
  | zero => simp
  | succ m ih =>
      have e : i + (m + 1) * d = d + (i + m * d) := by ring
      rw [e, Function.iterate_add_apply, ih, ← Function.iterate_add_apply, Nat.add_comm d i]
      exact hid.symm

/-- No two iterates up to the first 1 agree. -/
private lemma no_rep {n i j : ℕ} (h : ∃ k : ℕ, collatzStep^[k] n = 1) (hij : i < j)
    (hj : j ≤ Nat.find h) (he : collatzStep^[i] n = collatzStep^[j] n) : False := by
  set d : ℕ := j - i with hdd
  have hd0 : 0 < d := by omega
  set r : ℕ := (Nat.find h - i) % d with hrr
  set q : ℕ := (Nat.find h - i) / d with hqq
  have hNi : d * q + r = Nat.find h - i := by rw [hqq, hrr]; exact Nat.div_add_mod _ _
  have hrd : r < d := Nat.mod_lt _ hd0
  have hmul : d * q = q * d := Nat.mul_comm _ _
  have hshift : collatzStep^[i + r] n = collatzStep^[i + r + d] n := by
    have e2 : i + r + d = r + j := by omega
    have e1 : i + r = r + i := Nat.add_comm i r
    rw [e2, e1, Function.iterate_add_apply, Function.iterate_add_apply, he]
  have hper := per hshift q
  have hN : Nat.find h = i + r + q * d := by omega
  have h1 : collatzStep^[Nat.find h] n = 1 := Nat.find_spec h
  have h2 : collatzStep^[i + r] n = 1 := by
    rw [← hper, ← hN]; exact h1
  exact Nat.find_min h (by omega) h2

private lemma nodup_traj {n : ℕ} (h : ∃ k : ℕ, collatzStep^[k] n = 1) :
    (trajectory n h).Nodup := by
  rw [trajectory]
  refine List.Nodup.map_on ?_ (List.nodup_range)
  intro i hi j hj he
  simp only [List.mem_range] at hi hj
  by_contra hne
  rcases Nat.lt_or_ge i j with hlt | hge
  · exact no_rep h hlt (by omega) he
  · exact no_rep h (by omega) (by omega) he.symm

/-- A sorted list without repetitions is strictly increasing. -/
private lemma pw_lt {xs : List ℕ} (hs : xs.Pairwise (· ≤ ·)) (hn : xs.Nodup) :
    xs.Pairwise (· < ·) := by
  induction xs with
  | nil => simp
  | cons a t ih =>
      rw [List.pairwise_cons] at hs ⊢
      rw [List.nodup_cons] at hn
      exact ⟨fun b hb => lt_of_le_of_ne (hs.1 b hb) (fun he => hn.1 (he ▸ hb)),
        ih hs.2 hn.2⟩

/-- The least entry of a sorted list of positive numbers that contains 1 is 1. -/
private lemma head_one {xs : List ℕ} (hs : xs.Pairwise (· ≤ ·)) (hp : ∀ a ∈ xs, 0 < a)
    (h1 : 1 ∈ xs) : xs[0]? = some 1 := by
  cases xs with
  | nil => simp at h1
  | cons a t =>
      have hge : 1 ≤ a := hp a List.mem_cons_self
      have hle : a ≤ 1 := by
        rcases List.mem_cons.mp h1 with he | ht
        · omega
        · exact (List.pairwise_cons.mp hs).1 1 ht
      have hae : a = 1 := by omega
      simp [hae]

private lemma final : CollatzConjecture → ∀ n : ℕ, 1 ≤ n →
    ∃ xs : List ℕ, row n = some xs ∧ xs.Chain' (· < ·) ∧ T n 1 = some 1 ∧ n ∈ xs := by
  intro g n hn
  have h := g n hn
  have hmemn : n ∈ trajectory n h := by
    refine List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.succ_pos _), ?_⟩
    simp
  have hmem1 : 1 ∈ trajectory n h :=
    List.mem_map.mpr ⟨Nat.find h, List.mem_range.mpr (Nat.lt_succ_self _), Nat.find_spec h⟩
  have hposall : ∀ a ∈ trajectory n h, 0 < a := by
    intro a ha
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp ha
    exact pos hn k
  have hsorted : ((trajectory n h).mergeSort (· ≤ ·)).Pairwise (· ≤ ·) :=
    List.sortedLE_mergeSort.pairwise
  have hnodup : ((trajectory n h).mergeSort (· ≤ ·)).Nodup :=
    ((List.mergeSort_perm _ _).nodup_iff).mpr (nodup_traj h)
  have hrow : row n = some ((trajectory n h).mergeSort (· ≤ ·)) := by
    rw [row, dif_pos h]
  refine ⟨(trajectory n h).mergeSort (· ≤ ·), hrow, (pw_lt hsorted hnodup).isChain, ?_, ?_⟩
  · rw [T, if_pos ⟨hn, le_rfl⟩, hrow]
    simpa using head_one hsorted
      (fun a ha => hposall a (List.mem_mergeSort.mp ha)) (List.mem_mergeSort.mpr hmem1)
  · exact List.mem_mergeSort.mpr hmemn

end L6A220237

theorem OMA.solution : type_of% @OMA.S_oeis_a220237_c2.main := L6A220237.final
