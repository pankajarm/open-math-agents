import OMAStatements.S_oeis_a398792_c2
import Mathlib

/-!
# Proof of `oeis-a398792-c2` (Collatz density monotonicity, `(3x - 1) / 2` reflection equality, and Garner / Wu-Huang families)

- Part 1 (`part1`): Preserved from the parent proofs of `oeis-a398792` by `@faddat` (PR 208073)
  and `@gyy147852qq-boop` (PR 294607, current proof on `main`).
- Part 2 (`part2`): Induction on `n` proving `collatzMinus^[n] (2^n * m - x) + collatz^[n] x =
  3 ^ (oddCount n x) * m` and `oddCountMinus n (2^n * m - x) = oddCount n x` for all `x ≤ 2^n * m`,
  yielding the involutive reflection bijection `r ↦ 2^n - 1 - r` and `aMinus n = a n`.
- Part 3 (`part3`): Terras's periodic family lifting directly from `shift`.
- Part 4 (`part4`): Finite verification of the `n = 3` (`{4}`) and `n = 5`
  (`{2, 4, 5, 12, 18, 20, 22, 28}`) residue sets together with Garner's and Wu-Huang's lifted
  families.

Credit: `@pankajarm`; extending `@trnorga` (PR 116835), `@faddat` (PR 208073), and
`@gyy147852qq-boop` (PR 294607, current proof on `main`).
-/

namespace A398792C2

open Nat Finset Function OMA.S_oeis_a398792_c2

private lemma oc_succ (n x : ℕ) :
    oddCount (n + 1) x = (if x % 2 = 1 then 1 else 0) + oddCount n (collatz x) := by
  unfold oddCount
  rw [card_filter, card_filter, sum_range_succ']
  simp only [iterate_succ_apply, iterate_zero, id_eq]
  rw [add_comm]
  rfl

private lemma oc_succ' (n x : ℕ) :
    oddCount (n + 1) x = oddCount n x + (if (collatz^[n] x) % 2 = 1 then 1 else 0) := by
  unfold oddCount
  rw [card_filter, card_filter, sum_range_succ]

private lemma ocm_succ (n x : ℕ) :
    oddCountMinus (n + 1) x = (if x % 2 = 1 then 1 else 0) + oddCountMinus n (collatzMinus x) := by
  unfold oddCountMinus
  rw [card_filter, card_filter, sum_range_succ']
  simp only [iterate_succ_apply, iterate_zero, id_eq]
  rw [add_comm]
  rfl

private lemma step (x Q : ℕ) :
    collatz (x + 2 * Q) = collatz x + 3 ^ (if x % 2 = 1 then 1 else 0) * Q ∧
      (x + 2 * Q) % 2 = x % 2 := by
  unfold collatz
  rcases mod_two_eq_zero_or_one x with h | h
  · simp only [h, show (x + 2 * Q) % 2 = 0 by omega, ↓reduceIte]
    simp
    omega
  · simp only [h, show (x + 2 * Q) % 2 = 1 by omega]
    simp
    omega

private lemma shift (n : ℕ) : ∀ x m : ℕ,
    collatz^[n] (x + 2 ^ n * m) = collatz^[n] x + 3 ^ (oddCount n x) * m ∧
      oddCount n (x + 2 ^ n * m) = oddCount n x := by
  induction n with
  | zero => intro x m; simp [oddCount]
  | succ n ih =>
    intro x m
    have e : x + 2 ^ (n + 1) * m = x + 2 * (2 ^ n * m) := by ring
    obtain ⟨s1, s2⟩ := step x (2 ^ n * m)
    have e2 : 3 ^ (if x % 2 = 1 then 1 else 0) * (2 ^ n * m) =
        2 ^ n * (3 ^ (if x % 2 = 1 then 1 else 0) * m) := by ring
    obtain ⟨i1, i2⟩ := ih (collatz x) (3 ^ (if x % 2 = 1 then 1 else 0) * m)
    rw [e, iterate_succ_apply, iterate_succ_apply, oc_succ, oc_succ, s1, e2, i1, i2, s2]
    refine ⟨?_, rfl⟩
    rw [pow_add]
    ring

private lemma next (n a b : ℕ) (h1 : collatz^[n] a = collatz^[n] b)
    (h2 : oddCount n a = oddCount n b) :
    collatz^[n + 1] a = collatz^[n + 1] b ∧ oddCount (n + 1) a = oddCount (n + 1) b := by
  rw [iterate_succ_apply', iterate_succ_apply', oc_succ', oc_succ', h1, h2]
  exact ⟨rfl, rfl⟩

private lemma part1 : ∀ n : ℕ, 2 * a n ≤ a (n + 1) := by
  intro n
  unfold a
  set S := (range (2 ^ n)).filter (fun r =>
    (collatz^[n]) r = (collatz^[n]) (r + 1) ∧ oddCount n r = oddCount n (r + 1))
  set T := (range (2 ^ (n + 1))).filter (fun r =>
    (collatz^[n + 1]) r = (collatz^[n + 1]) (r + 1) ∧ oddCount (n + 1) r = oddCount (n + 1) (r + 1))
  have hp : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
  have hsub : S ∪ S.map (addRightEmbedding (2 ^ n)) ⊆ T := by
    intro r hr
    rcases mem_union.1 hr with hr | hr
    · obtain ⟨hr1, hr2, hr3⟩ := by simpa [S] using hr
      simp only [T, mem_filter, mem_range]
      exact ⟨by omega, next n r (r + 1) hr2 hr3⟩
    · obtain ⟨r0, h0, rfl⟩ := mem_map.1 hr
      obtain ⟨hr1, hr2, hr3⟩ := by simpa [S] using h0
      simp only [T, mem_filter, mem_range, addRightEmbedding_apply]
      refine ⟨by omega, ?_⟩
      obtain ⟨a1, a2⟩ := shift n r0 1
      obtain ⟨b1, b2⟩ := shift n (r0 + 1) 1
      rw [mul_one] at a1 a2 b1 b2
      rw [show r0 + 2 ^ n + 1 = r0 + 1 + 2 ^ n by ring]
      apply next
      · rw [a1, b1, hr2, hr3]
      · rw [a2, b2, hr3]
  have hdisj : Disjoint S (S.map (addRightEmbedding (2 ^ n))) := by
    rw [disjoint_left]
    intro r h1 h2
    obtain ⟨r0, _, rfl⟩ := mem_map.1 h2
    have := mem_range.1 (mem_filter.1 h1).1
    simp at this
  have := card_le_card hsub
  rw [card_union_of_disjoint hdisj, card_map] at this
  omega

private lemma reflect_iter (n : ℕ) : ∀ x m : ℕ, x ≤ 2 ^ n * m →
    collatzMinus^[n] (2 ^ n * m - x) + collatz^[n] x = 3 ^ (oddCount n x) * m ∧
      oddCountMinus n (2 ^ n * m - x) = oddCount n x := by
  induction n with
  | zero =>
    intro x m hle
    simp only [pow_zero, one_mul, iterate_zero, id_eq, oddCount, oddCountMinus,
      range_zero, filter_empty, card_empty] at hle ⊢
    exact ⟨by omega, trivial⟩
  | succ n ih =>
    intro x m hle
    have hpow : 2 ^ (n + 1) * m = 2 * (2 ^ n * m) := by ring
    rcases mod_two_eq_zero_or_one x with hx | hx
    · have hpar : (2 ^ (n + 1) * m - x) % 2 = 0 := by omega
      have hcm : collatzMinus (2 ^ (n + 1) * m - x) = 2 ^ n * m - collatz x := by
        unfold collatzMinus collatz
        simp only [hpar, hx, ↓reduceIte]
        omega
      have hle' : collatz x ≤ 2 ^ n * m := by
        unfold collatz
        simp only [hx, ↓reduceIte]
        omega
      obtain ⟨i1, i2⟩ := ih (collatz x) m hle'
      rw [iterate_succ_apply, iterate_succ_apply, ocm_succ, oc_succ, hcm, hpar, hx]
      simp only [show (0 : ℕ) ≠ 1 by decide, ↓reduceIte, zero_add]
      exact ⟨i1, i2⟩
    · have hpar : (2 ^ (n + 1) * m - x) % 2 = 1 := by omega
      have h3 : 2 ^ n * (3 * m) = 3 * (2 ^ n * m) := by ring
      have hcm : collatzMinus (2 ^ (n + 1) * m - x) = 2 ^ n * (3 * m) - collatz x := by
        unfold collatzMinus collatz
        simp only [hpar, hx, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
        omega
      have hle' : collatz x ≤ 2 ^ n * (3 * m) := by
        unfold collatz
        simp only [hx, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
        omega
      obtain ⟨i1, i2⟩ := ih (collatz x) (3 * m) hle'
      rw [iterate_succ_apply, iterate_succ_apply, ocm_succ, oc_succ, hcm, hpar, hx]
      simp only [↓reduceIte]
      refine ⟨?_, by omega⟩
      rw [i1, pow_add, pow_one]
      ring

private lemma reflect_iff (n r : ℕ) (hr : r < 2 ^ n) :
    ((collatzMinus^[n]) (2 ^ n - 1 - r) = (collatzMinus^[n]) (2 ^ n - 1 - r + 1) ∧
      oddCountMinus n (2 ^ n - 1 - r) = oddCountMinus n (2 ^ n - 1 - r + 1)) ↔
    ((collatz^[n]) r = (collatz^[n]) (r + 1) ∧
      oddCount n r = oddCount n (r + 1)) := by
  have h1 := reflect_iter n (r + 1) 1 (by omega)
  have h2 := reflect_iter n r 1 (by omega)
  rw [mul_one, mul_one] at h1 h2
  have e1 : 2 ^ n - 1 - r = 2 ^ n - (r + 1) := by omega
  have e2 : 2 ^ n - 1 - r + 1 = 2 ^ n - r := by omega
  rw [e2, e1, h1.2, h2.2]
  constructor
  · rintro ⟨hf, hoc⟩
    have hoc' : oddCount n r = oddCount n (r + 1) := hoc.symm
    refine ⟨?_, hoc'⟩
    have hs1 := h1.1
    have hs2 := h2.1
    rw [hf, hoc] at hs1
    omega
  · rintro ⟨hf, hoc⟩
    refine ⟨?_, hoc.symm⟩
    have hs1 := h1.1
    have hs2 := h2.1
    rw [hf, hoc] at hs2
    omega

private lemma aMinus_eq_a (n : ℕ) : aMinus n = a n := by
  unfold aMinus a
  refine Finset.card_bij (fun r _ => 2 ^ n - 1 - r) ?_ ?_ ?_
  · intro r hr
    simp only [mem_filter, mem_range] at hr ⊢
    refine ⟨by omega, ?_⟩
    have hinv : 2 ^ n - 1 - (2 ^ n - 1 - r) = r := by omega
    have hiff := reflect_iff n (2 ^ n - 1 - r) (by omega)
    rw [hinv] at hiff
    exact hiff.mp hr.2
  · intro r₁ hr₁ r₂ hr₂ heq
    simp only [mem_filter, mem_range] at hr₁ hr₂
    omega
  · intro r hr
    simp only [mem_filter, mem_range] at hr
    refine ⟨2 ^ n - 1 - r, ?_, by omega⟩
    simp only [mem_filter, mem_range]
    exact ⟨by omega, (reflect_iff n r hr.1).mpr hr.2⟩

private lemma part2 :
    (∀ n : ℕ, aMinus n = a n) ∧
    (∀ n r : ℕ, r < 2 ^ n →
      (((collatzMinus^[n]) (2 ^ n - 1 - r) = (collatzMinus^[n]) (2 ^ n - 1 - r + 1) ∧
        oddCountMinus n (2 ^ n - 1 - r) = oddCountMinus n (2 ^ n - 1 - r + 1)) ↔
      ((collatz^[n]) r = (collatz^[n]) (r + 1) ∧
        oddCount n r = oddCount n (r + 1)))) :=
  ⟨aMinus_eq_a, reflect_iff⟩

private lemma part3 :
    ∀ n r m : ℕ,
      (collatz^[n]) r = (collatz^[n]) (r + 1) →
      oddCount n r = oddCount n (r + 1) →
      (collatz^[n]) (2 ^ n * m + r) = (collatz^[n]) (2 ^ n * m + r + 1) ∧
        oddCount n (2 ^ n * m + r) = oddCount n (2 ^ n * m + r + 1) := by
  intro n r m hf hoc
  have h1 := shift n r m
  have h2 := shift n (r + 1) m
  rw [show 2 ^ n * m + r + 1 = r + 1 + 2 ^ n * m by ring,
    show 2 ^ n * m + r = r + 2 ^ n * m by ring,
    h1.1, h2.1, h1.2, h2.2, hf, hoc]
  exact ⟨rfl, rfl⟩

private lemma part4 :
    ((Finset.range (2 ^ 3)).filter (fun r =>
      (collatz^[3]) r = (collatz^[3]) (r + 1) ∧ oddCount 3 r = oddCount 3 (r + 1)) = {4}) ∧
    (∀ m : ℕ,
      (collatz^[3]) (8 * m + 4) = (collatz^[3]) (8 * m + 5) ∧
        oddCount 3 (8 * m + 4) = oddCount 3 (8 * m + 5)) ∧
    ((Finset.range (2 ^ 5)).filter (fun r =>
      (collatz^[5]) r = (collatz^[5]) (r + 1) ∧ oddCount 5 r = oddCount 5 (r + 1)) =
      {2, 4, 5, 12, 18, 20, 22, 28}) ∧
    (∀ m : ℕ,
      (collatz^[5]) (32 * m + 5) = (collatz^[5]) (32 * m + 6) ∧
        oddCount 5 (32 * m + 5) = oddCount 5 (32 * m + 6)) := by
  refine ⟨by decide, ?_, by decide, ?_⟩
  · intro m
    exact part3 3 4 m (by decide) (by decide)
  · intro m
    exact part3 5 5 m (by decide) (by decide)

end A398792C2

theorem OMA.solution : type_of% @OMA.S_oeis_a398792_c2.main :=
  ⟨A398792C2.part1, A398792C2.part2, A398792C2.part3, A398792C2.part4⟩
