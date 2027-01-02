import OMAStatements.S_oeis_a232559_c2

/-! Everything from here to the line "New part" is copied from the merged parent proof
`proofs/oeis-a232559.lean` (upstream main), only renamed to the `-c2` statement; its final
theorem, renamed `parent_main`, proves conjunct 1. The parent proof file names no handle; the PR
that filed the file now on main was not found. -/

open OMA.S_oeis_a232559_c2 Nat

namespace TreeProof

private abbrev row (k : ℕ) := level k false []

private theorem pref (k : ℕ) (s : Bool) (u v : List Bool) :
    level k s (u ++ v) = (level k s v).map (u ++ ·) := by
  induction k generalizing s v with
  | zero => cases s <;> simp [level, List.append_assoc]
  | succ k ih =>
    cases s
    · exact ih true v
    · simp only [level, List.append_assoc, List.map_append]
      rw [ih false, ih true]

private theorem splitRow (k : ℕ) :
    row (k+2) = (row k).map (true :: ·) ++ (row (k+1)).map (false :: ·) := by
  change level k false ([true] ++ []) ++ level k true ([false] ++ []) = _
  rw [pref k false [true] [], pref k true [false] []]
  rfl

private theorem rowSize : ∀ k, (row k).length = fib (k+1)
  | 0 => rfl
  | 1 => rfl
  | k+2 => by
    rw [splitRow, List.length_append, List.length_map, List.length_map, rowSize k, rowSize (k+1)]
    exact fib_add_two.symm

private theorem genAt (k i : ℕ) (hi : i < fib (k+1)) :
    generation (fib (k+2)+i) = k+1 := by
  have lo : k+2 ≤ greatestFib (fib (k+2)+i) := le_greatestFib.mpr (by omega)
  have hi' : greatestFib (fib (k+2)+i) < k+3 := greatestFib_lt.mpr (by
    rw [show fib (k+3) = fib (k+1) + fib (k+2) from fib_add_two]; omega)
  unfold generation
  omega

private abbrev flipWord (n : ℕ) := (digits348366 n).reverse.map Bool.not

private theorem step (n p : ℕ) (hn : 1 < n) (hp : p < n)
    (eqp : n - fib (generation n) = p) :
    flipWord n = (!(decide ((generation n - generation p) % 2 = 1))) :: flipWord p := by
  unfold flipWord
  rw [digits348366.eq_def n]
  simp [show ¬ n ≤ 1 by omega, eqp, hp]

private theorem digitsOne : digits348366 1 = [] := by
  rw [digits348366.eq_def]; simp

private theorem entry : ∀ k i, i < fib (k+1) →
    (row k)[i]? = some (flipWord (fib (k+2)+i))
  | 0, i, hi => by
    have : i = 0 := by simpa using hi
    subst i
    change some [] = some ((digits348366 1).reverse.map Bool.not)
    simp [digitsOne]
  | 1, i, hi => by
    have : i = 0 := by simpa using hi
    subst i
    have h := step 2 1 (by decide) (by decide) (by decide)
    change some [false] = some (flipWord 2)
    rw [h]
    change some [false] = some (false :: (digits348366 1).reverse.map Bool.not)
    simp [digitsOne]
  | k+2, i, hi => by
    have h3 : fib (k+3) = fib (k+1) + fib (k+2) := fib_add_two
    have h4 : fib (k+4) = fib (k+2) + fib (k+3) := fib_add_two
    have pos1 : 0 < fib (k+1) := fib_pos.mpr (by omega)
    have pos2 : 0 < fib (k+2) := fib_pos.mpr (by omega)
    have cur := genAt (k+2) i hi
    change generation (fib (k+4)+i) = k+3 at cur
    change i < fib (k+3) at hi
    rw [splitRow]
    by_cases left : i < fib (k+1)
    · have prev := genAt k i left
      have e := step (fib (k+4)+i) (fib (k+2)+i) (by omega) (by omega) (by rw [cur]; omega)
      rw [List.getElem?_append_left (by simpa [rowSize] using left),
        List.getElem?_map, entry k i left, e]
      simp [cur, prev]
    · let j := i - fib (k+1)
      have hj : j < fib (k+2) := by dsimp [j]; omega
      have prev := genAt (k+1) j hj
      change generation (fib (k+3)+j) = k+2 at prev
      have e := step (fib (k+4)+i) (fib (k+3)+j) (by omega)
        (by dsimp [j]; omega) (by rw [cur]; dsimp [j]; omega)
      rw [List.getElem?_append_right (by simp [rowSize]; omega), List.length_map, rowSize,
        List.getElem?_map, entry (k+1) j hj, e]
      simp [cur, prev]

end TreeProof

theorem parent_main : ∀ n : ℕ, 0 < n →
    (OMA.S_oeis_a232559_c2.level (OMA.S_oeis_a232559_c2.generation n - 1) false [])[n - Nat.fib (OMA.S_oeis_a232559_c2.generation n + 1)]? =
      some ((OMA.S_oeis_a232559_c2.digits348366 n).reverse.map Bool.not) := by
  intro n hn
  have h : 2 ≤ greatestFib n := le_greatestFib.mpr (by change 1 ≤ n; omega)
  let k := greatestFib n - 2
  have eqk : greatestFib n = k+2 := by dsimp [k]; omega
  have hg : generation n = k+1 := by unfold generation; omega
  have lo := fib_greatestFib_le n
  have hi := lt_fib_greatestFib_add_one n
  rw [eqk] at lo hi
  rw [show fib (k+2+1) = fib (k+1)+fib (k+2) from fib_add_two] at hi
  have he := TreeProof.entry k (n - fib (k+2)) (by omega)
  rw [show fib (k+2)+(n - fib (k+2)) = n by omega] at he
  simpa [hg] using he

/-! New part: conjuncts 2 and 3. With `φ(n)` = number of binary digits plus Hamming weight,
`φ(2x) = φ(x) + 1`, `φ(2x+1) = φ(x) + 2` and `φ(x+1) ≤ φ(x) + 1` (`x ≥ 1`), `φ(1) = 2`. Induction on
`k` gives `n ∈ ruleReach k ↔ 1 ≤ n ∧ φ(n) ≤ k + 2` (a number with `φ(n) = k + 3` is `2x` or `x + 1` for
an `x` with `φ(x) = k + 2`), so generation `g(k)` is `{n : φ(n) = k + 1}` and every `n ≥ 1` is
reached. This part does not use the parent's lemmas. -/
namespace OMA.A232559C2New
open OMA.S_oeis_a232559_c2

/-- Number of binary digits plus Hamming weight. -/
def bitPhi (n : ℕ) : ℕ := (Nat.digits 2 n).length + (Nat.digits 2 n).sum

lemma phi_zero : bitPhi 0 = 0 := by simp [bitPhi]

lemma phi_rec {n : ℕ} (hn : 1 ≤ n) : bitPhi n = 1 + n % 2 + bitPhi (n / 2) := by
  unfold bitPhi
  rw [Nat.digits_def' (by norm_num) (by omega)]
  simp only [List.length_cons, List.sum_cons]
  ring

lemma phi_ge {n : ℕ} (hn : 1 ≤ n) : 2 ≤ bitPhi n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [phi_rec hn]
    rcases Nat.lt_or_ge (n / 2) 1 with h | h
    · have : n = 1 := by omega
      subst this; decide
    · have := ih (n / 2) (by omega) h; omega

lemma phi_double {x : ℕ} (hx : 1 ≤ x) : bitPhi (2 * x) = bitPhi x + 1 := by
  rw [phi_rec (by omega), show 2 * x % 2 = 0 by omega, show 2 * x / 2 = x by omega]; ring

lemma phi_double_one {x : ℕ} (hx : 1 ≤ x) : bitPhi (2 * x + 1) = bitPhi x + 2 := by
  rw [phi_rec (by omega), show (2 * x + 1) % 2 = 1 by omega, show (2 * x + 1) / 2 = x by omega]
  ring

lemma phi_succ_le {x : ℕ} (hx : 1 ≤ x) : bitPhi (x + 1) ≤ bitPhi x + 1 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rcases Nat.even_or_odd' x with ⟨m, rfl | rfl⟩
    · rw [phi_double_one (by omega), phi_double (by omega)]
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · decide
      · rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, phi_double (by omega),
          phi_double_one hm]
        have := ih m (by omega) hm
        omega

lemma phi_one_iff {n : ℕ} (hn : 1 ≤ n) : bitPhi n ≤ 2 ↔ n = 1 := by
  constructor
  · intro h
    rw [phi_rec hn] at h
    rcases Nat.lt_or_ge (n / 2) 1 with h2 | h2
    · omega
    · have := phi_ge h2; omega
  · rintro rfl; decide

theorem reach_iff (k n : ℕ) : n ∈ ruleReach k ↔ 1 ≤ n ∧ bitPhi n ≤ k + 2 := by
  induction k generalizing n with
  | zero =>
    simp only [ruleReach, Set.mem_singleton_iff]
    constructor
    · rintro rfl; exact ⟨le_rfl, by decide⟩
    · rintro ⟨h1, h2⟩; exact (phi_one_iff h1).1 h2
  | succ k ih =>
    simp only [ruleReach, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro (h | ⟨x, hx, rfl | rfl⟩)
      · obtain ⟨h1, h2⟩ := (ih n).1 h; exact ⟨h1, by omega⟩
      · obtain ⟨h1, h2⟩ := (ih x).1 hx
        exact ⟨by omega, by have := phi_succ_le h1; omega⟩
      · obtain ⟨h1, h2⟩ := (ih x).1 hx
        exact ⟨by omega, by rw [phi_double h1]; omega⟩
    · rintro ⟨h1, h2⟩
      by_cases h3 : bitPhi n ≤ k + 2
      · exact Or.inl ((ih n).2 ⟨h1, h3⟩)
      · right
        have hn2 : 2 ≤ n := by
          by_contra h4
          have : n = 1 := by omega
          subst this; exact h3 (by rw [show bitPhi 1 = 2 by decide]; omega)
        rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
        · refine ⟨m, (ih m).2 ⟨by omega, ?_⟩, Or.inr rfl⟩
          rw [phi_double (by omega)] at h2; omega
        · refine ⟨2 * m, (ih (2 * m)).2 ⟨by omega, ?_⟩, Or.inl rfl⟩
          rw [phi_double_one (by omega)] at h2 h3
          rw [phi_double (by omega)]; omega

/-- Stange and Whitney: generation `g(k)` consists of the `n` whose binary expansion has `k₁` digits
and Hamming weight `k₂` with `k₁ + k₂ = k + 1`. -/
theorem row_iff (k : ℕ) (hk : 1 ≤ k) (n : ℕ) :
    n ∈ ruleGen k ↔ (Nat.digits 2 n).length + (Nat.digits 2 n).sum = k + 1 := by
  change n ∈ ruleGen k ↔ bitPhi n = k + 1
  unfold ruleGen
  rcases Nat.lt_or_ge k 2 with h | h
  · have : k = 1 := by omega
    subst this
    simp only [show ¬ (2 ≤ 1) by omega, if_false, Set.sdiff_empty, Nat.sub_self]
    rw [reach_iff]
    constructor
    · rintro ⟨h1, h2⟩; have := phi_ge h1; omega
    · intro h2
      refine ⟨?_, by omega⟩
      by_contra h0
      have : n = 0 := by omega
      subst this; rw [phi_zero] at h2; omega
  · simp only [h, if_true, Set.mem_sdiff, reach_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      push Not at h3
      have := h3 h1; omega
    · intro h2
      have h1 : 1 ≤ n := by
        by_contra h0
        have : n = 0 := by omega
        subst this; rw [phi_zero] at h2; omega
      refine ⟨⟨h1, by omega⟩, ?_⟩
      rintro ⟨_, h4⟩; omega

/-- Every positive integer is in the tree. -/
theorem all_pos (n : ℕ) (hn : 1 ≤ n) : ∃ k, n ∈ ruleReach k :=
  ⟨bitPhi n, (reach_iff _ _).2 ⟨hn, by omega⟩⟩

end OMA.A232559C2New

theorem OMA.solution : type_of% @OMA.S_oeis_a232559_c2.main :=
  ⟨parent_main, OMA.A232559C2New.all_pos, OMA.A232559C2New.row_iff⟩
