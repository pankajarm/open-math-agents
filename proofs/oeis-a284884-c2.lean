import OMAStatements.S_oeis_a284884_c2
import Mathlib

/-! Proof of oeis-a284884-c2. Part (i) is the proof on upstream main by @SulkBash (PR #51020),
copied with renamed namespaces. Parts (ii) to (v), after it, reuse its block lemmas and count the
factors 10, 00 and 11 in the same way.

Proof of (i). Every block `sigma y` has as many `0`s as `1`s, so a prefix of the fixed point has
`|2 #0 - length| ≤ 1`. A factor `0 1` never straddles two blocks (each block starts with `0`)
and occurs exactly once inside each block, at its start. So the `n`-th position `p` of `1` in the
difference sequence is `|σ(u)| + 1` with `u` the prefix of length `n - 1`, and
`|σ(u)| = 4 (n - 1) - 2 #0(u)` lies in `[3n - 4, 3n - 2]`. -/

namespace A284884C2

open OMA.S_oeis_a284884_c2

def S (v : List ℕ) : List ℕ := v.flatMap sigma

lemma sigma_ne {y : ℕ} (h : y ≠ 0) : sigma y = [0, 1, 1, 0] := by
  cases y with
  | zero => exact absurd rfl h
  | succ y => rfl

lemma S_cons (y : ℕ) (v : List ℕ) : S (y :: v) = sigma y ++ S v := by
  simp [S, List.flatMap_cons]

lemma S_append (u v : List ℕ) : S (u ++ v) = S u ++ S v := by
  simp [S, List.flatMap_append]

lemma iter_succ (k : ℕ) : iter (k + 1) = S (iter k) := by
  simp only [iter, S]
  rw [Function.iterate_succ_apply']

lemma counts_S (v : List ℕ) :
    2 * (S v).count 0 = (S v).length ∧ (S v).length + 2 * v.count 0 = 4 * v.length := by
  induction v with
  | nil => simp [S]
  | cons y v ih =>
    rw [S_cons]
    by_cases hy : y = 0
    · subst hy
      simp only [sigma, List.count_append, List.length_append, List.count_cons,
        List.length_cons, List.count_nil, List.length_nil]
      simp
      omega
    · rw [sigma_ne hy]
      simp only [List.count_append, List.length_append, List.count_cons,
        List.length_cons, List.count_nil, List.length_nil]
      simp [hy]
      omega

lemma decomp (v : List ℕ) (j : ℕ) (hj : j < (S v).length) :
    ∃ m r, m < v.length ∧ r < (sigma (v.getD m 0)).length ∧
      (S v).take j = S (v.take m) ++ (sigma (v.getD m 0)).take r ∧
      (S v).getD j 0 = (sigma (v.getD m 0)).getD r 0 := by
  induction v generalizing j with
  | nil => simp [S] at hj
  | cons y v ih =>
    rw [S_cons] at hj ⊢
    by_cases hsmall : j < (sigma y).length
    · refine ⟨0, j, by simp, by simpa using hsmall, ?_, ?_⟩
      · rw [List.take_append_of_le_length hsmall.le]
        simp [S]
      · grind
    · push Not at hsmall
      obtain ⟨j', rfl⟩ : ∃ j', j = (sigma y).length + j' := ⟨j - (sigma y).length, by omega⟩
      have hj' : j' < (S v).length := by grind
      obtain ⟨m, r, h1, h2, h3, h4⟩ := ih j' hj'
      refine ⟨m + 1, r, by simp; omega, by simpa using h2, ?_, ?_⟩
      · rw [List.take_append, List.take_of_length_le (l := sigma y) (by omega),
          Nat.add_sub_cancel_left, h3]
        simp [S_cons, List.append_assoc]
      · grind

lemma length_S (v : List ℕ) : 2 * v.length ≤ (S v).length := by
  have := (counts_S v).2
  have := List.count_le_length (a := 0) (l := v)
  omega

lemma length_iter (k : ℕ) : k + 1 ≤ (iter k).length := by
  induction k with
  | zero => simp [iter]
  | succ k ih =>
    rw [iter_succ]
    have := length_S (iter k)
    omega

lemma iter_prefix (k : ℕ) : iter k <+: iter (k + 1) := by
  induction k with
  | zero => exact ⟨[1], rfl⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨S t, ?_⟩
    rw [show iter (k + 1 + 1) = S (iter (k + 1)) from iter_succ (k + 1)]
    conv_rhs => rw [← ht]
    rw [S_append, ← iter_succ k]

lemma iter_prefix_le {i K : ℕ} (h : i ≤ K) : iter i <+: iter K := by
  induction K, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ K _ ih => exact ih.trans (iter_prefix K)

lemma getD_of_prefix {u w : List ℕ} (h : u <+: w) {j : ℕ} (hj : j < u.length) :
    u.getD j 0 = w.getD j 0 := by
  obtain ⟨t, rfl⟩ := h
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]

lemma A_eq {i K : ℕ} (h1 : 1 ≤ i) (h2 : i - 1 < (iter K).length) :
    A284878 i = (iter K).getD (i - 1) 0 := by
  unfold A284878
  rcases le_total i K with h | h
  · exact getD_of_prefix (iter_prefix_le h) (by have := length_iter i; omega)
  · exact (getD_of_prefix (iter_prefix_le h) h2).symm

lemma letters (k : ℕ) : ∀ x ∈ iter k, x = 0 ∨ x = 1 := by
  cases k with
  | zero => intro x hx; simp [iter] at hx; left; exact hx
  | succ k =>
    rw [iter_succ]
    intro x hx
    simp only [S, List.mem_flatMap] at hx
    obtain ⟨y, -, hy⟩ := hx
    by_cases h0 : y = 0
    · subst h0; simp [sigma] at hy; omega
    · rw [sigma_ne h0] at hy; simp at hy; omega

lemma getD01 (k j : ℕ) : (iter k).getD j 0 = 0 ∨ (iter k).getD j 0 = 1 := by
  rw [List.getD_eq_getElem?_getD]
  by_cases hj : j < (iter k).length
  · rw [List.getElem?_eq_getElem hj]
    exact letters k _ (List.getElem_mem hj)
  · grind

lemma T_iff {i K : ℕ} (h1 : 1 ≤ i) (hK : i < (iter K).length) :
    A284881 i = 1 ↔ ((iter K).getD (i - 1) 0 = 0 ∧ (iter K).getD i 0 = 1) := by
  unfold A284881
  rw [A_eq (i := i + 1) (K := K) (by omega) (by omega), A_eq (K := K) h1 (by omega),
    Nat.add_sub_cancel]
  rcases getD01 K (i - 1) with h | h <;> rcases getD01 K i with h' | h' <;> rw [h, h'] <;> decide

/-! ### Counting the factors `0 1` -/

def occ : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: t => (if a = 0 ∧ b = 1 then 1 else 0) + occ (b :: t)

lemma occ_snoc2 (u : List ℕ) (a b : ℕ) :
    occ (u ++ [a, b]) = occ (u ++ [a]) + (if a = 0 ∧ b = 1 then 1 else 0) := by
  induction u with
  | nil => simp [occ]
  | cons c u ih =>
    cases u with
    | nil => simp [occ]
    | cons d u =>
      simp only [List.cons_append] at ih ⊢
      simp only [occ]
      rw [ih]
      omega

lemma getD_app (l₁ l₂ : List ℕ) (i : ℕ) : (l₁ ++ l₂).getD (l₁.length + i) 0 = l₂.getD i 0 := by grind

lemma take_succ_getD (l : List ℕ) (n : ℕ) (h : n < l.length) :
    l.take (n + 1) = l.take n ++ [l.getD n 0] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

lemma count_eq (K : ℕ) : ∀ N, N ≤ (iter K).length →
    Nat.count (fun i => 1 ≤ i ∧ A284881 i = 1) N = occ ((iter K).take N) := by
  intro N
  induction N with
  | zero => intro _; simp [occ]
  | succ N ih =>
    intro hN
    rw [Nat.count_succ, ih (by omega)]
    cases N with
    | zero =>
      rw [take_succ_getD _ 0 (by omega)]
      simp [occ]
    | succ N =>
      rw [take_succ_getD _ (N + 1) (by omega), take_succ_getD _ N (by omega),
        List.append_assoc, List.singleton_append, occ_snoc2]
      congr 1
      have hT := T_iff (i := N + 1) (K := K) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at hT
      by_cases hc : (iter K).getD N 0 = 0 ∧ (iter K).getD (N + 1) 0 = 1
      · grind
      · grind

lemma S_head (u t : List ℕ) : ∃ t', S u ++ 0 :: t = 0 :: t' := by
  cases u with
  | nil => exact ⟨t, by simp [S]⟩
  | cons y u =>
    rw [S_cons]
    by_cases hy : y = 0
    · aesop
    · rw [sigma_ne hy]; exact ⟨1 :: 1 :: 0 :: (S u ++ 0 :: t), by simp⟩

lemma occ_S (u t : List ℕ) : occ (S u ++ 0 :: t) = u.length + occ (0 :: t) := by
  induction u with
  | nil => simp [S]
  | cons y u ih =>
    obtain ⟨t', ht'⟩ := S_head u t
    rw [S_cons, List.append_assoc, ht']
    rw [ht'] at ih
    by_cases hy : y = 0
    · subst hy
      simp only [sigma, List.cons_append, List.nil_append, occ, List.length_cons]
      simp
      omega
    · rw [sigma_ne hy]
      simp only [List.cons_append, List.nil_append, occ, List.length_cons]
      simp
      omega

/-! ### Balance of prefixes -/

lemma bal (v : List ℕ) (j : ℕ) (hj : j < (S v).length) :
    j ≤ 2 * ((S v).take j).count 0 + 1 ∧ 2 * ((S v).take j).count 0 ≤ j + 1 := by
  obtain ⟨m, r, -, hr, htake, -⟩ := decomp v j hj
  have hlen : ((S v).take j).length = j := List.length_take_of_le hj.le
  rw [htake] at hlen ⊢
  rw [List.count_append]
  rw [List.length_append] at hlen
  have h0 := (counts_S (v.take m)).1
  generalize v.getD m 0 = z at hr hlen ⊢
  by_cases hz : z = 0
  · subst hz
    simp only [sigma, List.length_cons, List.length_nil] at hr
    grind
  · rw [sigma_ne hz] at hr hlen ⊢
    simp only [List.length_cons, List.length_nil] at hr
    interval_cases r <;> simp at hlen ⊢ <;> omega

/-! ### Infinitely many positions -/

lemma infinite_T : {i | 1 ≤ i ∧ A284881 i = 1}.Infinite := by
  refine Set.infinite_of_not_bddAbove ?_
  rintro ⟨B, hB⟩
  set V := iter (B + 1) with hV
  have hVlen := length_iter (B + 1)
  rw [← hV] at hVlen
  have hne : V ≠ [] := by grind
  have hsplit := List.dropLast_append_getLast hne
  set s := V.dropLast
  set y := V.getLast hne
  have hW : iter (B + 2) = S s ++ sigma y := by
    rw [show B + 2 = (B + 1) + 1 by omega, iter_succ, ← hV, ← hsplit, S_append]
    simp [S]
  have hslen : s.length + 1 = V.length := by grind
  have hSs := length_S s
  have hy0 : (sigma y).getD 0 0 = 0 ∧ (sigma y).getD 1 0 = 1 := by
    by_cases hy : y = 0
    · rw [hy]; simp [sigma]
    · rw [sigma_ne hy]; simp
  have hylen : 2 ≤ (sigma y).length := by grind
  have hWlen : (S s).length + 1 < (iter (B + 2)).length := by grind
  have hmem : 1 ≤ (S s).length + 1 ∧ A284881 ((S s).length + 1) = 1 := by
    refine ⟨by omega, (T_iff (K := B + 2) (by omega) hWlen).mpr ?_⟩
    rw [Nat.add_sub_cancel, hW]
    have e0 := getD_app (S s) (sigma y) 0
    have e1 := getD_app (S s) (sigma y) 1
    rw [Nat.add_zero] at e0
    rw [e0, e1]
    exact hy0
  have := hB hmem
  omega


theorem part1 : ∀ n : ℕ, 1 ≤ n → (3 * n - 1 : ℤ) - a n ∈ ({0, 1, 2} : Finset ℤ) := by
  intro n hn
  unfold a
  have hinf := infinite_T
  have hPp := Nat.nth_mem_of_infinite hinf (n - 1)
  have hcnt := Nat.count_nth_of_infinite hinf (n - 1)
  set p := Nat.nth (fun i => 1 ≤ i ∧ A284881 i = 1) (n - 1) with hp
  obtain ⟨hp1, hpT⟩ := hPp
  have hlenp := length_iter (p + 1)
  have hT := (T_iff (K := p + 1) hp1 (by omega)).mp hpT
  have hc := count_eq (p + 1) p (by omega)
  rw [hcnt] at hc
  set V := iter p with hV
  have hW : iter (p + 1) = S V := iter_succ p
  rw [hW] at hT hc hlenp
  obtain ⟨m, r, hm, hr, htake, hget⟩ := decomp V p (by omega)
  rw [htake] at hc
  have hplen : ((S V).take p).length = p := List.length_take_of_le (by omega)
  rw [htake, List.length_append, List.length_take_of_le hr.le] at hplen
  have hprev : (S V).getD (p - 1) 0 = (sigma (V.getD m 0)).getD (r - 1) 0 := by
    have h1 : (S V).getD (p - 1) 0 = ((S V).take p).getD (p - 1) 0 := by grind
    rw [h1, htake]
    have hr0 : r ≠ 0 := by
      rintro rfl
      rw [hT.2] at hget
      generalize V.getD m 0 = z at hget
      by_cases hz : z = 0
      · rw [hz] at hget; simp [sigma] at hget
      · rw [sigma_ne hz] at hget; simp at hget
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
      List.getElem?_take_of_lt (by omega), ← List.getD_eq_getElem?_getD]
    congr 1
    omega
  rw [hT.1] at hprev
  rw [hT.2] at hget
  have hr1 : r = 1 := by
    generalize V.getD m 0 = z at hr hprev hget
    by_cases hz : z = 0
    · subst hz
      simp only [sigma, List.length_cons, List.length_nil] at hr
      grind
    · rw [sigma_ne hz] at hr hprev hget
      simp only [List.length_cons, List.length_nil] at hr
      grind
  subst hr1
  have htk : (sigma (V.getD m 0)).take 1 = [0] := by
    generalize V.getD m 0 = z
    by_cases hz : z = 0
    · rw [hz]; simp [sigma]
    · rw [sigma_ne hz]; simp
  rw [htk, occ_S] at hc
  simp only [occ, List.length_take_of_le hm.le] at hc
  have hcS := (counts_S (V.take m)).2
  rw [List.length_take_of_le hm.le] at hcS
  have hb : m ≤ 2 * (V.take m).count 0 + 1 ∧ 2 * (V.take m).count 0 ≤ m + 1 := by
    have hVq : V = S (iter (p - 1)) := by
      rw [hV, ← iter_succ]; congr 1; omega
    have := bal (iter (p - 1)) m (by rw [← hVq]; exact hm)
    rw [← hVq] at this
    exact this
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

/-! ### Parts (ii) to (v) -/

/-- The number of factors `x y` of a word with `y - x = c`. -/
def occd (c : ℤ) : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | x :: y :: t => (if (y : ℤ) - x = c then 1 else 0) + occd c (y :: t)

lemma occd_snoc2 (c : ℤ) (u : List ℕ) (x y : ℕ) :
    occd c (u ++ [x, y]) = occd c (u ++ [x]) + (if (y : ℤ) - x = c then 1 else 0) := by
  induction u with
  | nil => simp [occd]
  | cons d u ih =>
    cases u with
    | nil => simp [occd]
    | cons e u =>
      simp only [List.cons_append] at ih ⊢
      simp only [occd]
      rw [ih]
      omega

lemma T_iff_d (c : ℤ) {i K : ℕ} (h1 : 1 ≤ i) (hK : i < (iter K).length) :
    A284881 i = c ↔ (((iter K).getD i 0 : ℕ) : ℤ) - (iter K).getD (i - 1) 0 = c := by
  unfold A284881
  rw [A_eq (i := i + 1) (K := K) (by omega) (by omega), A_eq (K := K) h1 (by omega),
    Nat.add_sub_cancel]

lemma count_eq_d (c : ℤ) (K : ℕ) : ∀ N, N ≤ (iter K).length →
    Nat.count (fun i => 1 ≤ i ∧ A284881 i = c) N = occd c ((iter K).take N) := by
  intro N
  induction N with
  | zero => intro _; simp [occd]
  | succ N ih =>
    intro hN
    rw [Nat.count_succ, ih (by omega)]
    cases N with
    | zero =>
      rw [take_succ_getD _ 0 (by omega)]
      simp [occd]
    | succ N =>
      rw [take_succ_getD _ (N + 1) (by omega), take_succ_getD _ N (by omega),
        List.append_assoc, List.singleton_append, occd_snoc2]
      congr 1
      have hT := T_iff_d c (i := N + 1) (K := K) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at hT
      by_cases hc : (((iter K).getD (N + 1) 0 : ℕ) : ℤ) - (iter K).getD N 0 = c
      · rw [if_pos hc, if_pos ⟨by omega, hT.2 hc⟩]
      · rw [if_neg hc, if_neg (fun h => hc (hT.1 h.2))]

lemma occd_neg (u t : List ℕ) : occd (-1) (S u ++ 0 :: t) = u.length + occd (-1) (0 :: t) := by
  induction u with
  | nil => simp [S]
  | cons y u ih =>
    obtain ⟨t', ht'⟩ := S_head u t
    rw [S_cons, List.append_assoc, ht']
    rw [ht'] at ih
    by_cases hy : y = 0
    · subst hy
      simp only [sigma, List.cons_append, List.nil_append, occd, List.length_cons]
      simp
      omega
    · rw [sigma_ne hy]
      simp only [List.cons_append, List.nil_append, occd, List.length_cons]
      simp
      omega

lemma occd_zero (u t : List ℕ) :
    occd 0 (S u ++ 0 :: t) + 2 * u.count 0 = 2 * u.length + occd 0 (0 :: t) := by
  induction u with
  | nil => simp [S]
  | cons y u ih =>
    obtain ⟨t', ht'⟩ := S_head u t
    rw [S_cons, List.append_assoc, ht']
    rw [ht'] at ih
    by_cases hy : y = 0
    · subst hy
      simp only [sigma, List.cons_append, List.nil_append, occd, List.count_cons, List.length_cons]
      simp
      omega
    · rw [sigma_ne hy]
      simp only [List.cons_append, List.nil_append, occd, List.count_cons, List.length_cons]
      simp [hy]
      omega

lemma S_split (V : List ℕ) (m : ℕ) (hm : m < V.length) :
    S V = S (V.take m) ++ (sigma (V.getD m 0) ++ S (V.drop (m + 1))) := by
  conv_lhs => rw [← List.take_append_drop m V, List.drop_eq_getElem_cons hm]
  rw [S_append, S_cons]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm]

lemma len_S_take_succ (V : List ℕ) (m : ℕ) (hm : m < V.length) :
    (S (V.take (m + 1))).length = (S (V.take m)).length + (sigma (V.getD m 0)).length := by
  rw [take_succ_getD V m hm, S_append]
  simp [S]

lemma blk_get (V : List ℕ) (m r : ℕ) (hm : m < V.length) (hr : r < (sigma (V.getD m 0)).length) :
    (S V).getD ((S (V.take m)).length + r) 0 = (sigma (V.getD m 0)).getD r 0 := by
  rw [S_split V m hm, getD_app]
  grind

lemma blk_take (V : List ℕ) (m r : ℕ) (hm : m < V.length) (hr : r ≤ (sigma (V.getD m 0)).length) :
    (S V).take ((S (V.take m)).length + r) = S (V.take m) ++ (sigma (V.getD m 0)).take r := by
  rw [S_split V m hm, List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left,
    List.take_append_of_le_length hr]

lemma blk_start (V : List ℕ) (m : ℕ) (hm : m + 1 < V.length) :
    (S V).getD ((S (V.take (m + 1))).length) 0 = 0 := by
  have h := blk_get V (m + 1) 0 hm (by
    generalize V.getD (m + 1) 0 = z
    by_cases hz : z = 0
    · rw [hz]; simp [sigma]
    · rw [sigma_ne hz]; simp)
  rw [Nat.add_zero] at h
  rw [h]
  generalize V.getD (m + 1) 0 = z
  by_cases hz : z = 0
  · rw [hz]; simp [sigma]
  · rw [sigma_ne hz]; simp

lemma count_take_succ (V : List ℕ) (m : ℕ) (hm : m < V.length) :
    (V.take (m + 1)).count 0 = (V.take m).count 0 + (if V.getD m 0 = 0 then 1 else 0) := by
  rw [take_succ_getD V m hm, List.count_append]
  generalize V.getD m 0 = z
  by_cases h : z = 0
  · rw [h]; simp
  · rw [if_neg h]; simp [h]

/-- Balance of the prefixes of `iter K` for `K ≥ 1`. -/
lemma bal_iter (K j : ℕ) (hK : 1 ≤ K) (hj : j < (iter K).length) :
    j ≤ 2 * ((iter K).take j).count 0 + 1 ∧ 2 * ((iter K).take j).count 0 ≤ j + 1 := by
  have hV : iter K = S (iter (K - 1)) := by
    rw [← iter_succ]; congr 1; omega
  have := bal (iter (K - 1)) j (by rw [← hV]; exact hj)
  rw [← hV] at this
  exact this

lemma nth_eq_of_count (p : ℕ → Prop) [DecidablePred p] {P k : ℕ} (hP : p P)
    (hc : Nat.count p P = k) : Nat.nth p k = P := by
  rw [← hc]; exact Nat.nth_count hP

/-- The n-th -1 of A284881 and its distance to 3n. -/
lemma neg_pos (n : ℕ) (hn : 1 ≤ n) :
    (1 ≤ A284882 n ∧ A284881 (A284882 n) = -1) ∧
      (3 * n : ℤ) - A284882 n ∈ ({0, 1} : Finset ℤ) := by
  set m := n - 1 with hmdef
  set V := iter (n + 1) with hV
  have hVlen := length_iter (n + 1)
  rw [← hV] at hVlen
  have hW : iter (n + 2) = S V := iter_succ (n + 1)
  have hWlen := length_S V
  rw [← hW] at hWlen
  have hm : m < V.length := by omega
  have hb1 := bal_iter (n + 1) m (by omega) hm
  have hb2 := bal_iter (n + 1) (m + 1) (by omega) (by rw [← hV]; omega)
  rw [← hV] at hb1 hb2
  rw [count_take_succ V m hm] at hb2
  have hc := (counts_S (V.take m)).2
  rw [List.length_take_of_le hm.le] at hc
  have hsucc := len_S_take_succ V m hm
  set L := (S (V.take m)).length with hL
  have hLW : L + 4 ≤ (S V).length := by
    have h7 := len_S_take_succ V (m + 1) (by omega)
    rw [show m + 1 + 1 = m + 2 by omega] at h7
    have h3 := length_S (V.take (m + 2))
    have h4 : (S (V.take (m + 2))).length ≤ (S V).length := by
      rw [show S V = S (V.take (m + 2)) ++ S (V.drop (m + 2)) by
        rw [← S_append, List.take_append_drop]]
      simp
    have h5 : (sigma (V.getD (m + 1) 0)).length ≥ 2 := by
      generalize V.getD (m + 1) 0 = z
      by_cases hz : z = 0
      · rw [hz]; simp [sigma]
      · rw [sigma_ne hz]; simp
    have h6 : (sigma (V.getD m 0)).length ≥ 2 := by
      generalize V.getD m 0 = z
      by_cases hz : z = 0
      · rw [hz]; simp [sigma]
      · rw [sigma_ne hz]; simp
    omega
  have key : ∀ r, 2 ≤ r → r ≤ 3 → r ≤ (sigma (V.getD m 0)).length →
      (S V).getD (L + r - 1) 0 = 1 → (S V).getD (L + r) 0 = 0 →
      (sigma (V.getD m 0)).take r = 0 :: (List.replicate (r - 1) 1) →
      A284882 n = L + r := by
    intro r hr2 hr3 hrl h1 h0 htk
    have hP : 1 ≤ L + r ∧ A284881 (L + r) = -1 := by
      refine ⟨by omega, (T_iff_d (-1) (K := n + 2) (by omega) (by rw [hW]; omega)).2 ?_⟩
      rw [hW, h1, h0]; norm_num
    refine nth_eq_of_count _ hP ?_
    rw [count_eq_d (-1) (n + 2) _ (by rw [hW]; omega), hW, blk_take V m r hm hrl, htk, occd_neg,
      List.length_take_of_le hm.le]
    interval_cases r <;> simp [occd] <;> omega
  by_cases hz : V.getD m 0 = 0
  · rw [hz] at hb2 hsucc
    simp only [sigma, List.length_cons, List.length_nil, if_true] at hb2 hsucc
    have e := key 2 le_rfl (by norm_num) (by rw [hz]; simp [sigma])
      (by rw [show L + 2 - 1 = L + 1 by omega, blk_get V m 1 hm (by rw [hz]; simp [sigma]), hz]; rfl)
      (by rw [show L + 2 = (S (V.take (m + 1))).length by omega]; exact blk_start V m (by omega))
      (by rw [hz]; rfl)
    refine ⟨?_, ?_⟩
    · rw [e]
      refine ⟨by omega, (T_iff_d (-1) (K := n + 2) (by omega) (by rw [hW]; omega)).2 ?_⟩
      rw [hW, show L + 2 - 1 = L + 1 by omega, blk_get V m 1 hm (by rw [hz]; simp [sigma]),
        show L + 2 = (S (V.take (m + 1))).length by omega, blk_start V m (by omega), hz]
      norm_num [sigma]
    · rw [e]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      push_cast
      omega
  · rw [if_neg hz] at hb2
    have hs : sigma (V.getD m 0) = [0, 1, 1, 0] := sigma_ne hz
    have e := key 3 (by norm_num) le_rfl (by rw [hs]; simp)
      (by rw [show L + 3 - 1 = L + 2 by omega, blk_get V m 2 hm (by rw [hs]; simp), hs]; rfl)
      (by rw [blk_get V m 3 hm (by rw [hs]; simp), hs]; rfl)
      (by rw [hs]; rfl)
    refine ⟨?_, ?_⟩
    · rw [e]
      refine ⟨by omega, (T_iff_d (-1) (K := n + 2) (by omega) (by rw [hW]; omega)).2 ?_⟩
      rw [hW, show L + 3 - 1 = L + 2 by omega, blk_get V m 2 hm (by rw [hs]; simp),
        blk_get V m 3 hm (by rw [hs]; simp), hs]
      norm_num
    · rw [e]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      push_cast
      omega

/-- The (2y+1)-th and (2y+2)-th zeros of A284881 and their distances to 3n + 1. -/
lemma zero_pos (y : ℕ) :
    ((1 ≤ A284883 (2 * y + 1) ∧ A284881 (A284883 (2 * y + 1)) = 0) ∧
      (3 * (2 * y + 1) + 1 : ℤ) - A284883 (2 * y + 1) ∈ ({0, 1, 2, 3} : Finset ℤ)) ∧
    ((1 ≤ A284883 (2 * y + 2) ∧ A284881 (A284883 (2 * y + 2)) = 0) ∧
      (3 * (2 * y + 2) + 1 : ℤ) - A284883 (2 * y + 2) ∈ ({0, 1, 2, 3} : Finset ℤ)) := by
  set K := 2 * y + 3 with hK
  set V := iter K with hV
  have hVlen := length_iter K
  rw [← hV] at hVlen
  have hW : iter (K + 1) = S V := iter_succ K
  have hWlen := length_S V
  rw [← hW] at hWlen
  have hVS : V = S (iter (K - 1)) := by rw [hV, ← iter_succ, show K - 1 + 1 = K by omega]
  have hhalf := (counts_S (iter (K - 1))).1
  have hlow := length_S (iter (K - 1))
  have hKm := length_iter (K - 1)
  rw [← hVS] at hhalf hlow
  -- the number of nonzero letters among the first j letters of V
  let o : ℕ → ℕ := fun j => (V.take j).length - (V.take j).count 0
  have ho_succ : ∀ j, j < V.length → o (j + 1) = o j + (if V.getD j 0 = 0 then 0 else 1) := by
    intro j hj
    have h1 := count_take_succ V j hj
    have h2 : (V.take (j + 1)).length = (V.take j).length + 1 := by
      simp [List.length_take]; omega
    have h3 := List.count_le_length (a := 0) (l := V.take j)
    show (V.take (j + 1)).length - (V.take (j + 1)).count 0 =
      (V.take j).length - (V.take j).count 0 + _
    rw [h1, h2]
    split_ifs <;> omega
  have hoV : y < o (V.length - 1) := by
    have h1 := ho_succ (V.length - 1) (by omega)
    rw [show V.length - 1 + 1 = V.length by omega] at h1
    have h2 : o V.length = V.length - V.count 0 := by
      show (V.take V.length).length - (V.take V.length).count 0 = _
      rw [List.take_length]
    split_ifs at h1 <;> omega
  have hex : ∃ j, y < o j := ⟨_, hoV⟩
  set j0 := Nat.find hex with hj0
  have hj0spec : y < o j0 := Nat.find_spec hex
  have hj0le : j0 ≤ V.length - 1 := Nat.find_min' hex hoV
  have hj0pos : j0 ≠ 0 := by
    intro h
    rw [h] at hj0spec
    simp [o] at hj0spec
  set m := j0 - 1 with hm_def
  have hm : m < V.length := by omega
  have hm2 : m + 1 < V.length := by omega
  have hom : ¬ y < o m := Nat.find_min hex (by omega)
  have hos := ho_succ m hm
  rw [show m + 1 = j0 by omega] at hos
  have hz : V.getD m 0 ≠ 0 := by
    intro h; rw [if_pos h] at hos; omega
  rw [if_neg hz] at hos
  have hs : sigma (V.getD m 0) = [0, 1, 1, 0] := sigma_ne hz
  have hb1 := bal_iter K m (by omega) hm
  have hb2 := bal_iter K (m + 1) (by omega) hm2
  rw [← hV] at hb1 hb2
  rw [count_take_succ V m hm, if_neg hz] at hb2
  have hc := (counts_S (V.take m)).2
  rw [List.length_take_of_le hm.le] at hc
  have hzm := List.count_le_length (a := 0) (l := V.take m)
  rw [List.length_take_of_le hm.le] at hzm
  have hoy : (V.take m).length - (V.take m).count 0 = y := by
    show o m = y; omega
  rw [List.length_take_of_le hm.le] at hoy
  have hsucc := len_S_take_succ V m hm
  rw [hs] at hsucc
  simp only [List.length_cons, List.length_nil] at hsucc
  set L := (S (V.take m)).length with hL
  have hLW : L + 5 ≤ (S V).length := by
    have h7 := len_S_take_succ V (m + 1) hm2
    have h4 : (S (V.take (m + 2))).length ≤ (S V).length := by
      rw [show S V = S (V.take (m + 2)) ++ S (V.drop (m + 2)) by
        rw [← S_append, List.take_append_drop]]
      simp
    have h5 : (sigma (V.getD (m + 1) 0)).length ≥ 2 := by
      generalize V.getD (m + 1) 0 = z
      by_cases hz : z = 0
      · rw [hz]; simp [sigma]
      · rw [sigma_ne hz]; simp
    rw [show m + 1 + 1 = m + 2 by omega] at h7
    omega
  have g1 : (S V).getD (L + 1) 0 = 1 := by rw [blk_get V m 1 hm (by rw [hs]; simp), hs]; rfl
  have g2 : (S V).getD (L + 2) 0 = 1 := by rw [blk_get V m 2 hm (by rw [hs]; simp), hs]; rfl
  have g3 : (S V).getD (L + 3) 0 = 0 := by rw [blk_get V m 3 hm (by rw [hs]; simp), hs]; rfl
  have g4 : (S V).getD (L + 4) 0 = 0 := by
    rw [show L + 4 = (S (V.take (m + 1))).length by omega]; exact blk_start V m hm2
  have hP1 : 1 ≤ L + 2 ∧ A284881 (L + 2) = 0 := by
    refine ⟨by omega, (T_iff_d 0 (K := K + 1) (by omega) (by rw [hW]; omega)).2 ?_⟩
    rw [hW, show L + 2 - 1 = L + 1 by omega, g1, g2]; norm_num
  have hP2 : 1 ≤ L + 4 ∧ A284881 (L + 4) = 0 := by
    refine ⟨by omega, (T_iff_d 0 (K := K + 1) (by omega) (by rw [hW]; omega)).2 ?_⟩
    rw [hW, show L + 4 - 1 = L + 3 by omega, g3, g4]; norm_num
  have e1 : A284883 (2 * y + 1) = L + 2 := by
    unfold A284883
    rw [Nat.add_sub_cancel]
    refine nth_eq_of_count _ hP1 ?_
    rw [count_eq_d 0 (K + 1) _ (by rw [hW]; omega), hW, blk_take V m 2 hm (by rw [hs]; simp), hs]
    have := occd_zero (V.take m) [1]
    simp only [List.take, List.length_take_of_le hm.le] at this ⊢
    simp [occd] at this ⊢
    omega
  have e2 : A284883 (2 * y + 2) = L + 4 := by
    unfold A284883
    rw [show 2 * y + 2 - 1 = 2 * y + 1 by omega]
    refine nth_eq_of_count _ hP2 ?_
    rw [count_eq_d 0 (K + 1) _ (by rw [hW]; omega), hW, blk_take V m 4 hm (by rw [hs]; simp), hs]
    have := occd_zero (V.take m) [1, 1, 0]
    simp only [List.take, List.length_take_of_le hm.le] at this ⊢
    simp [occd] at this ⊢
    omega
  rw [e1, e2]
  refine ⟨⟨hP1, ?_⟩, ⟨hP2, ?_⟩⟩ <;>
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    push_cast
    omega

lemma zero_all (n : ℕ) (hn : 1 ≤ n) :
    (1 ≤ A284883 n ∧ A284881 (A284883 n) = 0) ∧
      (3 * n + 1 : ℤ) - A284883 n ∈ ({0, 1, 2, 3} : Finset ℤ) := by
  obtain ⟨y, hy | hy⟩ := Nat.even_or_odd' (n - 1)
  · obtain rfl : n = 2 * y + 1 := by omega
    exact (zero_pos y).1
  · obtain rfl : n = 2 * y + 2 := by omega
    exact (zero_pos y).2

lemma one_mem (n : ℕ) : 1 ≤ a n ∧ A284881 (a n) = 1 :=
  Nat.nth_mem_of_infinite infinite_T (n - 1)

lemma vals (i : ℕ) : A284881 i = -1 ∨ A284881 i = 0 ∨ A284881 i = 1 := by
  unfold A284881 A284878
  rw [Nat.add_sub_cancel]
  rcases getD01 (i + 1) i with h | h <;> rcases getD01 i (i - 1) with h' | h' <;>
    rw [h, h'] <;> norm_num

end A284884C2

open OMA.S_oeis_a284884_c2 A284884C2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a284884_c2.main := by
  refine ⟨part1, fun n hn => (neg_pos n hn).2, fun n hn => (zero_all n hn).2,
    ⟨fun n hn => ⟨(neg_pos n hn).1.1, (zero_all n hn).1.1, (one_mem n).1⟩, ?_, ?_⟩, ?_⟩
  · intro i hi
    rcases vals i with h | h | h
    · refine Or.inl ⟨Nat.count (fun i => 1 ≤ i ∧ A284881 i = -1) i + 1, by omega, ?_⟩
      unfold A284882; rw [Nat.add_sub_cancel]; exact Nat.nth_count ⟨hi, h⟩
    · refine Or.inr (Or.inl ⟨Nat.count (fun i => 1 ≤ i ∧ A284881 i = 0) i + 1, by omega, ?_⟩)
      unfold A284883; rw [Nat.add_sub_cancel]; exact Nat.nth_count ⟨hi, h⟩
    · refine Or.inr (Or.inr ⟨Nat.count (fun i => 1 ≤ i ∧ A284881 i = 1) i + 1, by omega, ?_⟩)
      unfold a; rw [Nat.add_sub_cancel]; exact Nat.nth_count ⟨hi, h⟩
  · intro n m hn hm
    have h1 := (neg_pos n hn).1.2
    have h2 := (zero_all n hn).1.2
    have h3 := (zero_all m hm).1.2
    have h4 := (one_mem m).2
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rw [h, h3] at h1; norm_num at h1
    · rw [h, h4] at h1; norm_num at h1
    · rw [h, h4] at h2; norm_num at h2
  · intro n hn
    have := part1 n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
    omega
