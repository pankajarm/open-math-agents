import OMAStatements.S_oeis_a324605_c2

/-!
# Proof of A324605 (complete edition)

Proves all three conjectures for OEIS A324605:
1. `T(2*n, 2) = 2` for all `n ≥ 1`, and
2. `T(2*n + 1, 2) = 4*n + 1` for all `n ≥ 1`,
   adapting the current upstream proof of `oeis-a324605` on main (`@Ixionnyu` PR 385545,
   shortening `@ceejcake` PR 65696).
3. `T(n, n) = A056188(n)` for all `n ≥ 2`: every Hamiltonian cycle on the directed `n × n`
   torus has constant outgoing step along each anti-diagonal `x + y ≡ s (mod n)` (since each
   vertex has in-degree 1 from its left and lower neighbors), hence is periodic with period `n`,
   and repeating a length-`n` block `u` `n` times yields a Hamiltonian cycle if and only if
   `gcd(u.count true, n) = 1`, giving `∑_{k < n, gcd(k, n) = 1} C(n, k) = A056188(n)`.

Credit: `@pankajarm`; extending `oeis-a324605` by `@ceejcake` (statement PR 65420, first proof
PR 65696) and `@Ixionnyu` (PR 385545, current proof on main).
-/

open OMA.S_oeis_a324605_c2

namespace TorusMax

abbrev Point := ℕ × ℕ

def good (n : ℕ) (seen : List Point) (p : Point) : List Bool → Bool
  | [] => decide (p = (0, 0))
  | b :: w => if p ∈ seen then false else good n (p :: seen) (step n 2 p b) w

/-- Number of words of length exactly m accepted by `good`. -/
def cnt (n : ℕ) : ℕ → List Point → Point → ℕ
  | 0, _, p => if p = (0, 0) then 1 else 0
  | m + 1, seen, p => if p ∈ seen then 0 else
      cnt n m (p :: seen) (step n 2 p true) + cnt n m (p :: seen) (step n 2 p false)

lemma count_branches (ws : List (List Bool)) (f : List Bool → Bool) :
    (ws.flatMap (fun w => [true :: w, false :: w])).countP f =
      ws.countP (fun w => f (true :: w)) + ws.countP (fun w => f (false :: w)) := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    simp only [List.flatMap_cons, List.countP_append, List.countP_cons, List.countP_nil, ih]
    omega

lemma words_len : ∀ {L : ℕ} {w : List Bool}, w ∈ words L → w.length = L
  | 0, w, h => by simp [words] at h; simp [h]
  | L + 1, w, h => by
    simp only [words, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h
    obtain ⟨v, hv, rfl | rfl⟩ := h <;> simp [words_len hv]

lemma cnt_count (n m : ℕ) (seen : List Point) (p : Point) :
    cnt n m seen p = (words m).countP (good n seen p) := by
  induction m generalizing seen p with
  | zero => simp [cnt, words, good]
  | succ m ih =>
    rw [show words (m + 1) = (words m).flatMap (fun w => [true :: w, false :: w]) from rfl,
      count_branches]
    by_cases hp : p ∈ seen
    · simp [cnt, good, hp]
    · simp [cnt, good, hp, ih]

lemma scan_ne_nil (n : ℕ) (p : Point) (w : List Bool) :
    w.scanl (step n 2) p ≠ [] := by
  cases w <;> simp

lemma good_spec (n : ℕ) (seen : List Point) (p : Point) (w : List Bool) :
    good n seen p w = true ↔
      (w.scanl (step n 2) p).getLast? = some (0, 0) ∧
      (w.scanl (step n 2) p).dropLast.Nodup ∧
      ∀ q ∈ (w.scanl (step n 2) p).dropLast, q ∉ seen := by
  induction w generalizing seen p with
  | nil => simp [good]
  | cons b w ih =>
    simp only [good, List.scanl_cons]
    rw [List.dropLast_cons_of_ne_nil (scan_ne_nil n _ w)]
    rw [List.getLast?_cons_of_ne_nil (scan_ne_nil n _ w)]
    by_cases hp : p ∈ seen
    · simp [hp]
    · rw [if_neg hp, ih]
      simp only [List.nodup_cons]
      constructor
      · rintro ⟨hL, hN, hD⟩
        refine ⟨hL, ⟨?_, hN⟩, ?_⟩
        · intro h; exact hD p h (by simp)
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact hp
          · intro h; exact hD q hq (List.mem_cons_of_mem p h)
      · rintro ⟨hL, ⟨hpn, hN⟩, hD⟩
        refine ⟨hL, hN, ?_⟩
        intro q hq h
        rcases List.mem_cons.mp h with he | hs
        · subst q; exact hpn hq
        · exact hD q (List.mem_cons_of_mem p hq) hs

lemma good_start (n : ℕ) (w : List Bool) :
    good n [] (0, 0) w = true ↔ w = [] ∨ IsLoop n 2 w := by
  rw [good_spec]
  simp only [List.not_mem_nil]
  by_cases hw : w = []
  · subst w; simp
  · simp [hw, IsLoop, path]

lemma cnt_loops (n L : ℕ) (hL : 1 ≤ L) :
    cnt n L [] (0, 0) = (words L).countP (fun w => decide (IsLoop n 2 w)) := by
  rw [cnt_count]
  apply List.countP_congr
  intro w hw
  have hne : w ≠ [] := by
    intro h
    have := words_len hw
    subst h
    simp at this
    omega
  rw [good_start]
  simp [hne]

lemma cnt_origin (n m : ℕ) (seen : List Point) (h : (0, 0) ∈ seen) :
    cnt n m seen (0, 0) = if m = 0 then 1 else 0 := by
  cases m <;> simp [cnt, h]

lemma cnt_visited (n m : ℕ) (seen : List Point) (p : Point)
    (hp : p ∈ seen) (hz : p ≠ (0, 0)) : cnt n m seen p = 0 := by
  cases m <;> simp [cnt, hp, hz]

lemma cnt_zero_ne (n : ℕ) (seen : List Point) (p : Point) (hz : p ≠ (0, 0)) :
    cnt n 0 seen p = 0 := by
  simp [cnt, hz]

lemma cnt_fresh (n m : ℕ) (seen : List Point) (p : Point) (hp : p ∉ seen) :
    cnt n (m + 1) seen p =
      cnt n m (p :: seen) (step n 2 p true) + cnt n m (p :: seen) (step n 2 p false) := by
  simp only [cnt, hp, if_false]

def Covers (n : ℕ) (seen : List Point) : Prop :=
  ∀ x < n, (x, 0) ∈ seen ∨ (x, 1) ∈ seen

lemma covers_cons {n : ℕ} {seen : List Point} (h : Covers n seen) (p : Point) :
    Covers n (p :: seen) := by
  intro x hx
  rcases h x hx with h | h
  · exact Or.inl (List.mem_cons_of_mem _ h)
  · exact Or.inr (List.mem_cons_of_mem _ h)

lemma cnt_blocked (n m : ℕ) (seen : List Point) (x : ℕ)
    (hn : 0 < n) (hx : x < n) (hc : Covers n seen)
    (ho : (0, 1) ∈ seen) : cnt n m seen (x, 1) = 0 := by
  induction m generalizing seen x with
  | zero => simp [cnt]
  | succ m ih =>
    by_cases hp : (x, 1) ∈ seen
    · simp [cnt, hp]
    · have hz : x ≠ 0 := by intro h; subst x; exact hp ho
      have h0 : (x, 0) ∈ seen := (hc x hx).resolve_right hp
      have hR : step n 2 (x, 1) true = ((x + 1) % n, 1) := by simp [step]
      have hU : step n 2 (x, 1) false = (x, 0) := by simp [step]
      rw [cnt_fresh n m seen (x, 1) hp, hR, hU]
      rw [ih _ _ (Nat.mod_lt _ hn) (covers_cons hc _) (by simp [ho])]
      rw [cnt_visited n m _ (x, 0) (by simp [h0]) (by simp [hz])]

def Past (x : ℕ) (seen : List Point) : Prop :=
  (∀ p ∈ seen, p.1 < x) ∧
  ∀ j < x, (j, 0) ∈ seen ∨ (j, 1) ∈ seen

lemma past_not_mem {x y : ℕ} {seen : List Point} (h : Past x seen) :
    (x, y) ∉ seen := by
  intro hp
  have := h.1 (x, y) hp
  omega

lemma past_succ {x y : ℕ} {seen : List Point} (h : Past x seen) (hy : y < 2) :
    Past (x + 1) ((x, y) :: seen) := by
  constructor
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · simp
    · have := h.1 p hp; omega
  · intro j hj
    by_cases he : j = x
    · subst j
      rcases (show y = 0 ∨ y = 1 by omega) with rfl | rfl <;> simp
    · rcases h.2 j (by omega) with h0 | h1
      · exact Or.inl (by simp [h0])
      · exact Or.inr (by simp [h1])

lemma past_cons {x : ℕ} {seen : List Point} (h : Past x seen) (p : Point)
    (hp : p.1 < x) : Past x (p :: seen) := by
  constructor
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hp
    · exact h.1 q hq
  · intro j hj
    rcases h.2 j hj with h0 | h1
    · exact Or.inl (by simp [h0])
    · exact Or.inr (by simp [h1])

lemma step_up (n x y : ℕ) (hy : y < 2) :
    step n 2 (x, y) false = (x, 1 - y) := by
  rcases (show y = 0 ∨ y = 1 by omega) with rfl | rfl <;> simp [step]

lemma cnt_one (n x y : ℕ) (seen : List Point) (hx : 0 < x) (hy : y < 2)
    (hp : Past x seen) :
    cnt n 1 seen (x, y) = cnt n 0 ((x, y) :: seen) ((x + 1) % n, y) := by
  have hR : step n 2 (x, y) true = ((x + 1) % n, y) := by simp [step]
  rw [cnt_fresh n 0 seen (x, y) (past_not_mem hp), hR, step_up n x y hy,
    cnt_zero_ne n _ (x, 1 - y) (by simp [Nat.ne_of_gt hx])]
  simp

lemma cnt_expand (n m x y : ℕ) (seen : List Point)
    (hx : 0 < x) (hy : y < 2) (hp : Past x seen) :
    cnt n (m + 2) seen (x, y) =
      cnt n (m + 1) ((x, y) :: seen) ((x + 1) % n, y) +
      cnt n m ((x, 1 - y) :: (x, y) :: seen) ((x + 1) % n, 1 - y) := by
  have hf : 1 - y < 2 := by omega
  have hne : 1 - y ≠ y := by omega
  have hz : (x, y) ≠ (0, 0) := by simp [Nat.ne_of_gt hx]
  have hfresh : (x, 1 - y) ∉ (x, y) :: seen := by
    simp [hne, past_not_mem hp]
  rw [show m + 2 = (m + 1) + 1 by omega, cnt_fresh n (m + 1) seen (x, y) (past_not_mem hp)]
  have hR : step n 2 (x, y) true = ((x + 1) % n, y) := by simp [step]
  rw [hR, step_up n x y hy]
  rw [cnt_fresh n m _ (x, 1 - y) hfresh]
  have hRf : step n 2 (x, 1 - y) true = ((x + 1) % n, 1 - y) := by simp [step]
  rw [hRf, step_up n x (1 - y) hf]
  have hback : 1 - (1 - y) = y := by omega
  rw [hback, cnt_visited n m _ (x, y) (by simp) hz]
  simp

/-- `choose r (a - b)`, and 0 when a < b. -/
def ch (r a b : ℕ) : ℕ := if b ≤ a then r.choose (a - b) else 0

/-- Closed form of the number of loop completions with r columns left. -/
def G (r m y : ℕ) (s : Bool) : ℕ :=
  if (y + m + r) % 2 = 0 then ch r m r + (if s then 0 else ch r m (r + 1)) else 0

lemma ch_step1 (r t b : ℕ) : ch (r + 1) (t + 2) (b + 1) = ch r (t + 1) b + ch r t b := by
  unfold ch
  by_cases h1 : b ≤ t
  · rw [if_pos (by omega), if_pos (by omega), if_pos h1]
    obtain ⟨i, rfl⟩ : ∃ i, t = b + i := ⟨t - b, by omega⟩
    rw [show b + i + 2 - (b + 1) = i + 1 by omega, show b + i + 1 - b = i + 1 by omega,
      show b + i - b = i by omega, Nat.choose_succ_succ', Nat.add_comm]
  · by_cases h2 : b = t + 1
    · rw [if_pos (by omega), if_pos (by omega), if_neg h1,
        show t + 2 - (b + 1) = 0 by omega, show t + 1 - b = 0 by omega]
      simp
    · rw [if_neg (by omega), if_neg (by omega), if_neg h1]

lemma ch_step0 (r b : ℕ) : ch (r + 1) 1 (b + 1) = ch r 0 b := by
  unfold ch
  by_cases h : b = 0
  · subst b; simp
  · rw [if_neg (by omega), if_neg (by omega)]

lemma G_zero (r y : ℕ) (s : Bool) : G (r + 1) 0 y s = 0 := by
  simp [G, ch]

lemma G_one (r y : ℕ) (s : Bool) : G (r + 1) 1 y s = G r 0 y s := by
  unfold G
  rw [ch_step0, ch_step0]
  split_ifs <;> omega

lemma G_step (r t y : ℕ) (s : Bool) (hy : y < 2) :
    G (r + 1) (t + 2) y s = G r (t + 1) y s + G r t (1 - y) s := by
  unfold G
  rw [ch_step1, ch_step1]
  cases s <;> simp only [Bool.false_eq_true, if_false, if_true] <;> split_ifs <;> omega

lemma cnt_column (r : ℕ) : ∀ (n x m y : ℕ) (seen : List Point),
    n = x + r → 0 < x → y < 2 → Past x seen → (0, 0) ∈ seen →
    cnt n m seen (x % n, y) = G r m y (decide ((0, 1) ∈ seen)) := by
  induction r with
  | zero =>
    intro n x m y seen hn hx hy hp ho
    have hxn : x % n = 0 := by rw [hn, Nat.add_zero, Nat.mod_self]
    have hnpos : 0 < n := by omega
    have hc : Covers n seen := by
      intro j hj; exact hp.2 j (by omega)
    rw [hxn]
    rcases (show y = 0 ∨ y = 1 by omega) with rfl | rfl
    · rw [cnt_origin n m seen ho]
      rcases m with _ | _ | m <;> simp [G, ch]
    · by_cases hv : (0, 1) ∈ seen
      · rw [cnt_visited n m seen (0, 1) hv (by decide)]
        rcases m with _ | _ | m <;> simp [G, ch, hv]
      · rcases m with _ | t
        · simp [cnt, G]
        · rw [cnt_fresh n t seen (0, 1) hv]
          have hR : step n 2 (0, 1) true = (1 % n, 1) := by simp [step]
          have hU : step n 2 (0, 1) false = (0, 0) := by simp [step]
          rw [hR, hU, cnt_blocked n t _ (1 % n) hnpos (Nat.mod_lt _ hnpos)
            (covers_cons hc _) (by simp), cnt_origin n t _ (by simp [ho])]
          rcases t with _ | _ | t <;> simp [G, ch, hv]
  | succ r ih =>
    intro n x m y seen hn hx hy hp ho
    have hxn : x < n := by omega
    rw [Nat.mod_eq_of_lt hxn]
    have hx0 : x ≠ 0 := by omega
    have hz : (x, y) ≠ (0, 0) := by simp [hx0]
    have hs1 : decide ((0, 1) ∈ (x, y) :: seen) = decide ((0, 1) ∈ seen) := by
      simp [Ne.symm hx0]
    have hs2 : decide ((0, 1) ∈ (x, 1 - y) :: (x, y) :: seen) =
        decide ((0, 1) ∈ seen) := by
      simp [Ne.symm hx0]
    match m with
    | 0 => rw [cnt_zero_ne n seen _ hz, G_zero]
    | 1 =>
      rw [cnt_one n x y seen hx hy hp, ih n (x + 1) 0 y _ (by omega) (by omega) hy
        (past_succ hp hy) (by simp [ho]), hs1, G_one r y _]
    | t + 2 =>
      rw [cnt_expand n t x y seen hx hy hp, ih n (x + 1) (t + 1) y _ (by omega) (by omega) hy
        (past_succ hp hy) (by simp [ho]), ih n (x + 1) t (1 - y) _ (by omega) (by omega)
        (by omega) (past_cons (past_succ hp hy) _ (by simp)) (by simp [ho]), hs1, hs2,
        G_step r t y _ hy]

lemma cnt_top (n t : ℕ) (hn : 2 ≤ n) :
    cnt n (t + 2) [] (0, 0) =
      G (n - 1) (t + 1) 0 false + (G (n - 1) t 1 true + if t = 0 then 1 else 0) := by
  rw [cnt_fresh n (t + 1) [] (0, 0) (by simp)]
  have hR : step n 2 (0, 0) true = (1 % n, 0) := by simp [step]
  have hU : step n 2 (0, 0) false = (0, 1) := by simp [step]
  rw [hR, hU, cnt_fresh n t [(0, 0)] (0, 1) (by simp)]
  have hR' : step n 2 (0, 1) true = (1 % n, 1) := by simp [step]
  have hU' : step n 2 (0, 1) false = (0, 0) := by simp [step]
  rw [hR', hU', cnt_origin n t _ (by simp)]
  have hp : Past 1 [(0, 0)] := by
    constructor
    · simp
    · intro j hj
      have : j = 0 := by omega
      subst j; simp
  have hp2 : Past 1 [(0, 1), (0, 0)] := past_cons hp (0, 1) (by simp)
  rw [cnt_column (n - 1) n 1 (t + 1) 0 [(0, 0)] (by omega) (by omega) (by omega) hp (by simp),
    cnt_column (n - 1) n 1 t 1 [(0, 1), (0, 0)] (by omega) (by omega) (by omega) hp2 (by simp)]
  simp

lemma cnt_longest (r t : ℕ) (hr : 0 < r) (ht : t = 2 * r) :
    cnt (r + 1) (t + 2) [] (0, 0) = if r % 2 = 0 then 0 else 2 := by
  rw [cnt_top _ _ (by omega), Nat.add_sub_cancel]
  by_cases h : r % 2 = 0
  · simp (disch := omega) [G, if_neg, h]
  · simp (disch := omega) [G, ch, if_neg, if_pos, h, show t + 1 - r = r + 1 by omega,
      show t + 1 - (r + 1) = r by omega, show t - r = r by omega]

lemma cnt_second (s t : ℕ) (hs : s % 2 = 1) (ht : t = 2 * s + 1) :
    cnt (s + 2) (t + 2) [] (0, 0) = 2 * s + 3 := by
  rw [cnt_top _ _ (by omega), show s + 2 - 1 = s + 1 by omega]
  simp (disch := omega) [G, ch, if_neg, if_pos, show t + 1 - (s + 1) = s + 1 by omega,
    show t + 1 - (s + 1 + 1) = s by omega, show t - (s + 1) = s by omega,
    Nat.choose_succ_self_right]
  omega

lemma upto_len (N : ℕ) (w : List Bool) (hw : w ∈ (List.range (N + 1)).flatMap words) :
    w.length ≤ N := by
  rw [List.mem_flatMap] at hw
  obtain ⟨j, hj, hw⟩ := hw
  rw [words_len hw]
  have := List.mem_range.mp hj
  omega

lemma count_upto (q : List Bool → Bool) (N : ℕ) : ∀ L : ℕ, L ≤ N →
    ((List.range (N + 1)).flatMap words).countP (fun w => decide (w.length = L) && q w) =
      (words L).countP q := by
  induction N with
  | zero =>
    intro L hL
    have hL0 : L = 0 := by omega
    subst hL0
    simp [words]
  | succ N ih =>
    intro L hL
    rw [List.range_succ, List.flatMap_append, List.countP_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    by_cases h : L ≤ N
    · rw [ih L h]
      have h0 : (words (N + 1)).countP (fun w => decide (w.length = L) && q w) = 0 := by
        rw [List.countP_eq_zero]
        intro w hw
        have := words_len hw
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
        intro h'
        omega
      omega
    · have hL' : L = N + 1 := by omega
      subst hL'
      have h0 : ((List.range (N + 1)).flatMap words).countP
          (fun w => decide (w.length = N + 1) && q w) = 0 := by
        rw [List.countP_eq_zero]
        intro w hw
        have := upto_len N w hw
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
        intro h'
        omega
      rw [h0, zero_add]
      apply List.countP_congr
      intro w hw
      simp [words_len hw]

lemma countLen (n k L : ℕ) (hL : L ≤ n * k) :
    (loops n k).countP (fun w => decide (w.length = L)) =
      (words L).countP (fun w => decide (IsLoop n k w)) := by
  unfold loops
  rw [List.countP_filter]
  exact count_upto _ (n * k) L hL

lemma loops_len (n k : ℕ) (w : List Bool) (hw : w ∈ loops n k) : w.length ≤ n * k := by
  unfold loops at hw
  exact upto_len (n * k) w (List.mem_filter.mp hw).1

lemma foldr_max_le (l : List ℕ) (M : ℕ) (h : ∀ x ∈ l, x ≤ M) : l.foldr max 0 ≤ M := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons]
    exact max_le (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

lemma le_foldr_max (l : List ℕ) (x : ℕ) (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

lemma T_eq (n k M : ℕ) (h1 : ∀ w ∈ loops n k, w.length ≤ M)
    (h2 : 0 < (loops n k).countP (fun w => decide (w.length = M))) :
    T n k = (loops n k).countP (fun w => decide (w.length = M)) := by
  have hM : maxLen n k = M := by
    obtain ⟨w, hw, hwl⟩ := List.countP_pos_iff.mp h2
    simp only [decide_eq_true_eq] at hwl
    apply le_antisymm
    · apply foldr_max_le
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨v, hv, rfl⟩ := hx
      exact h1 v hv
    · rw [← hwl]
      exact le_foldr_max _ _ (List.mem_map_of_mem hw)
  unfold T
  rw [hM]

theorem result :
    (∀ n : ℕ, 1 ≤ n → T (2 * n) 2 = 2) ∧
    (∀ n : ℕ, 1 ≤ n → T (2 * n + 1) 2 = 4 * n + 1) := by
  constructor
  · intro n hn
    obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
    have hc : (loops (2 * (d + 1)) 2).countP (fun w => decide (w.length = 4 * d + 4)) = 2 := by
      rw [countLen _ _ _ (by omega), ← cnt_loops _ _ (by omega),
        show 4 * d + 4 = (4 * d + 2) + 2 by omega,
        show 2 * (d + 1) = (2 * d + 1) + 1 by omega,
        cnt_longest _ _ (by omega) (by omega)]
      split <;> omega
    rw [T_eq _ _ (4 * d + 4) (fun w hw => by have := loops_len _ _ w hw; omega) (by omega), hc]
  · intro n hn
    obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
    have hc0 : (loops (2 * (d + 1) + 1) 2).countP
        (fun w => decide (w.length = 4 * d + 6)) = 0 := by
      rw [countLen _ _ _ (by omega), ← cnt_loops _ _ (by omega),
        show 4 * d + 6 = (4 * d + 4) + 2 by omega,
        show 2 * (d + 1) + 1 = (2 * d + 2) + 1 by omega,
        cnt_longest _ _ (by omega) (by omega)]
      split <;> omega
    have hc : (loops (2 * (d + 1) + 1) 2).countP
        (fun w => decide (w.length = 4 * d + 5)) = 4 * (d + 1) + 1 := by
      rw [countLen _ _ _ (by omega), ← cnt_loops _ _ (by omega),
        show 4 * d + 5 = (4 * d + 3) + 2 by omega,
        show 2 * (d + 1) + 1 = (2 * d + 1) + 2 by omega,
        cnt_second _ _ (by omega) (by omega)]
      omega
    have hle : ∀ w ∈ loops (2 * (d + 1) + 1) 2, w.length ≤ 4 * d + 5 := by
      intro w hw
      have h1 := loops_len _ _ w hw
      have h2 := (List.countP_eq_zero.mp hc0) w hw
      simp only [decide_eq_true_eq] at h2
      omega
    rw [T_eq _ _ (4 * d + 5) hle (by omega), hc]

end TorusMax

namespace TorusDiag

open OMA.S_oeis_a324605_c2

lemma words_nodup (L : ℕ) : (words L).Nodup := by
  induction L with
  | zero => simp [words]
  | succ L ih =>
    rw [show words (L + 1) = (words L).flatMap (fun w => [true :: w, false :: w]) from rfl]
    rw [List.nodup_flatMap]
    refine ⟨fun w _ => by simp, ?_⟩
    exact ih.imp fun hne x hx1 hx2 => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;> simp at h <;> exact hne h

lemma mem_words_iff {L : ℕ} {w : List Bool} : w ∈ words L ↔ w.length = L := by
  constructor
  · exact TorusMax.words_len
  · intro h
    induction w generalizing L with
    | nil =>
      subst h
      simp [words]
    | cons b v ih =>
      subst h
      simp only [List.length_cons, words, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
        or_false]
      refine ⟨v, ih rfl, ?_⟩
      cases b <;> simp

/-- Closed-form position on the `n × n` torus after walking `v` from `(0, 0)`. -/
def pos (n : ℕ) (v : List Bool) : ℕ × ℕ :=
  (v.count true % n, v.count false % n)

lemma foldl_step_eq (n a b : ℕ) (v : List Bool) :
    v.foldl (step n n) (a % n, b % n) = ((a + v.count true) % n, (b + v.count false) % n) := by
  induction v generalizing a b with
  | nil => simp
  | cons c v ih =>
    cases c with
    | true =>
      simp only [List.foldl_cons, step, ite_true, List.count_cons_self]
      rw [List.count_cons_of_ne (by decide : true ≠ false),
        show (a % n + 1) % n = (a + 1) % n by simp [Nat.add_mod], ih (a + 1) b]
      congr 1
      ring_nf
    | false =>
      simp only [List.foldl_cons, step, Bool.false_eq_true, ite_false, List.count_cons_self]
      rw [List.count_cons_of_ne (by decide : false ≠ true),
        show (b % n + 1) % n = (b + 1) % n by simp [Nat.add_mod], ih a (b + 1)]
      congr 1
      ring_nf

lemma foldl_step_zero (n : ℕ) (v : List Bool) :
    v.foldl (step n n) (0, 0) = pos n v := by
  have h := foldl_step_eq n 0 0 v
  simpa [pos] using h

lemma path_length (n : ℕ) (w : List Bool) : (path n n w).length = w.length + 1 := by
  simp [path]

lemma path_getElem (n : ℕ) (w : List Bool) (t : ℕ) (ht : t < (path n n w).length) :
    (path n n w)[t] = pos n (w.take t) := by
  simp only [path, List.getElem_scanl, foldl_step_zero]

lemma path_dropLast_length (n : ℕ) (w : List Bool) : (path n n w).dropLast.length = w.length := by
  simp [path]

lemma path_dropLast_getElem (n : ℕ) (w : List Bool) (t : ℕ)
    (ht : t < (path n n w).dropLast.length) :
    (path n n w).dropLast[t] = pos n (w.take t) := by
  rw [List.getElem_dropLast, path_getElem]

lemma path_getLast?_eq (n : ℕ) (w : List Bool) :
    (path n n w).getLast? = some (pos n w) := by
  simp [path, List.getLast?_scanl, foldl_step_zero]

lemma count_true_add_false (v : List Bool) : v.count true + v.count false = v.length := by
  induction v with
  | nil => simp
  | cons b v ih =>
    cases b <;> simp <;> omega

lemma pos_sum_mod (n : ℕ) (v : List Bool) :
    ((pos n v).1 + (pos n v).2) % n = v.length % n := by
  simp only [pos]
  rw [← Nat.add_mod, count_true_add_false]

lemma pos_take_succ (n : ℕ) (w : List Bool) (t : ℕ) (ht : t < w.length) :
    pos n (w.take (t + 1)) = step n n (pos n (w.take t)) w[t] := by
  rw [← foldl_step_zero, ← foldl_step_zero, List.take_succ_eq_append_getElem ht, List.foldl_append]
  simp

lemma pos_step_mod (n : ℕ) (w : List Bool) (_hw : 0 < w.length)
    (hret : (path n n w).getLast? = some (0, 0)) (t : ℕ) (ht : t < w.length) :
    pos n (w.take ((t + 1) % w.length)) = step n n (pos n (w.take t)) w[t] := by
  by_cases hlast : t + 1 < w.length
  · rw [Nat.mod_eq_of_lt hlast, pos_take_succ n w t ht]
  · have heq : t + 1 = w.length := by omega
    rw [heq, Nat.mod_self, List.take_zero, ← pos_take_succ n w t ht, heq, List.take_length]
    rw [path_getLast?_eq] at hret
    have h0 : pos n w = (0, 0) := Option.some.inj hret
    rw [h0]
    simp [pos]

/-- Repeat a length-`n` block `k` times. -/
def rep (k : ℕ) (u : List Bool) : List Bool :=
  (List.replicate k u).flatten

lemma rep_zero (u : List Bool) : rep 0 u = [] := rfl

lemma rep_succ (k : ℕ) (u : List Bool) : rep (k + 1) u = u ++ rep k u := rfl

lemma rep_length (k : ℕ) (u : List Bool) : (rep k u).length = k * u.length := by
  induction k with
  | zero => simp [rep]
  | succ k ih =>
    rw [rep_succ, List.length_append, ih]
    ring

lemma rep_take_block (k : ℕ) (hk : 1 ≤ k) (u : List Bool) :
    (rep k u).take u.length = u := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [rep_succ, List.take_left]

lemma rep_take_mul_add (m q i : ℕ) (u : List Bool) (hq : q ≤ m) (hi : i ≤ u.length)
    (hbound : q * u.length + i ≤ m * u.length) :
    (rep m u).take (q * u.length + i) = rep q u ++ u.take i := by
  induction q generalizing m with
  | zero =>
    simp only [Nat.zero_mul, zero_add, rep_zero, List.nil_append]
    cases m with
    | zero =>
      have hi0 : i = 0 := by omega
      subst hi0
      simp [rep]
    | succ m =>
      rw [rep_succ, List.take_append_of_le_length hi]
  | succ q ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [rep_succ, rep_succ, List.append_assoc]
      have h1 : (q + 1) * u.length + i = u.length + (q * u.length + i) := by ring
      rw [h1, List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]
      congr 1
      apply ih m (by omega)
      have : (m + 1) * u.length = u.length + m * u.length := by ring
      omega

lemma rep_count (k : ℕ) (u : List Bool) (b : Bool) :
    (rep k u).count b = k * u.count b := by
  induction k with
  | zero => simp [rep]
  | succ k ih =>
    rw [rep_succ, List.count_append, ih]
    ring

lemma rep_getElem (m : ℕ) (u : List Bool) (hu : 0 < u.length) (t : ℕ)
    (ht : t < (rep m u).length) :
    (rep m u)[t] = u[t % u.length]'(Nat.mod_lt t hu) := by
  induction m generalizing t with
  | zero => simp [rep] at ht
  | succ m ih =>
    by_cases hlt : t < u.length
    · simp only [rep_succ, List.getElem_append_left hlt, Nat.mod_eq_of_lt hlt]
    · have hge : u.length ≤ t := by omega
      have hlt' : t - u.length < (rep m u).length := by
        rw [rep_length] at ht ⊢
        have : (m + 1) * u.length = u.length + m * u.length := by ring
        omega
      have hmod : (t - u.length) % u.length = t % u.length := by
        rw [← Nat.add_mod_left u.length (t - u.length), Nat.add_sub_cancel' hge]
      simp only [rep_succ, List.getElem_append_right hge, ih (t - u.length) hlt', hmod]

lemma isLoop_rep_iff (n : ℕ) (hn : 2 ≤ n) (u : List Bool) (hu : u.length = n) :
    IsLoop n n (rep n u) ↔ Nat.Coprime (u.count true) n := by
  have hn0 : 0 < n := by omega
  have hlen : (rep n u).length = n * n := by rw [rep_length, hu]
  have hne : rep n u ≠ [] := by
    intro h
    have := congrArg List.length h
    rw [hlen] at this
    simp at this
    omega
  have hret : (path n n (rep n u)).getLast? = some (0, 0) := by
    rw [path_getLast?_eq]
    simp [pos, rep_count]
  constructor
  · intro ⟨_, _, hnodup⟩
    by_contra hncop
    set r := u.count true
    set d := Nat.gcd r n
    have hd_ne1 : d ≠ 1 := hncop
    have hd_dvd_r : d ∣ r := Nat.gcd_dvd_left r n
    have hd_dvd_n : d ∣ n := Nat.gcd_dvd_right r n
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right r hn0
    have hd_gt1 : 1 < d := by omega
    set q := n / d
    have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hn0 hd_dvd_n) hd_pos
    have hq_lt : q < n := Nat.div_lt_self hn0 hd_gt1
    have hqn_lt : q * n < (path n n (rep n u)).dropLast.length := by
      rw [path_dropLast_length, hlen]
      exact Nat.mul_lt_mul_of_pos_right hq_lt hn0
    have h0_lt : 0 < (path n n (rep n u)).dropLast.length := by
      rw [path_dropLast_length, hlen]
      positivity
    have htake : (rep n u).take (q * n) = rep q u := by
      have h := rep_take_mul_add n q 0 u (le_of_lt hq_lt) (Nat.zero_le _)
        (by rw [hu]; nlinarith)
      simpa [hu] using h
    have hpos_qn : pos n ((rep n u).take (q * n)) = (0, 0) := by
      rw [htake]
      simp only [pos, rep_count]
      have hr_mul : n ∣ q * r := by
        obtain ⟨a, ha⟩ := hd_dvd_r
        have hqd : q * d = n := Nat.div_mul_cancel hd_dvd_n
        refine ⟨a, ?_⟩
        calc
          q * r = q * (d * a) := by rw [ha]
          _ = (q * d) * a := by ring
          _ = n * a := by rw [hqd]
      have hf_mul : n ∣ q * u.count false := by
        have hsum : r + u.count false = n := by rw [← hu]; exact count_true_add_false u
        have hdiv_f : d ∣ u.count false := by
          have : u.count false = n - r := by omega
          rw [this]
          exact Nat.dvd_sub hd_dvd_n hd_dvd_r
        obtain ⟨b, hb⟩ := hdiv_f
        have hqd : q * d = n := Nat.div_mul_cancel hd_dvd_n
        refine ⟨b, ?_⟩
        calc
          q * u.count false = q * (d * b) := by rw [hb]
          _ = (q * d) * b := by ring
          _ = n * b := by rw [hqd]
      rw [Nat.mod_eq_zero_of_dvd hr_mul, Nat.mod_eq_zero_of_dvd hf_mul]
    have heq :
        (path n n (rep n u)).dropLast[q * n]'hqn_lt =
          (path n n (rep n u)).dropLast[0]'h0_lt := by
      rw [path_dropLast_getElem, path_dropLast_getElem, hpos_qn]
      simp [pos]
    have hidx := (List.nodup_iff_injective_getElem.mp hnodup)
      (a₁ := ⟨q * n, hqn_lt⟩) (a₂ := ⟨0, h0_lt⟩) heq
    simp only [Fin.mk.injEq] at hidx
    have : 0 < q * n := Nat.mul_pos hq_pos hn0
    omega
  · intro hcop
    refine ⟨hne, hret, ?_⟩
    rw [List.nodup_iff_injective_getElem]
    intro ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ heq
    simp only [Fin.mk.injEq]
    simp only at heq
    rw [path_dropLast_length, hlen] at ht₁ ht₂
    rw [path_dropLast_getElem, path_dropLast_getElem] at heq
    have hmod_eq : t₁ % n = t₂ % n := by
      have h1 := pos_sum_mod n ((rep n u).take t₁)
      have h2 := pos_sum_mod n ((rep n u).take t₂)
      rw [heq] at h1
      rw [List.length_take, hlen, min_eq_left (le_of_lt ht₁)] at h1
      rw [List.length_take, hlen, min_eq_left (le_of_lt ht₂)] at h2
      omega
    set q₁ := t₁ / n
    set q₂ := t₂ / n
    set i := t₁ % n
    have hi_lt : i < n := Nat.mod_lt t₁ hn0
    have hq₁_lt : q₁ < n := Nat.div_lt_of_lt_mul ht₁
    have hq₂_lt : q₂ < n := Nat.div_lt_of_lt_mul ht₂
    have ht₁_eq : t₁ = q₁ * n + i := by
      dsimp [q₁, i]
      have := Nat.div_add_mod t₁ n
      rw [mul_comm] at this
      omega
    have ht₂_eq : t₂ = q₂ * n + i := by
      rw [hmod_eq]
      dsimp [q₂]
      have := Nat.div_add_mod t₂ n
      rw [mul_comm] at this
      omega
    have htake₁ : (rep n u).take t₁ = rep q₁ u ++ u.take i := by
      rw [ht₁_eq]
      have h := rep_take_mul_add n q₁ i u (le_of_lt hq₁_lt) (by omega)
        (by rw [hu]; omega)
      simpa [hu] using h
    have htake₂ : (rep n u).take t₂ = rep q₂ u ++ u.take i := by
      rw [ht₂_eq]
      have h := rep_take_mul_add n q₂ i u (le_of_lt hq₂_lt) (by omega)
        (by rw [hu]; omega)
      simpa [hu] using h
    have hfst := congrArg Prod.fst heq
    simp only [htake₁, htake₂, pos, List.count_append, rep_count] at hfst
    have hmodeq : q₁ * u.count true ≡ q₂ * u.count true [MOD n] :=
      Nat.ModEq.add_right_cancel' ((u.take i).count true) hfst
    have hq_modeq : q₁ ≡ q₂ [MOD n] :=
      Nat.ModEq.cancel_right_of_coprime hcop.symm hmodeq
    have hq_eq : q₁ = q₂ := by
      rw [Nat.ModEq, Nat.mod_eq_of_lt hq₁_lt, Nat.mod_eq_of_lt hq₂_lt] at hq_modeq
      exact hq_modeq
    rw [ht₁_eq, ht₂_eq, hq_eq]

/-- Every Hamiltonian loop of length `n * n` on the `n × n` torus is periodic with period `n`. -/
lemma isLoop_periodic (n : ℕ) (hn : 2 ≤ n) (w : List Bool) (hw : w.length = n * n)
    (hloop : IsLoop n n w) : w = rep n (w.take n) := by
  have hn0 : 0 < n := by omega
  have hnn0 : 0 < n * n := by positivity
  obtain ⟨_, hret, hnodup⟩ := hloop
  set L := (path n n w).dropLast
  have hLlen : L.length = n * n := by rw [path_dropLast_length, hw]
  have hsub : L.toFinset ⊆ Finset.range n ×ˢ Finset.range n := by
    intro p hp
    rw [List.mem_toFinset, List.mem_iff_getElem] at hp
    obtain ⟨t, ht, rfl⟩ := hp
    rw [path_dropLast_getElem]
    simp only [Finset.mem_product, Finset.mem_range, pos]
    exact ⟨Nat.mod_lt _ hn0, Nat.mod_lt _ hn0⟩
  have hcard : (Finset.range n ×ˢ Finset.range n).card ≤ L.toFinset.card := by
    rw [List.toFinset_card_of_nodup hnodup, hLlen, Finset.card_product, Finset.card_range]
  have htoFinset : L.toFinset = Finset.range n ×ˢ Finset.range n :=
    Finset.eq_of_subset_of_card_le hsub hcard
  have hex : ∀ x < n, ∀ y < n, ∃ t : ℕ, ∃ _ : t < n * n, pos n (w.take t) = (x, y) := by
    intro x hx y hy
    have hmem : (x, y) ∈ L := by
      rw [← List.mem_toFinset, htoFinset, Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨hx, hy⟩
    rw [List.mem_iff_getElem] at hmem
    obtain ⟨t, ht, heq⟩ := hmem
    rw [path_dropLast_getElem] at heq
    exact ⟨t, by omega, heq⟩
  have huniq : ∀ t₁ t₂ : ℕ, t₁ < n * n → t₂ < n * n →
      pos n (w.take t₁) = pos n (w.take t₂) → t₁ = t₂ := by
    intro t₁ t₂ ht₁ ht₂ heq
    have h1 : L[t₁]'(by omega) = L[t₂]'(by omega) := by
      rw [path_dropLast_getElem, path_dropLast_getElem, heq]
    have h2 := (List.nodup_iff_injective_getElem.mp hnodup)
      (a₁ := ⟨t₁, by omega⟩) (a₂ := ⟨t₂, by omega⟩) h1
    simpa using h2
  -- Choose the unique visiting time and outgoing step for each grid point (x, y) with x < n, y < n.
  let idxOf : (x : ℕ) → (y : ℕ) → x < n → y < n → ℕ :=
    fun x y hx hy => Classical.choose (hex x hx y hy)
  have hidx_lt : ∀ x y hx hy, idxOf x y hx hy < n * n :=
    fun x y hx hy => (Classical.choose_spec (hex x hx y hy)).1
  have hidx_pos : ∀ x y hx hy, pos n (w.take (idxOf x y hx hy)) = (x, y) :=
    fun x y hx hy => (Classical.choose_spec (hex x hx y hy)).2
  let out : (x : ℕ) → (y : ℕ) → x < n → y < n → Bool :=
    fun x y hx hy => w[idxOf x y hx hy]'(by rw [hw]; exact hidx_lt x y hx hy)
  -- Forcing lemma: outgoing steps agree on anti-diagonals.
  have hforce : ∀ x y (hx : x < n) (hy : y < n),
      out ((x + n - 1) % n) y (Nat.mod_lt _ hn0) hy =
        out x ((y + n - 1) % n) hx (Nat.mod_lt _ hn0) := by
    intro x y hx hy
    set t := idxOf x y hx hy
    have ht : t < n * n := hidx_lt x y hx hy
    set t_prev := (t + n * n - 1) % (n * n)
    have ht_prev : t_prev < n * n := Nat.mod_lt _ hnn0
    have hsucc_prev : (t_prev + 1) % (n * n) = t := by
      have h1 : t_prev + 1 ≡ t + n * n [MOD n * n] := by
        have hle : 1 ≤ t + n * n := by omega
        calc
          (t + n * n - 1) % (n * n) + 1 ≡ (t + n * n - 1) + 1 [MOD n * n] :=
            Nat.ModEq.add_right 1 (Nat.mod_modEq _ _)
          _ = t + n * n := by omega
      rw [Nat.ModEq] at h1
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt ht]
    have hstep_prev :
        step n n (pos n (w.take t_prev)) (w[t_prev]'(by rw [hw]; exact ht_prev)) = (x, y) := by
      have hs := pos_step_mod n w (by omega) hret t_prev (by omega)
      simp only [hw] at hs
      rw [hsucc_prev, hidx_pos x y hx hy] at hs
      exact hs.symm
    have hprev_lt1 : (pos n (w.take t_prev)).1 < n := Nat.mod_lt _ hn0
    have hprev_lt2 : (pos n (w.take t_prev)).2 < n := Nat.mod_lt _ hn0
    have hmod_pred : ∀ a : ℕ, a < n → ((a + n - 1) % n + 1) % n = a := by
      intro a ha
      have h1 : (a + n - 1) % n + 1 ≡ a + n [MOD n] := by
        calc
          (a + n - 1) % n + 1 ≡ (a + n - 1) + 1 [MOD n] :=
            Nat.ModEq.add_right 1 (Nat.mod_modEq _ _)
          _ = a + n := by omega
      rw [Nat.ModEq] at h1
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
    have hpred_eq : ∀ a b : ℕ, a < n → b < n → (a + 1) % n = b → a = (b + n - 1) % n := by
      intro a b ha hb hab
      have h1 : b + n - 1 = (a + 1) % n + n - 1 := by rw [hab]
      by_cases ha1 : a + 1 < n
      · rw [Nat.mod_eq_of_lt ha1] at hab
        have : b + n - 1 = a + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
      · have ha' : a + 1 = n := by omega
        rw [ha', Nat.mod_self] at hab
        subst hab
        simp only [zero_add]
        rw [Nat.mod_eq_of_lt (by omega : n - 1 < n)]
        omega
    cases hwb : w[t_prev]'(by rw [hw]; exact ht_prev) with
    | true =>
      simp only [hwb, step, ite_true, Prod.mk.injEq] at hstep_prev
      have hp1 : (pos n (w.take t_prev)).1 = (x + n - 1) % n :=
        hpred_eq _ _ hprev_lt1 hx hstep_prev.1
      have hp2 : (pos n (w.take t_prev)).2 = y := hstep_prev.2
      have hpos_eq : pos n (w.take t_prev) = ((x + n - 1) % n, y) := Prod.ext hp1 hp2
      have hidx_eq : idxOf ((x + n - 1) % n) y (Nat.mod_lt _ hn0) hy = t_prev :=
        huniq _ _ (hidx_lt _ _ (Nat.mod_lt _ hn0) hy) ht_prev
          (by rw [hidx_pos ((x + n - 1) % n) y (Nat.mod_lt _ hn0) hy, hpos_eq])
      have hout1 : out ((x + n - 1) % n) y (Nat.mod_lt _ hn0) hy = true := by
        simp only [out, hidx_eq, hwb]
      rw [hout1]
      symm
      cases hout2 : out x ((y + n - 1) % n) hx (Nat.mod_lt _ hn0) with
      | true => rfl
      | false =>
        set t2 := idxOf x ((y + n - 1) % n) hx (Nat.mod_lt _ hn0)
        have ht2 : t2 < n * n := hidx_lt x ((y + n - 1) % n) hx (Nat.mod_lt _ hn0)
        have hstep2 : pos n (w.take ((t2 + 1) % (n * n))) = (x, y) := by
          have hs := pos_step_mod n w (by omega) hret t2 (by omega)
          simp only [hw] at hs
          rw [hs, hidx_pos x ((y + n - 1) % n) hx (Nat.mod_lt _ hn0)]
          simp only [out] at hout2
          rw [hout2]
          simp [step, hmod_pred y hy]
        have hsucc2 : (t2 + 1) % (n * n) = t :=
          huniq _ _ (Nat.mod_lt _ hnn0) ht (by rw [hstep2, hidx_pos x y hx hy])
        have ht2_eq : t2 = t_prev := by
          have hmod_cancel : ∀ a b : ℕ, a < n * n → b < n * n →
              (a + 1) % (n * n) = (b + 1) % (n * n) → a = b := by
            intro a b ha hb h
            by_cases ha1 : a + 1 < n * n <;> by_cases hb1 : b + 1 < n * n
            · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at h; omega
            · rw [Nat.mod_eq_of_lt ha1, show b + 1 = n * n by omega, Nat.mod_self] at h; omega
            · rw [show a + 1 = n * n by omega, Nat.mod_self, Nat.mod_eq_of_lt hb1] at h; omega
            · omega
          exact hmod_cancel t2 t_prev ht2 ht_prev (hsucc2.trans hsucc_prev.symm)
        have hcontra : (x, (y + n - 1) % n) = ((x + n - 1) % n, y) := by
          rw [← hidx_pos x ((y + n - 1) % n) hx (Nat.mod_lt _ hn0)]
          change pos n (w.take t2) = ((x + n - 1) % n, y)
          rw [ht2_eq, hpos_eq]
        have hx_eq : x = (x + n - 1) % n := congrArg Prod.fst hcontra
        have hstep_x := hmod_pred x hx
        rw [← hx_eq] at hstep_x
        by_cases hx1 : x + 1 < n
        · rw [Nat.mod_eq_of_lt hx1] at hstep_x; omega
        · rw [show x + 1 = n by omega, Nat.mod_self] at hstep_x; omega
    | false =>
      simp only [hwb, step, Bool.false_eq_true, ite_false, Prod.mk.injEq] at hstep_prev
      have hp1 : (pos n (w.take t_prev)).1 = x := hstep_prev.1
      have hp2 : (pos n (w.take t_prev)).2 = (y + n - 1) % n :=
        hpred_eq _ _ hprev_lt2 hy hstep_prev.2
      have hpos_eq : pos n (w.take t_prev) = (x, (y + n - 1) % n) := Prod.ext hp1 hp2
      have hidx_eq : idxOf x ((y + n - 1) % n) hx (Nat.mod_lt _ hn0) = t_prev :=
        huniq _ _ (hidx_lt _ _ hx (Nat.mod_lt _ hn0)) ht_prev
          (by rw [hidx_pos x ((y + n - 1) % n) hx (Nat.mod_lt _ hn0), hpos_eq])
      have hout2 : out x ((y + n - 1) % n) hx (Nat.mod_lt _ hn0) = false := by
        simp only [out, hidx_eq, hwb]
      rw [hout2]
      cases hout1 : out ((x + n - 1) % n) y (Nat.mod_lt _ hn0) hy with
      | false => rfl
      | true =>
        set t2 := idxOf ((x + n - 1) % n) y (Nat.mod_lt _ hn0) hy
        have ht2 : t2 < n * n := hidx_lt ((x + n - 1) % n) y (Nat.mod_lt _ hn0) hy
        have hstep2 : pos n (w.take ((t2 + 1) % (n * n))) = (x, y) := by
          have hs := pos_step_mod n w (by omega) hret t2 (by omega)
          simp only [hw] at hs
          rw [hs, hidx_pos ((x + n - 1) % n) y (Nat.mod_lt _ hn0) hy]
          simp only [out] at hout1
          rw [hout1]
          simp [step, hmod_pred x hx]
        have hsucc2 : (t2 + 1) % (n * n) = t :=
          huniq _ _ (Nat.mod_lt _ hnn0) ht (by rw [hstep2, hidx_pos x y hx hy])
        have ht2_eq : t2 = t_prev := by
          have hmod_cancel : ∀ a b : ℕ, a < n * n → b < n * n →
              (a + 1) % (n * n) = (b + 1) % (n * n) → a = b := by
            intro a b ha hb h
            by_cases ha1 : a + 1 < n * n <;> by_cases hb1 : b + 1 < n * n
            · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at h; omega
            · rw [Nat.mod_eq_of_lt ha1, show b + 1 = n * n by omega, Nat.mod_self] at h; omega
            · rw [show a + 1 = n * n by omega, Nat.mod_self, Nat.mod_eq_of_lt hb1] at h; omega
            · omega
          exact hmod_cancel t2 t_prev ht2 ht_prev (hsucc2.trans hsucc_prev.symm)
        have hcontra : ((x + n - 1) % n, y) = (x, (y + n - 1) % n) := by
          rw [← hidx_pos ((x + n - 1) % n) y (Nat.mod_lt _ hn0) hy]
          change pos n (w.take t2) = (x, (y + n - 1) % n)
          rw [ht2_eq, hpos_eq]
        have hy_eq : y = (y + n - 1) % n := congrArg Prod.snd hcontra
        have hstep_y := hmod_pred y hy
        rw [← hy_eq] at hstep_y
        by_cases hy1 : y + 1 < n
        · rw [Nat.mod_eq_of_lt hy1] at hstep_y; omega
        · rw [show y + 1 = n by omega, Nat.mod_self] at hstep_y; omega
  -- Outgoing step depends only on (x + y) % n.
  have hout_congr : ∀ {x₁ x₂ y₁ y₂} {hx₁ : x₁ < n} {hy₁ : y₁ < n} {hx₂ : x₂ < n} {hy₂ : y₂ < n},
      x₁ = x₂ → y₁ = y₂ → out x₁ y₁ hx₁ hy₁ = out x₂ y₂ hx₂ hy₂ := by
    rintro _ _ _ _ _ _ _ _ rfl rfl; rfl
  have hout_diag : ∀ y (hy : y < n), ∀ x (hx : x < n),
      out x y hx hy = out ((x + y) % n) 0 (Nat.mod_lt _ hn0) hn0 := by
    intro y
    induction y with
    | zero =>
      intro hy x hx
      exact @hout_congr x ((x + 0) % n) 0 0 hx hy (Nat.mod_lt _ hn0) hn0
        (by simp [Nat.mod_eq_of_lt hx]) rfl
    | succ y ih =>
      intro hy x hx
      have hf := hforce ((x + 1) % n) (y + 1) (Nat.mod_lt _ hn0) hy
      have hx' : ((x + 1) % n + n - 1) % n = x := by
        by_cases hx1 : x + 1 < n
        · rw [Nat.mod_eq_of_lt hx1, show x + 1 + n - 1 = x + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hx]
        · rw [show x + 1 = n by omega, Nat.mod_self, zero_add,
            Nat.mod_eq_of_lt (by omega : n - 1 < n)]
          omega
      have hy' : (y + 1 + n - 1) % n = y := by
        rw [show y + 1 + n - 1 = y + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : y < n)]
      have hstep : out x (y + 1) hx hy = out ((x + 1) % n) y (Nat.mod_lt _ hn0) (by omega) := by
        have h1 : out (((x + 1) % n + n - 1) % n) (y + 1) (Nat.mod_lt _ hn0) hy =
            out x (y + 1) hx hy :=
          @hout_congr _ _ _ _ (Nat.mod_lt _ hn0) hy hx hy hx' rfl
        have h2 : out ((x + 1) % n) ((y + 1 + n - 1) % n) (Nat.mod_lt _ hn0) (Nat.mod_lt _ hn0) =
            out ((x + 1) % n) y (Nat.mod_lt _ hn0) (by omega) :=
          @hout_congr _ _ _ _ (Nat.mod_lt _ hn0) (Nat.mod_lt _ hn0) (Nat.mod_lt _ hn0) (by omega) rfl hy'
        exact h1.symm.trans (hf.trans h2)
      rw [hstep, ih (by omega) ((x + 1) % n) (Nat.mod_lt _ hn0)]
      have hsum : ((x + 1) % n + y) % n = (x + (y + 1)) % n := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        congr 1
        omega
      exact @hout_congr _ _ _ _ (Nat.mod_lt _ hn0) hn0 (Nat.mod_lt _ hn0) hn0 hsum rfl
  -- Conclude w[t] = w[t % n] for all t < n * n.
  have hw_eq_out : ∀ t (ht : t < n * n),
      w[t]'(by rw [hw]; exact ht) = out (t % n) 0 (Nat.mod_lt _ hn0) hn0 := by
    intro t ht
    set p := pos n (w.take t)
    have hp1 : p.1 < n := Nat.mod_lt _ hn0
    have hp2 : p.2 < n := Nat.mod_lt _ hn0
    have hidx_t : idxOf p.1 p.2 hp1 hp2 = t :=
      huniq _ _ (hidx_lt p.1 p.2 hp1 hp2) ht (hidx_pos p.1 p.2 hp1 hp2)
    have h1 : w[t]'(by rw [hw]; exact ht) = out p.1 p.2 hp1 hp2 := by
      simp only [out, hidx_t]
    rw [h1, hout_diag p.2 hp2 p.1 hp1]
    have hsum : (p.1 + p.2) % n = t % n := by
      have h := pos_sum_mod n (w.take t)
      rw [List.length_take, hw, min_eq_left (le_of_lt ht)] at h
      exact h
    exact @hout_congr _ _ _ _ (Nat.mod_lt _ hn0) hn0 (Nat.mod_lt _ hn0) hn0 hsum rfl
  have htake_len : (w.take n).length = n := by
    rw [List.length_take, hw, min_eq_left (by nlinarith)]
  refine List.ext_getElem ?_ ?_
  · rw [hw, rep_length, htake_len]
  · intro t ht1 ht2
    rw [rep_getElem n (w.take n) (by omega) t ht2]
    simp only [htake_len, List.getElem_take]
    have htm : t % n < n * n := lt_of_lt_of_le (Nat.mod_lt t hn0) (by nlinarith)
    rw [hw_eq_out t (by omega), hw_eq_out (t % n) htm]
    exact @hout_congr _ _ _ _ (Nat.mod_lt _ hn0) hn0 (Nat.mod_lt _ hn0) hn0 (Nat.mod_mod t n).symm rfl

lemma words_countP_count_true (n k : ℕ) :
    (words n).countP (fun u => decide (u.count true = k)) = n.choose k := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [words]
  | succ n ih =>
    rw [show words (n + 1) = (words n).flatMap (fun w => [true :: w, false :: w]) from rfl,
      TorusMax.count_branches]
    cases k with
    | zero =>
      have h0 : (words n).countP (fun w => decide ((true :: w).count true = 0)) = 0 := by
        rw [List.countP_eq_zero]
        intro w _
        simp
      rw [h0, zero_add]
      simpa using ih 0
    | succ k =>
      have h1 : (words n).countP (fun w => decide ((true :: w).count true = k + 1)) = n.choose k := by
        simpa [List.count_cons] using ih k
      have h2 : (words n).countP (fun w => decide ((false :: w).count true = k + 1)) =
          n.choose (k + 1) := by
        simpa [List.count_cons] using ih (k + 1)
      rw [h1, h2, Nat.choose_succ_succ]

lemma countP_coprime_eq_sum (n : ℕ) (l : List (List Bool))
    (hl : ∀ u ∈ l, u.count true ≤ n) :
    l.countP (fun u => decide (Nat.Coprime (u.count true) n)) =
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k => Nat.Coprime k n),
        l.countP (fun u => decide (u.count true = k)) := by
  induction l with
  | nil => simp
  | cons u l ih =>
    simp only [List.countP_cons, Finset.sum_add_distrib]
    rw [ih (fun v hv => hl v (List.mem_cons_of_mem u hv))]
    congr 1
    have hu : u.count true ≤ n := hl u (List.mem_cons_self ..)
    by_cases hcop : Nat.Coprime (u.count true) n
    · simp only [decide_eq_true hcop, ite_true]
      have hmem : u.count true ∈ (Finset.range (n + 1)).filter (fun k => Nat.Coprime k n) := by
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, hcop⟩
      rw [Finset.sum_eq_single (u.count true)]
      · simp
      · intro k _ hne
        simp [Ne.symm hne]
      · intro h; exact absurd hmem h
    · simp only [decide_eq_false hcop, Bool.false_eq_true, ite_false]
      symm
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Finset.mem_filter] at hk
      have hne : u.count true ≠ k := by
        intro h; rw [h] at hcop; exact hcop hk.2
      simp [hne]

lemma count_loops_diag (n : ℕ) (hn : 2 ≤ n) :
    (words (n * n)).countP (fun w => decide (IsLoop n n w)) = A056188 n := by
  set L1 := ((words n).filter (fun u => decide (Nat.Coprime (u.count true) n))).map (rep n)
  set L2 := (words (n * n)).filter (fun w => decide (IsLoop n n w))
  have hnodup1 : L1.Nodup := by
    refine List.Nodup.map_on ?_ ((words_nodup n).filter _)
    intro u₁ hu₁ u₂ hu₂ heq
    rw [List.mem_filter] at hu₁ hu₂
    have hl1 : u₁.length = n := TorusMax.words_len hu₁.1
    have hl2 : u₂.length = n := TorusMax.words_len hu₂.1
    have h1 := rep_take_block n (by omega) u₁
    have h2 := rep_take_block n (by omega) u₂
    rw [hl1] at h1
    rw [hl2] at h2
    rw [← h1, heq, h2]
  have hnodup2 : L2.Nodup := (words_nodup (n * n)).filter _
  have hmem : ∀ w, w ∈ L1 ↔ w ∈ L2 := by
    intro w
    constructor
    · intro hw
      rw [List.mem_map] at hw
      obtain ⟨u, hu, rfl⟩ := hw
      rw [List.mem_filter] at hu ⊢
      have hulen : u.length = n := TorusMax.words_len hu.1
      have hcop : Nat.Coprime (u.count true) n := of_decide_eq_true hu.2
      exact ⟨mem_words_iff.mpr (by rw [rep_length, hulen]),
        decide_eq_true ((isLoop_rep_iff n hn u hulen).mpr hcop)⟩
    · intro hw
      rw [List.mem_filter] at hw
      have hwlen : w.length = n * n := TorusMax.words_len hw.1
      have hloop : IsLoop n n w := of_decide_eq_true hw.2
      have hper : w = rep n (w.take n) := isLoop_periodic n hn w hwlen hloop
      have hulen : (w.take n).length = n := by
        rw [List.length_take, hwlen, min_eq_left (by nlinarith)]
      have hcop : Nat.Coprime ((w.take n).count true) n :=
        (isLoop_rep_iff n hn (w.take n) hulen).mp (hper ▸ hloop)
      rw [List.mem_map]
      refine ⟨w.take n, ?_, hper.symm⟩
      rw [List.mem_filter]
      exact ⟨mem_words_iff.mpr hulen, decide_eq_true hcop⟩
  have hlen_eq : L1.length = L2.length :=
    ((List.perm_ext_iff_of_nodup hnodup1 hnodup2).mpr hmem).length_eq
  rw [List.countP_eq_length_filter]
  change L2.length = A056188 n
  rw [← hlen_eq, List.length_map, ← List.countP_eq_length_filter]
  rw [countP_coprime_eq_sum n (words n) (fun u hu => by
    have := TorusMax.words_len hu
    have := count_true_add_false u
    omega)]
  have hfilt :
      (Finset.range (n + 1)).filter (fun k => Nat.Coprime k n) =
        (Finset.range n).filter (fun k => Nat.Coprime k n) := by
    rw [Finset.range_add_one, Finset.filter_insert, if_neg (by
      rw [Nat.coprime_self]; omega)]
  rw [hfilt]
  unfold A056188
  refine Finset.sum_congr rfl fun k _ => ?_
  exact words_countP_count_true n k

theorem diag_result (n : ℕ) (hn : 2 ≤ n) : T n n = A056188 n := by
  have hpos : 0 < A056188 n := by
    unfold A056188
    have hmem : 1 ∈ (Finset.range n).filter (fun k => Nat.Coprime k n) := by
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, Nat.coprime_one_left n⟩
    have hle := Finset.single_le_sum (f := fun k => n.choose k) (fun _ _ => Nat.zero_le _) hmem
    rw [Nat.choose_one_right] at hle
    omega
  have hc : (loops n n).countP (fun w => decide (w.length = n * n)) = A056188 n := by
    rw [TorusMax.countLen n n (n * n) (le_refl _), count_loops_diag n hn]
  rw [TorusMax.T_eq n n (n * n) (TorusMax.loops_len n n) (by omega), hc]

end TorusDiag

theorem OMA.solution : type_of% @OMA.S_oeis_a324605_c2.main :=
  ⟨TorusMax.result.1, TorusMax.result.2, TorusDiag.diag_result⟩
