import OMAStatements.S_oeis_a371113_c2
import Mathlib

/-!
Disproof of Hasler's Conjecture 3 for A371113: `a (3 * 16170) = 32631` and `a (3 * 16170 + 1) = 32634`.

Plan.
1. `a n` is the least element of the set `S n` of its definition (`a_eq`); hence the first two members of a
   triple are the least value not yet present (`a_free`), and the third member is pinned down by the
   palindromic completions that are not yet present (`a_third`, `a_third_none`).
2. If `P ++ digits m` is a palindrome and `m` has at most `|P|` digits, the reversed digit string of `m` is an
   initial segment of `P` (`compl_mem`): so the completions below `10 ^ J`, `J ≤ |P|`, are among `J + 1`
   explicit numbers.
3. A bounded simulator `step` keeps the least absent value `lo` and a bitmap `B` of the third members `≤ L`
   (`L = 32634`); `step_facts` proves that one step follows the sequence (invariant `Inv`). Third members `> L`
   are never computed: they cannot matter for values `≤ L`. Two cheap digit tests (`fast5`, `fast4`, proved
   sound) skip the candidate search for most triples.
4. The kernel runs 16170 steps (`chk_true`, about 25 s).
5. Two checks of the definition, not used by the disproof: `a_isLeast` (for every `n`, `a n` is the least
   element of the set in its definition, which is never empty) and `data_check` (the first 75 terms of `a` are
   the entry's DATA).
-/

namespace A371113c2

open OMA.S_oeis_a371113_c2

/-! ### The definition, unfolded -/

/-- `Used n v`: the value `v` occurs among `a 0, …, a (n-1)`. -/
def Used (n v : ℕ) : Prop := ∃ i, i < n ∧ a i = v

theorem used_succ (n v : ℕ) : Used (n + 1) v ↔ Used n v ∨ a n = v := by
  constructor
  · rintro ⟨i, hi, he⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
    · exact Or.inl ⟨i, h, he⟩
    · subst h; exact Or.inr he
  · rintro (⟨i, hi, he⟩ | h)
    · exact ⟨i, Nat.lt_succ_of_lt hi, he⟩
    · exact ⟨n, Nat.lt_succ_self n, h⟩

/-- The set whose least element is `a n`. -/
def S (n : ℕ) : Set ℕ := {m : ℕ | (∀ i, i < n → a i ≠ m) ∧
    (n % 3 = 2 → (dec (a (n - 2)) ++ dec (a (n - 1)) ++ dec m).Palindrome)}

theorem a_eq (n : ℕ) : a n = sInf (S n) := by
  rw [a]
  rfl

/-- First and second members of a triple: the least value not yet present. -/
theorem a_free {n x : ℕ} (hn : n % 3 ≠ 2) (hlt : ∀ v, v < x → Used n v) (hx : ¬ Used n x) :
    a n = x := by
  rw [a_eq]
  apply IsLeast.csInf_eq
  constructor
  · show _ ∧ _
    exact ⟨fun i hi he => hx ⟨i, hi, he⟩, fun h => absurd h hn⟩
  · intro m hm
    obtain ⟨h1, _⟩ := hm
    by_contra hlt'
    obtain ⟨i, hi, he⟩ := hlt m (not_le.mp hlt')
    exact h1 i hi he

/-- Third member of a triple, when a least absent completion `c` is known. -/
theorem a_third {n x y c : ℕ} (hn : n % 3 = 2) (hx : a (n - 2) = x) (hy : a (n - 1) = y)
    (hc : ¬ Used n c) (hp : (dec x ++ dec y ++ dec c).Palindrome)
    (hmin : ∀ m, m < c → (dec x ++ dec y ++ dec m).Palindrome → Used n m) : a n = c := by
  rw [a_eq]
  apply IsLeast.csInf_eq
  constructor
  · show _ ∧ _
    refine ⟨fun i hi he => hc ⟨i, hi, he⟩, fun _ => ?_⟩
    rw [hx, hy]; exact hp
  · intro m hm
    obtain ⟨h1, h2⟩ := hm
    by_contra hlt'
    have h3 := h2 hn
    rw [hx, hy] at h3
    obtain ⟨i, hi, he⟩ := hmin m (not_le.mp hlt') h3
    exact h1 i hi he

/-- Third member of a triple, when every completion `≤ L` is already present: the third member is
`> L`, or (only if no completion were available at all, when `sInf ∅ = 0`) a value already present. -/
theorem a_third_none {n x y L : ℕ} (hn : n % 3 = 2) (hx : a (n - 2) = x) (hy : a (n - 1) = y)
    (h0 : Used n 0)
    (hall : ∀ m, m ≤ L → (dec x ++ dec y ++ dec m).Palindrome → Used n m) :
    L < a n ∨ Used n (a n) := by
  rcases Set.eq_empty_or_nonempty (S n) with he | hne
  · right
    rw [a_eq, he, Nat.sInf_empty]; exact h0
  · left
    have hm := Nat.sInf_mem hne
    rw [← a_eq] at hm
    obtain ⟨h1, h2⟩ := hm
    by_contra hle
    have h3 := h2 hn
    rw [hx, hy] at h3
    obtain ⟨i, hi, he⟩ := hall _ (not_lt.mp hle) h3
    exact h1 i hi he

/-! ### The set in the definition is never empty

Not needed for the disproof. It shows that the convention `sInf ∅ = 0` plays no role in the statement: for
every `n`, `a n` is the least element of the set `S n` (`a_isLeast`). -/

theorem dec_lt (n d : ℕ) (hd : d ∈ dec n) : d < 10 := by
  unfold dec at hd
  split_ifs at hd with h
  · rw [List.mem_singleton] at hd; omega
  · exact Nat.digits_lt_base (by norm_num) (List.mem_reverse.mp hd)

/-- The number whose decimal digits are `s + 1` ones followed by the digits `P` in reverse order. -/
def compl (P : List ℕ) (s : ℕ) : ℕ := Nat.ofDigits 10 (P ++ List.replicate s 1 ++ [1])

theorem dec_compl {P : List ℕ} (hlt : ∀ d ∈ P, d < 10) (s : ℕ) :
    dec (compl P s) = List.replicate (s + 1) 1 ++ P.reverse := by
  have hdig : Nat.digits 10 (compl P s) = P ++ List.replicate s 1 ++ [1] := by
    unfold compl
    apply Nat.digits_ofDigits 10 (by norm_num)
    · intro d hd
      simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hd
      rcases hd with (h | h) | h
      · exact hlt d h
      · omega
      · omega
    · intro h; simp
  have h0 : compl P s ≠ 0 := by
    intro h0
    rw [h0] at hdig
    simp at hdig
  unfold dec
  rw [if_neg h0, hdig]
  simp [List.replicate_succ]

theorem compl_injective {P : List ℕ} (hlt : ∀ d ∈ P, d < 10) : Function.Injective (compl P) := by
  intro s t hst
  have h1 := dec_compl hlt s
  rw [hst, dec_compl hlt t] at h1
  have h2 := congrArg List.length h1
  simp at h2
  omega

/-- Some admissible value always exists: only `n` values are present, and for the third member of a triple
the numbers `1…1 reverse(P)` are infinitely many completions. -/
theorem S_nonempty (n : ℕ) : (S n).Nonempty := by
  have key : ∀ m : ℕ → ℕ, Function.Injective m → ∃ s, ∀ i, i < n → a i ≠ m s := by
    intro m hm
    have hcard : ((Finset.range n).image a).card < ((Finset.range (n + 1)).image m).card := by
      rw [Finset.card_image_of_injective _ hm, Finset.card_range]
      exact lt_of_le_of_lt Finset.card_image_le (by rw [Finset.card_range]; exact Nat.lt_succ_self n)
    obtain ⟨e, he1, he2⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp he1
    exact ⟨s, fun i hi he => he2 (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, he⟩)⟩
  by_cases hn : n % 3 = 2
  · have hlt : ∀ d ∈ dec (a (n - 2)) ++ dec (a (n - 1)), d < 10 := by
      intro d hd
      rcases List.mem_append.mp hd with h | h
      · exact dec_lt _ d h
      · exact dec_lt _ d h
    obtain ⟨s, hs⟩ := key _ (compl_injective hlt)
    refine ⟨compl (dec (a (n - 2)) ++ dec (a (n - 1))) s, ?_⟩
    show _ ∧ _
    refine ⟨hs, fun _ => ?_⟩
    rw [dec_compl hlt s, List.Palindrome.iff_reverse_eq]
    simp
  · obtain ⟨s, hs⟩ := key id Function.injective_id
    refine ⟨s, ?_⟩
    show _ ∧ _
    exact ⟨hs, fun h => absurd h hn⟩

/-- For every `n`, `a n` is the least element of the set in its definition. -/
theorem a_isLeast (n : ℕ) : IsLeast (S n) (a n) := by
  rw [a_eq]
  exact ⟨Nat.sInf_mem (S_nonempty n), fun m hm => Nat.sInf_le hm⟩

/-! ### Digits, in a form the kernel can run -/

/-- Little-endian decimal digits with fuel. -/
def dg : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, n => if n < 10 then [n] else n % 10 :: dg f (n / 10)

theorem dg_eq : ∀ (f n : ℕ), 0 < n → n ≤ f → dg f n = Nat.digits 10 n := by
  intro f
  induction f with
  | zero => intro n h1 h2; omega
  | succ f ih =>
    intro n h1 h2
    simp only [dg]
    split_ifs with h
    · rw [Nat.digits_of_lt 10 n (by omega) h]
    · rw [Nat.digits_def' (by norm_num) h1, ih (n / 10) (by omega) (by omega)]

/-- Little-endian decimal digits of `n`; `rd 0 = [0]`. -/
def rd (n : ℕ) : List ℕ := dg (n + 1) n

/-- `dec`, computed with `dg`. -/
def dec' (n : ℕ) : List ℕ := (rd n).reverse

theorem rd_pos {n : ℕ} (h : 0 < n) : rd n = Nat.digits 10 n := dg_eq (n + 1) n h (Nat.le_succ n)

theorem dec_eq (n : ℕ) : dec n = dec' n := by
  unfold dec dec'
  split_ifs with h
  · subst h; rfl
  · rw [rd_pos (Nat.pos_of_ne_zero h)]

/-- Value of a little-endian digit list. -/
def ofD : List ℕ → ℕ
  | [] => 0
  | h :: t => h + 10 * ofD t

theorem ofD_eq (l : List ℕ) : ofD l = Nat.ofDigits 10 l := by
  induction l with
  | nil => rfl
  | cons h t ih => simp [ofD, Nat.ofDigits_cons, ih]

theorem ofD_rd (n : ℕ) : ofD (rd n) = n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; rfl
  · rw [rd_pos h, ofD_eq, Nat.ofDigits_digits]

theorem rd_length {m J : ℕ} (hJ : 1 ≤ J) (hm : m < 10 ^ J) : (rd m).length ≤ J := by
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h; exact hJ
  · rw [rd_pos h]
    by_contra hc
    have h1 := Nat.base_pow_length_digits_le 10 m (by norm_num) (by omega)
    have h2 : 10 ^ (J + 1) ≤ 10 ^ (Nat.digits 10 m).length :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ] at h2
    omega

/-- The numbers read backwards from the initial segments of `P` of length `0, …, J`. -/
def cands (J : ℕ) (P : List ℕ) : List ℕ := (List.range (J + 1)).map (fun j => ofD (P.take j))

/-- A completion `m` of the digit string `P` with at most `J ≤ |P|` digits is the reversal of an initial
segment of `P`. -/
theorem compl_mem {P : List ℕ} {m J : ℕ} (hJ1 : 1 ≤ J) (hJ : J ≤ P.length) (hm : m < 10 ^ J)
    (hp : (P ++ dec' m).reverse = P ++ dec' m) : m ∈ cands J P := by
  unfold dec' at hp
  rw [List.reverse_append, List.reverse_reverse] at hp
  have hlen : (rd m).length ≤ J := rd_length hJ1 hm
  have h1 : List.take (rd m).length (rd m ++ P.reverse) = rd m := by simp
  have h2 : List.take (rd m).length (P ++ (rd m).reverse) = List.take (rd m).length P :=
    List.take_append_of_le_length (by omega)
  rw [hp, h2] at h1
  unfold cands
  rw [List.mem_map]
  exact ⟨(rd m).length, List.mem_range.mpr (by omega), by rw [h1, ofD_rd]⟩

/-! ### The bounded simulator -/

/-- Only values `≤ L` are tracked. -/
def L : ℕ := 32634

/-- First `v' ≥ v` whose bit in `B` is clear (at most `f` steps). -/
def nxt (B : ℕ) : ℕ → ℕ → ℕ
  | 0, v => v
  | f + 1, v => if B.testBit v = true then nxt B f (v + 1) else v

theorem nxt_ge (B : ℕ) : ∀ f v, v ≤ nxt B f v := by
  intro f
  induction f with
  | zero => intro v; simp only [nxt]; exact le_rfl
  | succ f ih =>
    intro v
    simp only [nxt]
    split_ifs
    · exact le_trans (Nat.le_succ v) (ih (v + 1))
    · exact le_rfl

theorem nxt_bits (B : ℕ) : ∀ f v u, v ≤ u → u < nxt B f v → B.testBit u = true := by
  intro f
  induction f with
  | zero => intro v u h1 h2; simp only [nxt] at h2; omega
  | succ f ih =>
    intro v u h1 h2
    simp only [nxt] at h2
    split_ifs at h2 with h
    · rcases Nat.eq_or_lt_of_le h1 with h3 | h3
      · rw [← h3]; exact h
      · exact ih (v + 1) u h3 h2
    · omega

/-- The candidates that are `≤ L`, not yet present (`> y` and bit clear) and really complete the palindrome. -/
def good (B y : ℕ) (P : List ℕ) (J : ℕ) : List ℕ :=
  (cands J P).filter (fun v => decide (v ≤ L ∧ ¬ (v ≤ y ∨ B.testBit v = true) ∧
    (P ++ dec' v).reverse = P ++ dec' v))

theorem mem_good {B y J m : ℕ} {P : List ℕ} : m ∈ good B y P J ↔
    m ∈ cands J P ∧ m ≤ L ∧ ¬ (m ≤ y ∨ B.testBit m = true) ∧
      (P ++ dec' m).reverse = P ++ dec' m := by
  unfold good
  rw [List.mem_filter, decide_eq_true_eq]

/-! ### Two cheap tests that exclude a completion `m` with `y < m ≤ L` -/

theorem rd4 {n : ℕ} (h1 : 1000 ≤ n) (h2 : n < 10000) :
    rd n = [n % 10, n / 10 % 10, n / 10 / 10 % 10, n / 10 / 10 / 10] := by
  rw [rd_pos (by omega), Nat.digits_def' (n := n) (by norm_num) (by omega),
    Nat.digits_def' (n := n / 10) (by norm_num) (by omega),
    Nat.digits_def' (n := n / 10 / 10) (by norm_num) (by omega),
    Nat.digits_of_lt 10 (n / 10 / 10 / 10) (by omega) (by omega)]

theorem rd5 {n : ℕ} (h1 : 10000 ≤ n) (h2 : n < 100000) :
    rd n = [n % 10, n / 10 % 10, n / 10 / 10 % 10, n / 10 / 10 / 10 % 10,
      n / 10 / 10 / 10 / 10] := by
  rw [rd_pos (by omega), Nat.digits_def' (n := n) (by norm_num) (by omega),
    Nat.digits_def' (n := n / 10) (by norm_num) (by omega),
    Nat.digits_def' (n := n / 10 / 10) (by norm_num) (by omega),
    Nat.digits_def' (n := n / 10 / 10 / 10) (by norm_num) (by omega),
    Nat.digits_of_lt 10 (n / 10 / 10 / 10 / 10) (by omega) (by omega)]

/-- `lo` has five digits and the five-digit number `y` is not a palindrome. -/
def fast5 (lo y : ℕ) : Prop :=
  10000 ≤ lo ∧ (y % 10 ≠ y / 10 / 10 / 10 / 10 ∨ y / 10 % 10 ≠ y / 10 / 10 / 10 % 10)

instance (lo y : ℕ) : Decidable (fast5 lo y) := by unfold fast5; infer_instance

/-- `lo` and `y` have four digits; `y = y₃y₂y₁y₀` is not a palindrome (no four-digit completion), and
`y₂ ≠ y₀` or `y₃ ≥ 4` (no five-digit completion `≤ L`, since it would begin with the digit `y₃`). -/
def fast4 (lo y : ℕ) : Prop :=
  1000 ≤ lo ∧ y < 10000 ∧ (y / 10 / 10 % 10 ≠ y % 10 ∨ 4000 ≤ y) ∧
    (y / 10 / 10 / 10 ≠ y % 10 ∨ y / 10 / 10 % 10 ≠ y / 10 % 10)

instance (lo y : ℕ) : Decidable (fast4 lo y) := by unfold fast4; infer_instance

theorem fast5_sound {lo y m : ℕ} (hf : fast5 lo y) (hly : lo < y) (hyL : y ≤ L) (hm : m ≤ L)
    (hym : y < m)
    (hp : (dec' lo ++ dec' y ++ dec' m).reverse = dec' lo ++ dec' y ++ dec' m) : False := by
  obtain ⟨h1, h2⟩ := hf
  have hL : L = 32634 := rfl
  unfold dec' at hp
  rw [rd5 (n := lo) h1 (by omega), rd5 (n := y) (by omega) (by omega),
    rd5 (n := m) (by omega) (by omega)] at hp
  simp at hp
  omega

theorem fast4_sound {lo y m : ℕ} (hf : fast4 lo y) (hly : lo < y) (hm : m ≤ L) (hym : y < m)
    (hp : (dec' lo ++ dec' y ++ dec' m).reverse = dec' lo ++ dec' y ++ dec' m) : False := by
  obtain ⟨h1, h2, h3, h4⟩ := hf
  have hL : L = 32634 := rfl
  unfold dec' at hp
  rw [rd4 (n := lo) h1 (by omega), rd4 (n := y) (by omega) h2] at hp
  rcases Nat.lt_or_ge m 10000 with h5 | h5
  · rw [rd4 (n := m) (by omega) h5] at hp
    simp at hp
    omega
  · rw [rd5 (n := m) h5 (by omega)] at hp
    simp at hp
    omega

/-- New bitmap after the third member of the triple (`none`: the checks failed). -/
def upd (lo B y : ℕ) (P : List ℕ) (J : ℕ) : Option ℕ :=
  if fast5 lo y ∨ fast4 lo y then some B
  else
    match good B y P J with
    | [] => if L < 10 ^ J ∧ 1 ≤ J ∧ J ≤ P.length then some B else none
    | c :: rest =>
      if (∀ v ∈ rest, c ≤ v) ∧ c < 10 ^ J ∧ 1 ≤ J ∧ J ≤ P.length then some (B ||| 2 ^ c) else none

theorem upd_spec {lo B y J : ℕ} {P : List ℕ} {B' : ℕ} (hP : dec' lo ++ dec' y = P) (hly : lo < y)
    (hyL : y ≤ L) (h : upd lo B y P J = some B') :
    (B' = B ∧ ∀ m, m ≤ L → (P ++ dec' m).reverse = P ++ dec' m →
      (m ≤ y ∨ B.testBit m = true)) ∨
    (∃ c, B' = B ||| 2 ^ c ∧ c ∈ good B y P J ∧ (∀ m ∈ good B y P J, c ≤ m) ∧ c < 10 ^ J ∧
      1 ≤ J ∧ J ≤ P.length) := by
  unfold upd at h
  by_cases hf : fast5 lo y ∨ fast4 lo y
  · rw [if_pos hf] at h
    left
    refine ⟨(Option.some.inj h).symm, ?_⟩
    intro m hm hp
    by_contra hcon
    have hym : y < m := not_le.mp (fun h5 => hcon (Or.inl h5))
    rw [← hP] at hp
    rcases hf with hf | hf
    · exact fast5_sound hf hly hyL hm hym hp
    · exact fast4_sound hf hly hm hym hp
  · rw [if_neg hf] at h
    split at h
    · rename_i hg
      by_cases h1 : L < 10 ^ J ∧ 1 ≤ J ∧ J ≤ P.length
      · rw [if_pos h1] at h
        left
        refine ⟨(Option.some.inj h).symm, ?_⟩
        intro m hm hp
        by_contra hcon
        have h4 : m ∈ good B y P J :=
          mem_good.mpr ⟨compl_mem h1.2.1 h1.2.2 (by omega) hp, hm, hcon, hp⟩
        rw [hg] at h4
        simp at h4
      · rw [if_neg h1] at h; cases h
    · rename_i c rest hg
      by_cases h1 : (∀ v ∈ rest, c ≤ v) ∧ c < 10 ^ J ∧ 1 ≤ J ∧ J ≤ P.length
      · rw [if_pos h1] at h
        right
        refine ⟨c, (Option.some.inj h).symm, ?_, ?_, h1.2.1, h1.2.2.1, h1.2.2.2⟩
        · rw [hg]; exact List.mem_cons_self
        · intro m hm
          rw [hg] at hm
          rcases List.mem_cons.mp hm with h2 | h2
          · exact le_of_eq h2.symm
          · exact h1.1 m h2
      · rw [if_neg h1] at h; cases h

/-- Evaluate `v` once (the kernel then works with its value), and continue with `f v`. -/
def force (v : ℕ) (f : ℕ → Option (ℕ × ℕ)) : Option (ℕ × ℕ) :=
  match v with
  | 0 => f 0
  | n + 1 => f (n + 1)

theorem force_eq (v : ℕ) (f : ℕ → Option (ℕ × ℕ)) : force v f = f v := by
  cases v <;> rfl

def step3 (B y B' lo' : ℕ) : Option (ℕ × ℕ) :=
  if B.testBit y = false ∧ y ≤ L ∧ B'.testBit lo' = false ∧ lo' ≤ L then some (lo', B') else none

def step2 (lo B y : ℕ) (P : List ℕ) (J : ℕ) : Option (ℕ × ℕ) :=
  match upd lo B y P J with
  | none => none
  | some B' => force B' (fun B1 => force (nxt B1 8 (y + 1)) (fun lo' => step3 B y B1 lo'))

theorem step2_spec {lo B y J : ℕ} {P : List ℕ} {s' : ℕ × ℕ} (h : step2 lo B y P J = some s') :
    upd lo B y P J = some s'.2 ∧ s'.1 = nxt s'.2 8 (y + 1) ∧ B.testBit y = false ∧ y ≤ L ∧
      s'.2.testBit s'.1 = false ∧ s'.1 ≤ L := by
  unfold step2 at h
  split at h
  · cases h
  · rename_i B' hu
    simp only [force_eq] at h
    unfold step3 at h
    by_cases hc : B.testBit y = false ∧ y ≤ L ∧ B'.testBit (nxt B' 8 (y + 1)) = false ∧
        nxt B' 8 (y + 1) ≤ L
    · rw [if_pos hc] at h
      cases h
      exact ⟨hu, rfl, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2⟩
    · rw [if_neg hc] at h; cases h

/-- One triple: from the least absent value `lo` and the bitmap `B`. -/
def step1 (lo B : ℕ) : Option (ℕ × ℕ) :=
  force (nxt B 8 (lo + 1)) (fun y =>
    step2 lo B y (dec' lo ++ dec' y) (min 5 (dec' lo ++ dec' y).length))

def step (s : ℕ × ℕ) : Option (ℕ × ℕ) := step1 s.1 s.2

def run : ℕ → ℕ × ℕ → Option (ℕ × ℕ)
  | 0, s => some s
  | k + 1, s =>
    match step s with
    | none => none
    | some s' => run k s'

/-! ### The invariant -/

/-- After `k` triples: every value below `lo` is present, `lo` is absent, and for `lo ≤ v ≤ L` the value `v`
is present exactly when its bit is set in `B`. -/
structure Inv (k lo B : ℕ) : Prop where
  low : ∀ v, v < lo → Used (3 * k) v
  bits : ∀ v, lo ≤ v → v ≤ L → (Used (3 * k) v ↔ B.testBit v = true)
  free : B.testBit lo = false
  le : lo ≤ L

theorem first_eq {k lo B : ℕ} (h : Inv k lo B) : a (3 * k) = lo :=
  a_free (by omega) h.low (fun hu => by
    have h1 := (h.bits lo le_rfl h.le).mp hu
    rw [h.free] at h1
    exact Bool.false_ne_true h1)

theorem second_eq {k lo B : ℕ} (h : Inv k lo B) (hx : a (3 * k) = lo) (y : ℕ) (h1 : lo + 1 ≤ y)
    (h2 : ∀ u, lo + 1 ≤ u → u < y → B.testBit u = true) (h3 : B.testBit y = false) (h4 : y ≤ L) :
    a (3 * k + 1) = y := by
  apply a_free (by omega)
  · intro v hv
    rw [used_succ, hx]
    rcases Nat.lt_or_ge v lo with h5 | h5
    · exact Or.inl (h.low v h5)
    · rcases Nat.eq_or_lt_of_le h5 with h6 | h6
      · exact Or.inr h6
      · exact Or.inl ((h.bits v h5 (by omega)).mpr (h2 v h6 hv))
  · rw [used_succ, hx]
    rintro (h5 | h5)
    · have h6 := (h.bits y (by omega) h4).mp h5
      rw [h3] at h6
      exact Bool.false_ne_true h6
    · omega

/-- One step of the simulator follows the sequence: the invariant is kept, the first two members of the triple
are `lo` and the next absent value, and the bitmap changes only by the bit of the third member. -/
theorem step_facts {k lo B lo' B' : ℕ} (h : Inv k lo B) (hs : step1 lo B = some (lo', B')) :
    Inv (k + 1) lo' B' ∧ a (3 * k) = lo ∧ a (3 * k + 1) = nxt B 8 (lo + 1) ∧
      (B' = B ∨ B' = B ||| 2 ^ a (3 * k + 2)) := by
  unfold step1 at hs
  simp only [force_eq] at hs
  generalize hyd : nxt B 8 (lo + 1) = y at hs
  generalize hPd : dec' lo ++ dec' y = P at hs
  generalize min 5 P.length = J at hs
  obtain ⟨hu, hlo', hy0, hyL, hl0, hlL⟩ := step2_spec hs
  change upd lo B y P J = some B' at hu
  change lo' = nxt B' 8 (y + 1) at hlo'
  change B'.testBit lo' = false at hl0
  change lo' ≤ L at hlL
  have hge : lo + 1 ≤ y := by rw [← hyd]; exact nxt_ge B 8 (lo + 1)
  have hbits : ∀ u, lo + 1 ≤ u → u < y → B.testBit u = true := by
    intro u h1 h2; rw [← hyd] at h2; exact nxt_bits B 8 (lo + 1) u h1 h2
  have hge' : y + 1 ≤ lo' := by rw [hlo']; exact nxt_ge B' 8 (y + 1)
  have hbits' : ∀ u, y + 1 ≤ u → u < lo' → B'.testBit u = true := by
    intro u h1 h2; rw [hlo'] at h2; exact nxt_bits B' 8 (y + 1) u h1 h2
  -- the first two members of the triple
  have hx : a (3 * k) = lo := first_eq h
  have hy : a (3 * k + 1) = y := second_eq h hx y hge hbits hy0 hyL
  have hU2 : ∀ v, Used (3 * k + 2) v ↔ Used (3 * k) v ∨ lo = v ∨ y = v := by
    intro v
    rw [show 3 * k + 2 = 3 * k + 1 + 1 from rfl, used_succ, used_succ, hx, hy, or_assoc]
  have hlow2 : ∀ v, v ≤ y → Used (3 * k + 2) v := by
    intro v hv
    rw [hU2]
    rcases Nat.lt_or_ge v lo with h1 | h1
    · exact Or.inl (h.low v h1)
    · rcases Nat.eq_or_lt_of_le h1 with h2 | h2
      · exact Or.inr (Or.inl h2)
      · rcases Nat.eq_or_lt_of_le hv with h3 | h3
        · exact Or.inr (Or.inr h3.symm)
        · exact Or.inl ((h.bits v h1 (by omega)).mpr (hbits v h2 h3))
  have hhigh2 : ∀ v, y < v → v ≤ L → (Used (3 * k + 2) v ↔ B.testBit v = true) := by
    intro v h1 h2
    rw [hU2, h.bits v (by omega) h2]
    constructor
    · rintro (h3 | h3 | h3)
      · exact h3
      · omega
      · omega
    · exact Or.inl
  have hU : ∀ v, v ≤ L → (Used (3 * k + 2) v ↔ (v ≤ y ∨ B.testBit v = true)) := by
    intro v hv
    constructor
    · intro h1
      by_cases h2 : v ≤ y
      · exact Or.inl h2
      · exact Or.inr ((hhigh2 v (by omega) hv).mp h1)
    · rintro (h1 | h1)
      · exact hlow2 v h1
      · by_cases h2 : v ≤ y
        · exact hlow2 v h2
        · exact (hhigh2 v (by omega) hv).mpr h1
  -- the third member
  have hP : ∀ m, (dec lo ++ dec y ++ dec m).Palindrome ↔
      (P ++ dec' m).reverse = P ++ dec' m := by
    intro m
    rw [List.Palindrome.iff_reverse_eq, dec_eq lo, dec_eq y, dec_eq m, hPd]
  have hn : (3 * k + 2) % 3 = 2 := by omega
  have hx' : a (3 * k + 2 - 2) = lo := by
    rw [show 3 * k + 2 - 2 = 3 * k by omega]; exact hx
  have hy' : a (3 * k + 2 - 1) = y := by
    rw [show 3 * k + 2 - 1 = 3 * k + 1 by omega]; exact hy
  have hU3 : ∀ v, Used (3 * (k + 1)) v ↔ Used (3 * k + 2) v ∨ a (3 * k + 2) = v := by
    intro v
    rw [show 3 * (k + 1) = 3 * k + 2 + 1 by ring, used_succ]
  rcases upd_spec hPd (by omega) hyL hu with ⟨hB, hno⟩ | ⟨c, hB, hcg, hcmin, hcJ, hJ1, hJP⟩
  · -- no absent completion `≤ L`: the bitmap is unchanged
    subst hB
    have h3 := a_third_none (L := L) hn hx' hy' (hlow2 0 (Nat.zero_le y))
      (fun m hm hp => (hU m hm).mpr (hno m hm ((hP m).mp hp)))
    refine ⟨⟨?_, ?_, hl0, hlL⟩, hx, hy, Or.inl rfl⟩
    · intro v hv
      rw [hU3]
      left
      by_cases h1 : v ≤ y
      · exact hlow2 v h1
      · exact (hhigh2 v (by omega) (by omega)).mpr (hbits' v (by omega) hv)
    · intro v hv1 hv2
      rw [hU3]
      constructor
      · rintro (h1 | h1)
        · exact (hhigh2 v (by omega) hv2).mp h1
        · rcases h3 with h4 | h4
          · omega
          · rw [h1] at h4; exact (hhigh2 v (by omega) hv2).mp h4
      · intro h1; exact Or.inl ((hhigh2 v (by omega) hv2).mpr h1)
  · -- the least absent completion is `c ≤ L`: its bit is set
    obtain ⟨hc1, hc2, hc3, hc4⟩ := mem_good.mp hcg
    have hcand : ∀ m, m < 10 ^ J → (dec lo ++ dec y ++ dec m).Palindrome →
        ¬ Used (3 * k + 2) m → m ≤ L → m ∈ good B y P J := by
      intro m h1 h2 h3 h4
      rw [mem_good]
      refine ⟨compl_mem hJ1 hJP h1 ((hP m).mp h2), h4, ?_, (hP m).mp h2⟩
      intro h5; exact h3 ((hU m h4).mpr h5)
    have hcu : ¬ Used (3 * k + 2) c := fun h5 => hc3 ((hU c hc2).mp h5)
    have hz : a (3 * k + 2) = c := a_third hn hx' hy' hcu ((hP c).mpr hc4) (by
      intro m hm hp
      by_contra hnu
      have h6 := hcmin m (hcand m (by omega) hp hnu (by omega))
      omega)
    have htb : ∀ v, B'.testBit v = true ↔ (B.testBit v = true ∨ c = v) := by
      intro v; rw [hB]; simp [Nat.testBit_or, Nat.testBit_two_pow]
    refine ⟨⟨?_, ?_, hl0, hlL⟩, hx, hy, Or.inr (by rw [hz]; exact hB)⟩
    · intro v hv
      rw [hU3, hz]
      by_cases h1 : v ≤ y
      · exact Or.inl (hlow2 v h1)
      · rcases (htb v).mp (hbits' v (by omega) hv) with h2 | h2
        · exact Or.inl ((hhigh2 v (by omega) (by omega)).mpr h2)
        · exact Or.inr h2
    · intro v hv1 hv2
      rw [hU3, hz, htb, hhigh2 v (by omega) hv2]

theorem inv_step {k lo B lo' B' : ℕ} (h : Inv k lo B) (hs : step1 lo B = some (lo', B')) :
    Inv (k + 1) lo' B' := (step_facts h hs).1

theorem inv_zero : Inv 0 0 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v hv; omega
  · intro v _ _
    constructor
    · rintro ⟨i, hi, _⟩; omega
    · intro h; simp at h
  · simp
  · exact Nat.zero_le _

theorem inv_run : ∀ (k k0 lo B lo' B' : ℕ), Inv k0 lo B → run k (lo, B) = some (lo', B') →
    Inv (k0 + k) lo' B' := by
  intro k
  induction k with
  | zero =>
    intro k0 lo B lo' B' h hr
    simp only [run, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨h1, h2⟩ := hr
    subst h1; subst h2
    exact h
  | succ k ih =>
    intro k0 lo B lo' B' h hr
    simp only [run] at hr
    split at hr
    · cases hr
    · rename_i s1 hs
      obtain ⟨lo1, B1⟩ := s1
      have h1 : Inv (k0 + 1) lo1 B1 := inv_step h hs
      have h2 := ih (k0 + 1) lo1 B1 lo' B' h1 hr
      rw [show k0 + (k + 1) = k0 + 1 + k by omega]
      exact h2

/-! ### Sanity check: the definition reproduces the entry's DATA

Not needed for the disproof. It shows that `a` of the statement is the sequence of the entry: its first 75 terms
are the 75 terms of the DATA section. -/

/-- `Matches k d`: the triples `(a (3k), a (3k+1), a (3k+2))`, `(a (3k+3), …)`, … are the triples of `d`. -/
def Matches : ℕ → List (ℕ × ℕ × ℕ) → Prop
  | _, [] => True
  | k, (x, y, c) :: d => a (3 * k) = x ∧ a (3 * k + 1) = y ∧ a (3 * k + 2) = c ∧ Matches (k + 1) d

/-- The simulator, from `(lo, B)`, produces the triples of `d`: first member `lo`, second member the next
absent value, third member the value whose bit is set by the step. -/
def agrees : ℕ → ℕ → List (ℕ × ℕ × ℕ) → Bool
  | _, _, [] => true
  | lo, B, (x, y, c) :: d =>
    match step1 lo B with
    | none => false
    | some (lo', B') =>
      decide (lo = x) && decide (nxt B 8 (lo + 1) = y) && !B.testBit c && B'.testBit c &&
        agrees lo' B' d

theorem agrees_sound : ∀ (d : List (ℕ × ℕ × ℕ)) (k lo B : ℕ), Inv k lo B →
    agrees lo B d = true → Matches k d := by
  intro d
  induction d with
  | nil => intro k lo B _ _; simp only [Matches]
  | cons t d ih =>
    intro k lo B h hag
    obtain ⟨x, y, c⟩ := t
    simp only [agrees] at hag
    split at hag
    · cases hag
    · rename_i lo1 B1 hs
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hag
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hag
      obtain ⟨hinv, hx, hy, hB⟩ := step_facts h hs
      simp only [Matches]
      refine ⟨?_, ?_, ?_, ih (k + 1) lo1 B1 hinv h5⟩
      · rw [hx]; exact h1
      · rw [hy]; exact h2
      · rcases hB with hB | hB
        · rw [hB, h3] at h4; cases h4
        · rw [hB] at h4
          simp [Nat.testBit_or, Nat.testBit_two_pow, h3] at h4
          exact h4

/-- The 75 terms of the entry's DATA section, as 25 triples. -/
def dataTriples : List (ℕ × ℕ × ℕ) :=
  [(0, 1, 10), (2, 3, 32), (4, 5, 54), (6, 7, 76), (8, 9, 98), (11, 12, 111), (13, 14, 131),
   (15, 16, 151), (17, 18, 171), (19, 20, 291), (21, 22, 212), (23, 24, 232), (25, 26, 252), (27, 28, 272),
   (29, 30, 392), (31, 33, 313), (34, 35, 343), (36, 37, 363), (38, 39, 383), (40, 41, 404), (42, 43, 424),
   (44, 45, 444), (46, 47, 464), (48, 49, 484), (50, 51, 505)]

theorem agrees_data : agrees 0 0 dataTriples = true := by decide +kernel

/-- `a 0, …, a 74` are the 75 terms of the entry's DATA section. -/
theorem data_check : Matches 0 dataTriples :=
  agrees_sound dataTriples 0 0 0 inv_zero agrees_data

/-! ### The computation -/

/-- After `K` triples the least absent value is `x`, and `x+1`, `x+2` are present while `x+3` is not. -/
def chk (K x : ℕ) : Bool :=
  match run K (0, 0) with
  | some (lo, B) => decide (lo = x) && B.testBit (x + 1) && B.testBit (x + 2) && !B.testBit (x + 3)
  | none => false

theorem chk_spec {K x : ℕ} (h : chk K x = true) : ∃ B, run K (0, 0) = some (x, B) ∧
    B.testBit (x + 1) = true ∧ B.testBit (x + 2) = true ∧ B.testBit (x + 3) = false := by
  unfold chk at h
  split at h
  · rename_i lo B hs
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    subst h1
    exact ⟨B, hs, h2, h3, h4⟩
  · cases h

theorem chk_true : chk 16170 32631 = true := by decide +kernel

theorem values : a (3 * 16170) = 32631 ∧ a (3 * 16170 + 1) = 32634 := by
  obtain ⟨B, hrun, b1, b2, b3⟩ := chk_spec chk_true
  have hinv : Inv (0 + 16170) 32631 B := inv_run 16170 0 0 0 32631 B inv_zero hrun
  have hx : a (3 * 16170) = 32631 := first_eq hinv
  refine ⟨hx, ?_⟩
  refine second_eq hinv hx 32634 (by norm_num) ?_ b3 (Nat.le_refl 32634)
  intro u h1 h2
  rcases (by omega : u = 32631 + 1 ∨ u = 32631 + 2) with h3 | h3
  · rw [h3]; exact b1
  · rw [h3]; exact b2

end A371113c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a371113_c2.main) := by
  intro h
  obtain ⟨hx, hy⟩ := A371113c2.values
  rcases h 16170 with h1 | h1
  · rw [hx, hy] at h1; omega
  · rw [hx, hy] at h1; omega
