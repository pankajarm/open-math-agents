import OMAStatements.S_oeis_a394576_c2

/-!
Proof of `OMA.S_oeis_a394576_c2.main`.

Credits: @pankajarm; extending @SudharsanAnimations / Sudharsan Rajendiran (parent statement
`statements/oeis-a394576.lean`), @xor2k (first proof, PR 58410), and @coulterj (shortened
proof on `main`, `proofs/oeis-a394576.lean`, PR 148418).

Proof overview:
1. Reuse the parent's block-by-block `Fits` / `Stage` induction (`fits_block`) to prove
   Conjecture 1 (`a n ≤ (4 * n - 1) / 3`) and simultaneously extract the exact block-of-3
   recurrence for the deficit `d n := (4 * n - 1) / 3 - a n`:
     for every `b ≥ 1`, letting `σ = d b + d (b + 1) + d (b + 2)`:
       `d (3 * b + 1) = if σ = 2 then 0 else 1`,
       `d (3 * b + 2) = if σ = 0 then 1 else 0`,
       `d (3 * b + 3) = 0`.
2. Prove by induction on `k ≥ 1` the exact 4-zone closed form of `d n` across every stable
   block `[S k, E k]` (`d = 0`), left flank `[E k + 1, 3 * S k]` (`1, 0, 0`), core
   `[3 * S k + 1, 3 * E k - 3]` (`1, 1, 0`), and right flank `[3 * E k - 2, S (k + 1) - 1]`
   (`1, 0, 0`). Conjecture 2 (all block/gap lengths, exact equality on stable blocks, strict
   maximality at both endpoints, and no run of 3 equalities inside any gap) follows directly.
-/

namespace OMA.S_oeis_a394576_c2_Proof

open OMA.S_oeis_a394576_c2

/-! ### Section 1: Parent `Fits` / `Stage` block induction and Conjecture 1 -/

private def Fits (k : ℕ) (l : List ℕ) : Prop :=
  l.length = k + 1 ∧ ∀ i ≤ k,
    (4 * (k - i) + 1) / 3 ≤ l.getD i 0 ∧
      l.getD i 0 ≤ (4 * (k - i) + 3) / 3

private theorem fits_cons {k x : ℕ} {l : List ℕ} (h : Fits k l)
    (hx : (4 * (k + 1) + 1) / 3 ≤ x) (hx' : x ≤ (4 * (k + 1) + 3) / 3) :
    Fits (k + 1) (x :: l) := by
  obtain ⟨hlen, h⟩ := h
  refine ⟨by simp [hlen], ?_⟩
  intro i hi
  cases i with
  | zero => simpa using And.intro hx hx'
  | succ i => simpa using h i (by omega)

private def triple (l : List ℕ) (i : ℕ) : ℕ :=
  l.getD i 0 + l.getD (i + 1) 0 + l.getD (i + 2) 0

private theorem mem_triples {l : List ℕ} {t : ℕ} :
    t ∈ triples l ↔ ∃ i < l.length - 2, triple l i = t := by
  simp [triples, triple]

private theorem triple_bounds {k : ℕ} {l : List ℕ} (h : Fits k l)
    {i : ℕ} (hi : i < l.length - 2) :
    4 * (k - i - 1) ≤ triple l i ∧ triple l i ≤ 4 * (k - i - 1) + 2 := by
  obtain ⟨hlen, h⟩ := h
  have h₀ := h i (by omega)
  have h₁ := h (i + 1) (by omega)
  have h₂ := h (i + 2) (by omega)
  unfold triple
  have hm := Nat.mod_lt (k - (i + 2)) (by decide : 0 < 3)
  interval_cases hr : (k - (i + 2)) % 3 <;> omega

private theorem mem_triples_cons {l : List ℕ} {t : ℕ} (h : t ∈ triples l)
    (x : ℕ) : t ∈ triples (x :: l) := by
  obtain ⟨i, hi, rfl⟩ := mem_triples.mp h
  apply mem_triples.mpr
  refine ⟨i + 1, ?_, ?_⟩
  · simp only [List.length_cons]
    omega
  · simp [triple, Nat.add_assoc]

private theorem block_unique {k b t m : ℕ} {l : List ℕ} (h : Fits k l)
    (ht : t ∈ triples l) (ht₁ : 4 * b ≤ t) (ht₂ : t ≤ 4 * b + 3)
    (hm₁ : 4 * b ≤ m) (hm₂ : m ≤ 4 * b + 3) :
    m ∈ triples l ↔ m = t := by
  refine ⟨?_, fun he => he.symm ▸ ht⟩
  intro hm
  obtain ⟨i, hi, rfl⟩ := mem_triples.mp ht
  obtain ⟨j, hj, rfl⟩ := mem_triples.mp hm
  have hb₁ := triple_bounds h hi
  have hb₂ := triple_bounds h hj
  have hlen := h.1
  have : j = i := by omega
  rw [this]

private theorem next_eq {l : List ℕ} {m : ℕ} (hhead : l.headD 0 < m)
    (hm : m ∉ triples l)
    (hskip : ∀ j, l.headD 0 < j → j < m → j ∈ triples l) :
    next l = m := by
  have hmem : m ∈ {j : ℕ | l.headD 0 < j ∧ j ∉ triples l} := ⟨hhead, hm⟩
  have hle : next l ≤ m := Nat.sInf_le hmem
  have hn : l.headD 0 < next l ∧ next l ∉ triples l := Nat.sInf_mem ⟨m, hmem⟩
  exact le_antisymm hle (Nat.le_of_not_gt fun hlt => hn.2 (hskip _ hn.1 hlt))

private def Stage (t k p : ℕ) : Prop :=
  Fits k (terms k) ∧ (terms k).headD 0 = p ∧ t ∈ triples (terms k)

private theorem advance {k b t p m : ℕ} (h : Stage t k p)
    (ht : 4 * b ≤ t ∧ t ≤ 4 * b + 2) (hm : 4 * b ≤ m ∧ m ≤ 4 * b + 3)
    (hx : (4 * (k + 1) + 1) / 3 ≤ m ∧ m ≤ (4 * (k + 1) + 3) / 3)
    (hpm : p < m) (hne : m ≠ t) (hskip : ∀ u, p < u → u < m → u = t) :
    Stage t (k + 1) m := by
  obtain ⟨fit, head, mem⟩ := h
  have hn : next (terms k) = m := by
    apply next_eq (by omega) (fun hmem =>
      hne ((block_unique fit mem ht.1 (by omega) hm.1 hm.2).mp hmem))
    intro u hu hu'
    exact hskip u (by omega) hu' ▸ mem
  unfold Stage
  rw [terms, hn]
  exact ⟨fits_cons fit hx.1 hx.2, rfl, mem_triples_cons mem m⟩

private theorem terms_getD (k i : ℕ) (hi : i ≤ k) :
    (terms k).getD i 0 = a (k + 1 - i) := by
  induction k generalizing i with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0
    simp [terms, a]
  | succ k ih =>
    cases i with
    | zero =>
      rw [a, show k + 1 + 1 - 0 - 1 = k + 1 by omega, List.headD_eq_getD]
    | succ i =>
      rw [terms, List.getD_cons_succ, Nat.succ_sub_succ_eq_sub]
      exact ih i (by omega)

private theorem finish_block_exact {b : ℕ} (hb : 0 < b)
    (hf : Fits (3 * b - 1) (terms (3 * b - 1)))
    (hh : (terms (3 * b - 1)).headD 0 = 4 * b - 1) :
    Fits (3 * b) (terms (3 * b)) ∧
      Fits (3 * b + 1) (terms (3 * b + 1)) ∧
      Fits (3 * b + 2) (terms (3 * b + 2)) ∧
      (let t := a b + a (b + 1) + a (b + 2)
       a (3 * b + 1) = (if 4 * b < t then 4 * b else 4 * b + 1) ∧
       a (3 * b + 2) = (if 4 * b + 1 < t then 4 * b + 1 else 4 * b + 2) ∧
       a (3 * b + 3) = 4 * b + 3) := by
  let k := 3 * b - 1
  let l := terms k
  let i := k - b - 1
  let t := triple l i
  have hi : i < l.length - 2 := by
    have hlen := hf.1
    dsimp [i, l, k]
    omega
  have ht : t ∈ triples l := mem_triples.mpr ⟨i, hi, rfl⟩
  have hbounds := triple_bounds hf hi
  have he : k - i - 1 = b := by dsimp [i, k]; omega
  rw [he] at hbounds
  change 4 * b ≤ t ∧ t ≤ 4 * b + 2 at hbounds
  have ht_eq : t = a b + a (b + 1) + a (b + 2) := by
    dsimp [t, triple, l]
    rw [terms_getD k i (by dsimp [i, k]; omega),
      terms_getD k (i + 1) (by dsimp [i, k]; omega),
      terms_getD k (i + 2) (by dsimp [i, k]; omega)]
    have h0 : k + 1 - i = b + 2 := by dsimp [i, k]; omega
    have h1 : k + 1 - (i + 1) = b + 1 := by dsimp [i, k]; omega
    have h2 : k + 1 - (i + 2) = b := by dsimp [i, k]; omega
    rw [h0, h1, h2]
    omega
  let entry (r : ℕ) := if 4 * b + r < t then 4 * b + r else 4 * b + r + 1
  have hk : 3 * b = k + 1 := by dsimp [k]; omega
  have start : Stage t k (4 * b - 1) := ⟨hf, hh, ht⟩
  have run (r : ℕ) (hr : r ≤ 2) : Stage t (3 * b + r) (entry r) := by
    induction r with
    | zero =>
      rw [Nat.add_zero, hk]
      apply advance (b := b) start hbounds <;> simp only [entry] <;> split_ifs <;> omega
    | succ r ih =>
      apply advance (b := b) (ih (by omega)) hbounds <;>
        simp only [entry] <;> split_ifs <;> omega
  have r0 := run 0 (by decide)
  have r1 := run 1 (by decide)
  have r2 := run 2 (by decide)
  refine ⟨r0.1, r1.1, r2.1, ?_, ?_, ?_⟩
  · have h := r0.2.1
    rw [Nat.add_zero] at h
    rw [show a (3 * b + 1) = (terms (3 * b)).headD 0 by simp [a], h]
    simp only [entry, Nat.add_zero, ht_eq]
  · have h := r1.2.1
    rw [show a (3 * b + 2) = (terms (3 * b + 1)).headD 0 by simp [a], h]
    simp only [entry, ht_eq]
  · have h := r2.2.1
    rw [show a (3 * b + 3) = (terms (3 * b + 2)).headD 0 by simp [a], h]
    simp only [entry]
    split_ifs <;> omega

private theorem fits_block (b : ℕ) :
    Fits (3 * b) (terms (3 * b)) ∧
      Fits (3 * b + 1) (terms (3 * b + 1)) ∧
      Fits (3 * b + 2) (terms (3 * b + 2)) := by
  induction b with
  | zero =>
    have h₁ : next [1] = 2 := by apply next_eq <;> simp [triples]
    have h₂ : next [2, 1] = 3 := by
      apply next_eq <;> simp [triples]
      omega
    norm_num [terms, Fits, h₁, h₂]
    decide
  | succ b ih =>
    obtain ⟨_, _, last⟩ := ih
    have head := last.2 0 (Nat.zero_le _)
    rw [← List.headD_eq_getD] at head
    have hfb := finish_block_exact (b := b + 1) (by omega)
      (by rw [show 3 * (b + 1) - 1 = 3 * b + 2 by omega]; exact last)
      (by rw [show 3 * (b + 1) - 1 = 3 * b + 2 by omega]; omega)
    exact ⟨hfb.1, hfb.2.1, hfb.2.2.1⟩

private theorem conj1 : ∀ n : ℕ, 1 ≤ n → a n ≤ (4 * n - 1) / 3 := by
  intro n hn
  have hf : Fits (n - 1) (terms (n - 1)) := by
    obtain ⟨h₀, h₁, h₂⟩ := fits_block ((n - 1) / 3)
    have hrem : (n - 1) % 3 = 0 ∨ (n - 1) % 3 = 1 ∨ (n - 1) % 3 = 2 := by omega
    rcases hrem with h | h | h
    · rwa [show n - 1 = 3 * ((n - 1) / 3) by omega]
    · rwa [show n - 1 = 3 * ((n - 1) / 3) + 1 by omega]
    · rwa [show n - 1 = 3 * ((n - 1) / 3) + 2 by omega]
  have h := (hf.2 0 (Nat.zero_le _)).2
  rw [a, List.headD_eq_getD]
  omega

/-! ### Section 2: Exact deficit recurrence `d(3b+1..3b+3)` from `d(b..b+2)` -/

private noncomputable def d (n : ℕ) : ℕ := (4 * n - 1) / 3 - a n

private theorem a_eq_iff_d_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    a n = (4 * n - 1) / 3 ↔ d n = 0 := by
  have hle := conj1 n hn
  unfold d
  omega

private theorem a_lt_iff_d_eq_one {n : ℕ} (hn : 1 ≤ n) (hd : d n ≤ 1) :
    a n < (4 * n - 1) / 3 ↔ d n = 1 := by
  have hle := conj1 n hn
  unfold d at hd ⊢
  omega

private theorem d_init : d 1 = 0 ∧ d 2 = 0 ∧ d 3 = 0 := by
  have h₁ : next [1] = 2 := by apply next_eq <;> simp [triples]
  have h₂ : next [2, 1] = 3 := by
    apply next_eq <;> simp [triples]
    omega
  simp [d, a, terms, h₁, h₂]

private theorem d_block (b : ℕ) (hb : 1 ≤ b) :
    d (3 * b + 1) = (if d b + d (b + 1) + d (b + 2) = 2 then 0 else 1) ∧
    d (3 * b + 2) = (if d b + d (b + 1) + d (b + 2) = 0 then 1 else 0) ∧
    d (3 * b + 3) = 0 := by
  obtain ⟨_, _, last⟩ := fits_block (b - 1)
  have hidx : 3 * (b - 1) + 2 = 3 * b - 1 := by omega
  rw [hidx] at last
  have head := last.2 0 (Nat.zero_le _)
  rw [← List.headD_eq_getD] at head
  have hfb := finish_block_exact (b := b) (by omega) last (by omega)
  obtain ⟨_, _, _, ha1, ha2, ha3⟩ := hfb
  have hle0 := conj1 b (by omega)
  have hle1 := conj1 (b + 1) (by omega)
  have hle2 := conj1 (b + 2) (by omega)
  have hUsum : (4 * b - 1) / 3 + (4 * (b + 1) - 1) / 3 + (4 * (b + 2) - 1) / 3 = 4 * b + 2 := by
    have hmod : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
    rcases hmod with hm | hm | hm <;> omega
  have ht_def : a b + a (b + 1) + a (b + 2) = 4 * b + 2 - (d b + d (b + 1) + d (b + 2)) := by
    unfold d
    rw [← hUsum]
    omega
  have hlow0 : (4 * (b - 1) + 1) / 3 ≤ a b := by
    have hf : Fits (b - 1) (terms (b - 1)) := by
      obtain ⟨h₀, h₁, h₂⟩ := fits_block ((b - 1) / 3)
      have hrem : (b - 1) % 3 = 0 ∨ (b - 1) % 3 = 1 ∨ (b - 1) % 3 = 2 := by omega
      rcases hrem with h | h | h
      · rwa [show b - 1 = 3 * ((b - 1) / 3) by omega]
      · rwa [show b - 1 = 3 * ((b - 1) / 3) + 1 by omega]
      · rwa [show b - 1 = 3 * ((b - 1) / 3) + 2 by omega]
    have h := (hf.2 0 (Nat.zero_le _)).1
    rw [a, List.headD_eq_getD]; omega
  have hlow1 : (4 * b + 1) / 3 ≤ a (b + 1) := by
    have hf : Fits b (terms b) := by
      obtain ⟨h₀, h₁, h₂⟩ := fits_block (b / 3)
      have hrem : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
      rcases hrem with h | h | h
      · rwa [show b = 3 * (b / 3) by omega]
      · rwa [show b = 3 * (b / 3) + 1 by omega]
      · rwa [show b = 3 * (b / 3) + 2 by omega]
    have h := (hf.2 0 (Nat.zero_le _)).1
    rw [a, List.headD_eq_getD]; simpa using h
  have hlow2 : (4 * (b + 1) + 1) / 3 ≤ a (b + 2) := by
    have hf : Fits (b + 1) (terms (b + 1)) := by
      obtain ⟨h₀, h₁, h₂⟩ := fits_block ((b + 1) / 3)
      have hrem : (b + 1) % 3 = 0 ∨ (b + 1) % 3 = 1 ∨ (b + 1) % 3 = 2 := by omega
      rcases hrem with h | h | h
      · rwa [show b + 1 = 3 * ((b + 1) / 3) by omega]
      · rwa [show b + 1 = 3 * ((b + 1) / 3) + 1 by omega]
      · rwa [show b + 1 = 3 * ((b + 1) / 3) + 2 by omega]
    have h := (hf.2 0 (Nat.zero_le _)).1
    rw [a, List.headD_eq_getD]; simpa using h
  have hsig_le : d b + d (b + 1) + d (b + 2) ≤ 2 := by
    unfold d
    have hmod : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
    rcases hmod with hm | hm | hm <;> omega
  refine ⟨?_, ?_, ?_⟩
  · unfold d
    rw [ha1, ht_def]
    split_ifs <;> omega
  · unfold d
    rw [ha2, ht_def]
    split_ifs <;> omega
  · unfold d
    rw [ha3]
    omega

/-! ### Section 3: Exact arithmetic of `stableStart`, `stableEnd`, `stableLen`, `gapLen` -/

private theorem pow9_mod8 (m : ℕ) : 9 ^ m % 8 = 1 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [pow_succ]
    omega

private theorem dvd8_start (k : ℕ) (_hk : 1 ≤ k) : 8 ∣ (7 * 9 ^ (k - 1) + 1) := by
  have h := pow9_mod8 (k - 1)
  omega

private theorem dvd8_end (k : ℕ) (_hk : 1 ≤ k) : 8 ∣ (15 * 9 ^ (k - 1) + 9) := by
  have h := pow9_mod8 (k - 1)
  omega

private theorem start_one : stableStart 1 = 1 := by decide
private theorem end_one : stableEnd 1 = 3 := by decide

private theorem start_succ (k : ℕ) (hk : 1 ≤ k) :
    stableStart (k + 1) = 9 * stableStart k - 1 := by
  have h1 := dvd8_start k hk
  have h2 := dvd8_start (k + 1) (by omega)
  unfold stableStart
  rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ]
  omega

private theorem end_succ (k : ℕ) (hk : 1 ≤ k) :
    stableEnd (k + 1) = 9 * stableEnd k - 9 := by
  have h1 := dvd8_end k hk
  have h2 := dvd8_end (k + 1) (by omega)
  unfold stableEnd
  rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ]
  omega

private theorem start_pos (k : ℕ) (_hk : 1 ≤ k) : 1 ≤ stableStart k := by
  have h1 := pow9_mod8 (k - 1)
  have hp : 1 ≤ 9 ^ (k - 1) := Nat.one_le_pow _ _ (by decide)
  unfold stableStart
  omega

private theorem end_ge_start_add2 (k : ℕ) (hk : 1 ≤ k) :
    stableStart k + 2 ≤ stableEnd k := by
  have h1 := dvd8_start k hk
  have h2 := dvd8_end k hk
  have hp : 1 ≤ 9 ^ (k - 1) := Nat.one_le_pow _ _ (by decide)
  unfold stableStart stableEnd
  omega

private theorem block_len_eq (k : ℕ) (hk : 1 ≤ k) :
    stableEnd k - stableStart k + 1 = stableLen k := by
  have h1 := dvd8_start k hk
  have h2 := dvd8_end k hk
  have hp : 1 ≤ 9 ^ (k - 1) := Nat.one_le_pow _ _ (by decide)
  unfold stableStart stableEnd stableLen
  omega

private theorem gap_len_eq (k : ℕ) (hk : 2 ≤ k) :
    stableEnd (k - 1) < stableStart k ∧
    stableStart k - stableEnd (k - 1) - 1 = gapLen k := by
  have h1 := dvd8_end (k - 1) (by omega)
  have h2 := dvd8_start k (by omega)
  have hp : 1 ≤ 9 ^ (k - 2) := Nat.one_le_pow _ _ (by decide)
  unfold stableStart stableEnd gapLen
  rw [show k - 1 - 1 = k - 2 by omega] at h1 ⊢
  rw [show k - 1 = (k - 2) + 1 by omega, pow_succ] at h2 ⊢
  omega

private theorem end_mod3 (k : ℕ) (hk : 1 ≤ k) : stableEnd k % 3 = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  induction m with
  | zero => decide
  | succ m ih =>
    rw [end_succ (m + 1) (by omega)]
    have hge := end_ge_start_add2 (m + 1) (by omega)
    have hpos := start_pos (m + 1) (by omega)
    omega

private theorem start_mod3 (k : ℕ) (hk : 2 ≤ k) : stableStart k % 3 = 2 := by
  rw [show k = (k - 1) + 1 by omega, start_succ (k - 1) (by omega)]
  have hpos := start_pos (k - 1) (by omega)
  omega

/-! ### Section 4: Exact 4-zone inductive characterization of `d(n)` -/

private def ZoneInv (k : ℕ) : Prop :=
  (∀ n, stableStart k ≤ n → n ≤ stableEnd k → d n = 0) ∧
  (∀ n, stableEnd k + 1 ≤ n → n ≤ 3 * stableStart k → d n = if n % 3 = 1 then 1 else 0) ∧
  (∀ n, 3 * stableStart k + 1 ≤ n → n ≤ 3 * stableEnd k - 3 → d n = if n % 3 = 0 then 0 else 1) ∧
  (∀ n, 3 * stableEnd k - 2 ≤ n → n ≤ stableStart (k + 1) - 1 → d n = if n % 3 = 1 then 1 else 0)

private theorem zone_inv_base : ZoneInv 1 := by
  have ⟨hd1, hd2, hd3⟩ := d_init
  have hb1 := d_block 1 (by decide)
  have hb2 := d_block 2 (by decide)
  rw [hd1, hd2, hd3] at hb1
  have hd4 : d 4 = 1 := by simpa using hb1.1
  have hd5 : d 5 = 1 := by simpa using hb1.2.1
  have hd6 : d 6 = 0 := by simpa using hb1.2.2
  rw [hd2, hd3, hd4] at hb2
  have hd7 : d 7 = 1 := by simpa using hb2.1
  have hS1 : stableStart 1 = 1 := start_one
  have hE1 : stableEnd 1 = 3 := end_one
  have hS2 : stableStart 2 = 8 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n h1 h2
    rw [hS1] at h1; rw [hE1] at h2
    interval_cases n <;> assumption
  · intro n h1 h2
    rw [hE1] at h1; rw [hS1] at h2
    omega
  · intro n h1 h2
    rw [hS1] at h1; rw [hE1] at h2
    interval_cases n <;> simp [hd4, hd5, hd6]
  · intro n h1 h2
    rw [hE1] at h1; rw [hS2] at h2
    interval_cases n
    simp [hd7]

private theorem zone_inv_step {k : ℕ} (hk : 1 ≤ k) (ih : ZoneInv k) : ZoneInv (k + 1) := by
  obtain ⟨hBlk, hL, hC, hR⟩ := ih
  have hSpos := start_pos k hk
  have hES := end_ge_start_add2 k hk
  have hSsucc := start_succ k hk
  have hEsucc := end_succ k hk
  have hSsucc2 : stableStart (k + 2) = 9 * stableStart (k + 1) - 1 :=
    start_succ (k + 1) (by omega)
  have hEmod := end_mod3 k hk
  have hEsucc_mod := end_mod3 (k + 1) (by omega)
  have hSsucc_mod := start_mod3 (k + 1) (by omega)
  have hE_le_3S : stableEnd k ≤ 3 * stableStart k := by
    have h1 := dvd8_start k hk
    have h2 := dvd8_end k hk
    have hp : 1 ≤ 9 ^ (k - 1) := Nat.one_le_pow _ _ (by decide)
    unfold stableStart stableEnd
    omega
  -- Helper for `d (3 * stableStart k) = 0`
  have h3Sk_zero : d (3 * stableStart k) = 0 := by
    by_cases hk1 : k = 1
    · subst hk1; rw [start_one]; exact d_init.2.2
    · have hgap := (gap_len_eq k (by omega)).1
      have hle : stableEnd k + 1 ≤ 3 * stableStart k := by
        have hS1 := start_succ (k - 1) (by omega)
        have hE1 := end_succ (k - 1) (by omega)
        have hES1 := end_ge_start_add2 (k - 1) (by omega)
        have hSp1 := start_pos (k - 1) (by omega)
        have h1 := dvd8_start k hk
        have h2 := dvd8_end k hk
        have hp : 9 ≤ 9 ^ (k - 1) := by
          have : 9 ^ 1 ≤ 9 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
          simpa using this
        unfold stableStart stableEnd at *
        omega
      have h := hL (3 * stableStart k) hle le_rfl
      simpa [Nat.mul_mod_right] using h
  -- Step 1 (stable block `k + 1`)
  have hBlk' : ∀ n, stableStart (k + 1) ≤ n → n ≤ stableEnd (k + 1) → d n = 0 := by
    intro n hn1 hn2
    by_cases hsmall : n ≤ stableStart (k + 1) + 1
    · -- Generated by `b = 3 * S k - 1`
      let b := 3 * stableStart k - 1
      have hb1 : 1 ≤ b := by omega
      have hdb : d b = 0 := by
        by_cases hk1 : k = 1
        · subst hk1; simp [b, start_one, d_init.2.1]
        · have hle : stableEnd k + 1 ≤ b := by
            have h1 := dvd8_start k hk
            have h2 := dvd8_end k hk
            have hp : 9 ≤ 9 ^ (k - 1) := by
              have : 9 ^ 1 ≤ 9 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
              simpa using this
            dsimp [b]; unfold stableStart stableEnd at *; omega
          have h := hL b hle (by omega)
          have hmod : b % 3 = 2 := by dsimp [b]; omega
          simp [hmod] at h; exact h
      have hdb1 : d (b + 1) = 0 := by
        rw [show b + 1 = 3 * stableStart k by omega]; exact h3Sk_zero
      have hdb2 : d (b + 2) = 1 := by
        have h := hC (b + 2) (by omega) (by omega)
        have hmod : (b + 2) % 3 = 1 := by dsimp [b]; omega
        simp [hmod] at h; exact h
      have hblk := d_block b hb1
      rw [hdb, hdb1, hdb2] at hblk
      have hEq : n = 3 * b + 2 ∨ n = 3 * b + 3 := by dsimp [b]; omega
      rcases hEq with rfl | rfl
      · simpa using hblk.2.1
      · exact hblk.2.2
    · -- Generated by `b = (n - 1) / 3 ∈ [3 * S k, 3 * E k - 4]`
      let b := (n - 1) / 3
      have hb_lo : 3 * stableStart k ≤ b := by dsimp [b]; omega
      have hb_hi : b ≤ 3 * stableEnd k - 4 := by dsimp [b]; omega
      have hsum : d b + d (b + 1) + d (b + 2) = 2 := by
        by_cases hbfirst : b = 3 * stableStart k
        · rw [hbfirst, h3Sk_zero]
          have h1 := hC (3 * stableStart k + 1) (by omega) (by omega)
          have h2 := hC (3 * stableStart k + 2) (by omega) (by omega)
          have hm1 : (3 * stableStart k + 1) % 3 = 1 := by omega
          have hm2 : (3 * stableStart k + 2) % 3 = 2 := by omega
          simp [hm1] at h1; simp [hm2] at h2; omega
        · by_cases hblast : b = 3 * stableEnd k - 4
          · have h0 := hC b (by omega) (by omega)
            have h1 := hC (b + 1) (by omega) (by omega)
            have h2 := hR (b + 2) (by omega) (by omega)
            have hm0 : b % 3 = 2 := by omega
            have hm1 : (b + 1) % 3 = 0 := by omega
            have hm2 : (b + 2) % 3 = 1 := by omega
            simp [hm0] at h0; simp [hm1] at h1; simp [hm2] at h2; omega
          · have h0 := hC b (by omega) (by omega)
            have h1 := hC (b + 1) (by omega) (by omega)
            have h2 := hC (b + 2) (by omega) (by omega)
            have hmod : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
            rcases hmod with hm | hm | hm <;>
              (have hm1 : (b + 1) % 3 = (b % 3 + 1) % 3 := by omega
               have hm2 : (b + 2) % 3 = (b % 3 + 2) % 3 := by omega
               simp [hm, hm1, hm2] at h0 h1 h2; omega)
      have hblk := d_block b (by omega)
      rw [hsum] at hblk
      have hrem : n = 3 * b + 1 ∨ n = 3 * b + 2 ∨ n = 3 * b + 3 := by dsimp [b]; omega
      rcases hrem with hn | hn | hn
      · rw [hn]; simpa using hblk.1
      · rw [hn]; simpa using hblk.2.1
      · rw [hn]; exact hblk.2.2
  -- Step 2 (left flank of gap `k + 2`)
  have hL' : ∀ n, stableEnd (k + 1) + 1 ≤ n → n ≤ 3 * stableStart (k + 1) →
      d n = if n % 3 = 1 then 1 else 0 := by
    intro n hn1 hn2
    let b := (n - 1) / 3
    have hb_lo : 3 * stableEnd k - 3 ≤ b := by dsimp [b]; omega
    have hb_hi : b ≤ stableStart (k + 1) - 1 := by dsimp [b]; omega
    -- Every `m` in `[3 * E k - 3, S(k+1) + 1]` satisfies `d m = if m < S(k+1) ∧ m % 3 = 1 then 1 else 0`
    have hval : ∀ m, 3 * stableEnd k - 3 ≤ m → m ≤ stableStart (k + 1) + 1 →
        d m = if m < stableStart (k + 1) ∧ m % 3 = 1 then 1 else 0 := by
      intro m hm1 hm2
      by_cases hm0 : m = 3 * stableEnd k - 3
      · subst hm0
        have h := hC (3 * stableEnd k - 3) (by omega) le_rfl
        have hmod : (3 * stableEnd k - 3) % 3 = 0 := by omega
        simp [hmod] at h ⊢; exact h
      · by_cases hms : m < stableStart (k + 1)
        · have h := hR m (by omega) (by omega)
          simp [hms, h]
        · have h := hBlk' m (by omega) (by omega)
          simp [hms, h]
    have h0 := hval b (by omega) (by omega)
    have h1 := hval (b + 1) (by omega) (by omega)
    have h2 := hval (b + 2) (by omega) (by omega)
    have hsum : d b + d (b + 1) + d (b + 2) = 1 := by
      rw [h0, h1, h2]
      split_ifs <;> omega
    have hblk := d_block b (by omega)
    rw [hsum] at hblk
    have hrem : n = 3 * b + 1 ∨ n = 3 * b + 2 ∨ n = 3 * b + 3 := by dsimp [b]; omega
    rcases hrem with hn | hn | hn
    · rw [hn]; simp [hblk.1, show (3 * b + 1) % 3 = 1 by omega]
    · rw [hn]; simp [hblk.2.1, show (3 * b + 2) % 3 = 2 by omega]
    · rw [hn]; simp [hblk.2.2, show (3 * b + 3) % 3 = 0 by omega]
  -- Step 3 (core of gap `k + 2`)
  have hC' : ∀ n, 3 * stableStart (k + 1) + 1 ≤ n → n ≤ 3 * stableEnd (k + 1) - 3 →
      d n = if n % 3 = 0 then 0 else 1 := by
    intro n hn1 hn2
    let b := (n - 1) / 3
    have hb_lo : stableStart (k + 1) ≤ b := by dsimp [b]; omega
    have hb_hi : b + 2 ≤ stableEnd (k + 1) := by dsimp [b]; omega
    have h0 := hBlk' b hb_lo (by omega)
    have h1 := hBlk' (b + 1) (by omega) (by omega)
    have h2 := hBlk' (b + 2) (by omega) hb_hi
    have hblk := d_block b (by omega)
    rw [h0, h1, h2] at hblk
    have hrem : n = 3 * b + 1 ∨ n = 3 * b + 2 ∨ n = 3 * b + 3 := by dsimp [b]; omega
    rcases hrem with hn | hn | hn
    · rw [hn]; simp [hblk.1, show (3 * b + 1) % 3 = 1 by omega]
    · rw [hn]; simp [hblk.2.1, show (3 * b + 2) % 3 = 2 by omega]
    · rw [hn]; simp [hblk.2.2, show (3 * b + 3) % 3 = 0 by omega]
  -- Step 4 (right flank of gap `k + 2`)
  have hR' : ∀ n, 3 * stableEnd (k + 1) - 2 ≤ n → n ≤ stableStart (k + 2) - 1 →
      d n = if n % 3 = 1 then 1 else 0 := by
    intro n hn1 hn2
    let b := (n - 1) / 3
    have hb_lo : stableEnd (k + 1) - 1 ≤ b := by dsimp [b]; omega
    have hb_hi : b ≤ 3 * stableStart (k + 1) - 1 := by dsimp [b]; omega
    have hval : ∀ m, stableEnd (k + 1) - 1 ≤ m → m ≤ 3 * stableStart (k + 1) + 1 →
        d m = if stableEnd (k + 1) < m ∧ m % 3 = 1 then 1 else 0 := by
      intro m hm1 hm2
      by_cases hmb : m ≤ stableEnd (k + 1)
      · have h := hBlk' m (by omega) hmb
        have hnot : ¬ stableEnd (k + 1) < m := by omega
        simp [hnot, h]
      · by_cases hml : m ≤ 3 * stableStart (k + 1)
        · have h := hL' m (by omega) hml
          have hgt : stableEnd (k + 1) < m := by omega
          simp [hgt, h]
        · have hmeq : m = 3 * stableStart (k + 1) + 1 := by omega
          subst hmeq
          have h := hC' (3 * stableStart (k + 1) + 1) le_rfl (by omega)
          have hmod : (3 * stableStart (k + 1) + 1) % 3 = 1 := by omega
          have hgt : stableEnd (k + 1) < 3 * stableStart (k + 1) + 1 := by omega
          simp [hmod, hgt] at h ⊢; exact h
    have h0 := hval b (by omega) (by omega)
    have h1 := hval (b + 1) (by omega) (by omega)
    have h2 := hval (b + 2) (by omega) (by omega)
    have hsum : d b + d (b + 1) + d (b + 2) = 1 := by
      rw [h0, h1, h2]
      split_ifs <;> omega
    have hblk := d_block b (by omega)
    rw [hsum] at hblk
    have hrem : n = 3 * b + 1 ∨ n = 3 * b + 2 ∨ n = 3 * b + 3 := by dsimp [b]; omega
    rcases hrem with hn | hn | hn
    · rw [hn]; simp [hblk.1, show (3 * b + 1) % 3 = 1 by omega]
    · rw [hn]; simp [hblk.2.1, show (3 * b + 2) % 3 = 2 by omega]
    · rw [hn]; simp [hblk.2.2, show (3 * b + 3) % 3 = 0 by omega]
  exact ⟨hBlk', hL', hC', hR'⟩

private theorem zone_inv (k : ℕ) (hk : 1 ≤ k) : ZoneInv k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  clear hk
  induction m with
  | zero => exact zone_inv_base
  | succ m ih => exact zone_inv_step (by omega) ih

/-! ### Section 5: Proof of Conjecture 2 (blocks and gaps) -/

private theorem gap_mod3_eq_one {k : ℕ} (hk : 2 ≤ k) {n : ℕ}
    (hn1 : stableEnd (k - 1) < n) (hn2 : n < stableStart k) (hmod : n % 3 = 1) :
    a n < (4 * n - 1) / 3 := by
  have hk1 : 1 ≤ k - 1 := by omega
  obtain ⟨_, hL, hC, hR⟩ := zone_inv (k - 1) hk1
  have hSpos := start_pos (k - 1) hk1
  have hES := end_ge_start_add2 (k - 1) hk1
  have hSk : stableStart ((k - 1) + 1) = stableStart k := by rw [show k - 1 + 1 = k by omega]
  rw [hSk] at hR
  have hd1 : d n = 1 := by
    by_cases h1 : n ≤ 3 * stableStart (k - 1)
    · simpa [hmod] using hL n (by omega) h1
    · by_cases h2 : n ≤ 3 * stableEnd (k - 1) - 3
      · simpa [hmod] using hC n (by omega) h2
      · simpa [hmod] using hR n (by omega) (by omega)
  exact (a_lt_iff_d_eq_one (by omega) (by omega)).mpr hd1

private theorem conj2_blocks :
    ∀ k : ℕ, 1 ≤ k →
      8 ∣ (7 * 9 ^ (k - 1) + 1) ∧
      8 ∣ (15 * 9 ^ (k - 1) + 9) ∧
      stableStart k ≤ stableEnd k ∧
      stableEnd k - stableStart k + 1 = stableLen k ∧
      (∀ n : ℕ, stableStart k ≤ n → n ≤ stableEnd k → a n = (4 * n - 1) / 3) ∧
      a (stableEnd k + 1) < (4 * (stableEnd k + 1) - 1) / 3 := by
  intro k hk
  have hSpos := start_pos k hk
  have hES := end_ge_start_add2 k hk
  have hEmod := end_mod3 k hk
  obtain ⟨hBlk, _, _, _⟩ := zone_inv k hk
  refine ⟨dvd8_start k hk, dvd8_end k hk, by omega, block_len_eq k hk, ?_, ?_⟩
  · intro n hn1 hn2
    exact (a_eq_iff_d_eq_zero (by omega)).mpr (hBlk n hn1 hn2)
  · have hgap := (gap_len_eq (k + 1) (by omega)).1
    have hg := (gap_len_eq (k + 1) (by omega)).2
    rw [show k + 1 - 1 = k by omega] at hgap hg
    have hlt : stableEnd k + 1 < stableStart (k + 1) := by
      unfold gapLen at hg
      have hp : 1 ≤ 9 ^ (k + 1 - 2) := Nat.one_le_pow _ _ (by decide)
      omega
    have hres := gap_mod3_eq_one (k := k + 1) (by omega)
      (by rw [show k + 1 - 1 = k by omega]; omega) hlt (by omega)
    exact hres

private theorem conj2_gaps :
    ∀ k : ℕ, 2 ≤ k →
      stableEnd (k - 1) < stableStart k ∧
      stableStart k - stableEnd (k - 1) - 1 = gapLen k ∧
      a (stableStart k - 1) < (4 * (stableStart k - 1) - 1) / 3 ∧
      (∀ n : ℕ, stableEnd (k - 1) < n → n < stableStart k → n % 3 = 1 →
        a n < (4 * n - 1) / 3) ∧
      (∀ n : ℕ, stableEnd (k - 1) < n → n + 2 < stableStart k →
        ¬ (a n = (4 * n - 1) / 3 ∧ a (n + 1) = (4 * (n + 1) - 1) / 3 ∧
          a (n + 2) = (4 * (n + 2) - 1) / 3)) := by
  intro k hk
  obtain ⟨hlt, hglen⟩ := gap_len_eq k hk
  have hSmod := start_mod3 k hk
  have hgap_ge : 4 ≤ stableStart k - stableEnd (k - 1) - 1 := by
    rw [hglen]; unfold gapLen
    have hp : 1 ≤ 9 ^ (k - 2) := Nat.one_le_pow _ _ (by decide)
    omega
  refine ⟨hlt, hglen, ?_, fun n h1 h2 h3 => gap_mod3_eq_one hk h1 h2 h3, ?_⟩
  · exact gap_mod3_eq_one hk (by omega) (by omega) (by omega)
  · intro n hn1 hn2 ⟨he0, he1, he2⟩
    have hrem : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hrem with hm | hm | hm
    · exact absurd he1 (ne_of_lt (gap_mod3_eq_one hk (by omega) (by omega) (by omega)))
    · exact absurd he0 (ne_of_lt (gap_mod3_eq_one hk (by omega) (by omega) (by omega)))
    · exact absurd he2 (ne_of_lt (gap_mod3_eq_one hk (by omega) (by omega) (by omega)))

end OMA.S_oeis_a394576_c2_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a394576_c2.main :=
  ⟨OMA.S_oeis_a394576_c2_Proof.conj1,
   OMA.S_oeis_a394576_c2_Proof.conj2_blocks,
   OMA.S_oeis_a394576_c2_Proof.conj2_gaps⟩
