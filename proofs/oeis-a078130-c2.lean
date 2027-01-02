import OMAStatements.S_oeis_a078130_c2
import Mathlib

/-! Proof of oeis-a078130-c2. Part (i) and the bound used below (no n ≥ 405 has exactly one
partition) are the proof on upstream main by @Salofe, copied with renamed namespaces. For n < 512 a
partition into cubes > 1 has parts among 8, 27, 64, 125, 216, 343, so it is determined by the
numbers of parts of each size, which solve 8a + 27b + 64c + 125d + 216e + 343f = n; conversely each
solution gives a partition. The count is 1 exactly when that equation has exactly one solution; each
n < 405 is decided by two solutions, by none, or by one solution and its uniqueness. -/

namespace KB1A078130C2

/-- The partition of `n` into `a` eights and `b` twenty-sevens. -/
def cubePart (n a b : ℕ) (h : 8 * a + 27 * b = n) : Nat.Partition n where
  parts := Multiset.replicate a 8 + Multiset.replicate b 27
  parts_pos := by
    intro i hi
    rcases Multiset.mem_add.mp hi with hi | hi
    · rw [Multiset.eq_of_mem_replicate hi]; norm_num
    · rw [Multiset.eq_of_mem_replicate hi]; norm_num
  parts_sum := by
    simp [Multiset.sum_replicate]
    omega

theorem cubePart_cubes (n a b : ℕ) (h : 8 * a + 27 * b = n) :
    ∀ p ∈ (cubePart n a b h).parts, ∃ m : ℕ, 2 ≤ m ∧ p = m ^ 3 := by
  intro p hp
  rcases Multiset.mem_add.mp hp with hp | hp
  · exact ⟨2, le_refl _, by rw [Multiset.eq_of_mem_replicate hp]; norm_num⟩
  · exact ⟨3, by norm_num, by rw [Multiset.eq_of_mem_replicate hp]; norm_num⟩

theorem cubePart_card (n a b : ℕ) (h : 8 * a + 27 * b = n) :
    Multiset.card (cubePart n a b h).parts = a + b := by
  simp [cubePart]

theorem bound (n : ℕ) (hn : 405 ≤ n) :
    OMA.S_oeis_a078130_c2.numCubePartitions n ≠ 1 := by
  intro h1
  rw [OMA.S_oeis_a078130_c2.numCubePartitions, Nat.card_eq_one_iff_unique] at h1
  obtain ⟨hs, -⟩ := h1
  set m := n - 216 with hm
  have h1 : 8 * ((m - 27 * (3 * m % 8)) / 8 + 27) + 27 * (3 * m % 8) = n := by omega
  have h2 : 8 * ((m - 27 * (3 * m % 8)) / 8) + 27 * (3 * m % 8 + 8) = n := by omega
  have e := hs.elim ⟨cubePart n _ _ h1, cubePart_cubes n _ _ h1⟩
    ⟨cubePart n _ _ h2, cubePart_cubes n _ _ h2⟩
  have e2 := congrArg (fun P => Multiset.card P.1.parts) e
  simp only [cubePart_card] at e2
  omega

end KB1A078130C2

theorem KB1A078130C2.part_i :
    { n : ℕ | OMA.S_oeis_a078130_c2.numCubePartitions n = 1 }.Finite := by
  apply (Set.finite_lt_nat 405).subset
  intro n hn
  change OMA.S_oeis_a078130_c2.numCubePartitions n = 1 at hn
  change n < 405
  by_contra hc
  exact KB1A078130C2.bound n (by omega) hn

namespace KB1A078130C2
open OMA.S_oeis_a078130_c2

/-- The multiset with a eights, b cubes 27, and so on up to f cubes 343. -/
def rep (a b c d e f : ℕ) : Multiset ℕ :=
  Multiset.replicate a 8 + Multiset.replicate b 27 + Multiset.replicate c 64 +
    Multiset.replicate d 125 + Multiset.replicate e 216 + Multiset.replicate f 343

lemma rep_sum (a b c d e f : ℕ) :
    (rep a b c d e f).sum = 8 * a + 27 * b + 64 * c + 125 * d + 216 * e + 343 * f := by
  simp [rep, Multiset.sum_replicate]; ring

lemma rep_count (a b c d e f : ℕ) :
    (rep a b c d e f).count 8 = a ∧ (rep a b c d e f).count 27 = b ∧
    (rep a b c d e f).count 64 = c ∧ (rep a b c d e f).count 125 = d ∧
    (rep a b c d e f).count 216 = e ∧ (rep a b c d e f).count 343 = f := by
  simp [rep, Multiset.count_replicate]

lemma rep_mem (a b c d e f : ℕ) : ∀ p ∈ rep a b c d e f, ∃ m : ℕ, 2 ≤ m ∧ p = m ^ 3 := by
  intro p hp
  simp only [rep, Multiset.mem_add, Multiset.mem_replicate] at hp
  rcases hp with (((((h | h) | h) | h) | h) | h)
  · exact ⟨2, le_refl _, by rw [h.2]; norm_num⟩
  · exact ⟨3, by norm_num, by rw [h.2]; norm_num⟩
  · exact ⟨4, by norm_num, by rw [h.2]; norm_num⟩
  · exact ⟨5, by norm_num, by rw [h.2]; norm_num⟩
  · exact ⟨6, by norm_num, by rw [h.2]; norm_num⟩
  · exact ⟨7, by norm_num, by rw [h.2]; norm_num⟩

/-- The partition of n with the given numbers of parts of each size. -/
def mkP (n a b c d e f : ℕ) (h : 8 * a + 27 * b + 64 * c + 125 * d + 216 * e + 343 * f = n) :
    Nat.Partition n where
  parts := rep a b c d e f
  parts_pos := by
    intro i hi
    obtain ⟨m, hm, rfl⟩ := rep_mem a b c d e f i hi
    positivity
  parts_sum := by rw [rep_sum]; exact h

lemma vec (n : ℕ) (hn : n < 512) (P : Nat.Partition n)
    (hP : ∀ p ∈ P.parts, ∃ m : ℕ, 2 ≤ m ∧ p = m ^ 3) :
    P.parts = rep (P.parts.count 8) (P.parts.count 27) (P.parts.count 64) (P.parts.count 125)
      (P.parts.count 216) (P.parts.count 343) ∧
    8 * P.parts.count 8 + 27 * P.parts.count 27 + 64 * P.parts.count 64 +
      125 * P.parts.count 125 + 216 * P.parts.count 216 + 343 * P.parts.count 343 = n := by
  have hmem : ∀ p ∈ P.parts, p = 8 ∨ p = 27 ∨ p = 64 ∨ p = 125 ∨ p = 216 ∨ p = 343 := by
    intro p hp
    have hle : p ≤ n := by
      rw [← P.parts_sum]; exact Multiset.le_sum_of_mem hp
    obtain ⟨m, hm, rfl⟩ := hP p hp
    have : m < 8 := by
      by_contra hc
      have : 8 ^ 3 ≤ m ^ 3 := Nat.pow_le_pow_left (by omega) 3
      omega
    interval_cases m <;> simp
  have heq : P.parts = rep (P.parts.count 8) (P.parts.count 27) (P.parts.count 64)
      (P.parts.count 125) (P.parts.count 216) (P.parts.count 343) := by
    ext x
    by_cases hx : x = 8 ∨ x = 27 ∨ x = 64 ∨ x = 125 ∨ x = 216 ∨ x = 343
    · rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [rep, Multiset.count_replicate]
    · have h0 : P.parts.count x = 0 :=
        Multiset.count_eq_zero.mpr fun h => hx (hmem x h)
      simp only [not_or] at hx
      rw [h0]
      simp [rep, Multiset.count_replicate, Ne.symm hx.1, Ne.symm hx.2.1, Ne.symm hx.2.2.1,
        Ne.symm hx.2.2.2.1, Ne.symm hx.2.2.2.2.1, Ne.symm hx.2.2.2.2.2]
  refine ⟨heq, ?_⟩
  have := P.parts_sum
  rw [heq, rep_sum] at this
  exact this

/-- All solutions of the equation, found by search (the number of 8s is determined by the rest). -/
def solsL (n : ℕ) : List (List ℕ) :=
  (List.range (n / 343 + 1)).flatMap fun f =>
  (List.range (n / 216 + 1)).flatMap fun e =>
  (List.range (n / 125 + 1)).flatMap fun d =>
  (List.range (n / 64 + 1)).flatMap fun c =>
  (List.range (n / 27 + 1)).filterMap fun b =>
    if 27 * b + 64 * c + 125 * d + 216 * e + 343 * f ≤ n ∧
        (n - (27 * b + 64 * c + 125 * d + 216 * e + 343 * f)) % 8 = 0 then
      some [(n - (27 * b + 64 * c + 125 * d + 216 * e + 343 * f)) / 8, b, c, d, e, f]
    else none

lemma solsL_complete (n a b c d e f : ℕ)
    (h : 8 * a + 27 * b + 64 * c + 125 * d + 216 * e + 343 * f = n) :
    [a, b, c, d, e, f] ∈ solsL n := by
  simp only [solsL, List.mem_flatMap, List.mem_filterMap, List.mem_range]
  refine ⟨f, by omega, e, by omega, d, by omega, c, by omega, b, by omega, ?_⟩
  rw [if_pos (by omega)]
  congr 2
  omega

lemma uniq_of (n a b c d e f : ℕ) (hl : solsL n = [[a, b, c, d, e, f]]) :
    ∀ a' b' c' d' e' f' : ℕ, 8 * a' + 27 * b' + 64 * c' + 125 * d' + 216 * e' + 343 * f' = n →
      a' = a ∧ b' = b ∧ c' = c ∧ d' = d ∧ e' = e ∧ f' = f := by
  intro a' b' c' d' e' f' h
  have := solsL_complete n a' b' c' d' e' f' h
  rw [hl] at this
  simpa using this

lemma one (n a b c d e f : ℕ) (hn : n < 512)
    (h : 8 * a + 27 * b + 64 * c + 125 * d + 216 * e + 343 * f = n)
    (hl : solsL n = [[a, b, c, d, e, f]]) :
    numCubePartitions n = 1 := by
  have hu := uniq_of n a b c d e f hl
  rw [numCubePartitions, Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun P Q => ?_⟩, ⟨⟨mkP n a b c d e f h, rep_mem a b c d e f⟩⟩⟩
  obtain ⟨h1, h2⟩ := vec n hn P.1 P.2
  obtain ⟨h3, h4⟩ := vec n hn Q.1 Q.2
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hu _ _ _ _ _ _ h2
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hu _ _ _ _ _ _ h4
  apply Subtype.ext
  apply Nat.Partition.ext
  rw [h1, h3, e1, e2, e3, e4, e5, e6, g1, g2, g3, g4, g5, g6]

lemma two (n a b c d e f a' b' c' d' e' f' : ℕ)
    (h : 8 * a + 27 * b + 64 * c + 125 * d + 216 * e + 343 * f = n)
    (h' : 8 * a' + 27 * b' + 64 * c' + 125 * d' + 216 * e' + 343 * f' = n)
    (hne : ¬ (a = a' ∧ b = b' ∧ c = c' ∧ d = d' ∧ e = e' ∧ f = f')) :
    numCubePartitions n ≠ 1 := by
  intro h1
  rw [numCubePartitions, Nat.card_eq_one_iff_unique] at h1
  obtain ⟨hs, -⟩ := h1
  have := congrArg (fun P => P.1.parts) (hs.elim ⟨mkP n a b c d e f h, rep_mem a b c d e f⟩
    ⟨mkP n a' b' c' d' e' f' h', rep_mem a' b' c' d' e' f'⟩)
  simp only [mkP] at this
  have k := rep_count a b c d e f
  have k' := rep_count a' b' c' d' e' f'
  rw [this] at k
  omega

lemma zero (n : ℕ) (hn : n < 512) (hl : solsL n = []) :
    numCubePartitions n ≠ 1 := by
  have hz : ∀ a b c d e f : ℕ, 8 * a + 27 * b + 64 * c + 125 * d + 216 * e + 343 * f ≠ n := by
    intro a b c d e f h
    have := solsL_complete n a b c d e f h
    rw [hl] at this
    simp at this
  intro h1
  rw [numCubePartitions, Nat.card_eq_one_iff_unique] at h1
  obtain ⟨-, ⟨P⟩⟩ := h1
  exact hz _ _ _ _ _ _ (vec n hn P.1 P.2).2

/-- The 63 terms of the entry's data. -/
def L : Finset ℕ := {8, 16, 24, 27, 32, 35, 40, 43, 48, 51, 54, 56, 59, 62, 67, 70, 75, 78, 81, 83, 86, 89, 94, 97, 102, 105, 108, 110, 113, 116, 121, 124, 125, 129, 132, 133, 135, 137, 140, 141, 143, 148, 149, 151, 156, 157, 159, 162, 164, 165, 167, 170, 173, 175, 178, 181, 183, 186, 191, 194, 202, 210, 218}

/-- The property decided for each n below 405. -/
def Q (n : ℕ) : Prop := (0 < n ∧ numCubePartitions n = 1 ↔ n ∈ L)

lemma step {k : ℕ} (ih : ∀ n < k, Q n) (hk : Q k) : ∀ n < k + 1, Q n := fun n hn =>
  (Nat.lt_succ_iff_lt_or_eq.1 hn).elim (ih n) (fun e => e ▸ hk)

lemma base : ∀ n < 0, Q n := fun n hn => absurd hn (Nat.not_lt_zero n)
set_option maxRecDepth 100000 in
lemma d_0 : Q 0 := iff_of_false (fun h => absurd h.1 (lt_irrefl 0)) (by decide)
set_option maxRecDepth 100000 in
lemma d_1 : Q 1 := iff_of_false (fun h => zero 1 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_2 : Q 2 := iff_of_false (fun h => zero 2 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_3 : Q 3 := iff_of_false (fun h => zero 3 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_4 : Q 4 := iff_of_false (fun h => zero 4 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_5 : Q 5 := iff_of_false (fun h => zero 5 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_6 : Q 6 := iff_of_false (fun h => zero 6 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_7 : Q 7 := iff_of_false (fun h => zero 7 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_8 : Q 8 := iff_of_true ⟨by norm_num, one 8 1 0 0 0 0 0 (by norm_num) (by norm_num)
    (by decide)⟩ (by decide)
set_option maxRecDepth 100000 in
lemma d_9 : Q 9 := iff_of_false (fun h => zero 9 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_10 : Q 10 := iff_of_false (fun h => zero 10 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_11 : Q 11 := iff_of_false (fun h => zero 11 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_12 : Q 12 := iff_of_false (fun h => zero 12 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_13 : Q 13 := iff_of_false (fun h => zero 13 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_14 : Q 14 := iff_of_false (fun h => zero 14 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_15 : Q 15 := iff_of_false (fun h => zero 15 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_16 : Q 16 := iff_of_true ⟨by norm_num, one 16 2 0 0 0 0 0 (by norm_num) (by norm_num)
    (by decide)⟩ (by decide)
set_option maxRecDepth 100000 in
lemma d_17 : Q 17 := iff_of_false (fun h => zero 17 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_18 : Q 18 := iff_of_false (fun h => zero 18 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_19 : Q 19 := iff_of_false (fun h => zero 19 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_20 : Q 20 := iff_of_false (fun h => zero 20 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_21 : Q 21 := iff_of_false (fun h => zero 21 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_22 : Q 22 := iff_of_false (fun h => zero 22 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_23 : Q 23 := iff_of_false (fun h => zero 23 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_24 : Q 24 := iff_of_true ⟨by norm_num, one 24 3 0 0 0 0 0 (by norm_num) (by norm_num)
    (by decide)⟩ (by decide)
set_option maxRecDepth 100000 in
lemma d_25 : Q 25 := iff_of_false (fun h => zero 25 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_26 : Q 26 := iff_of_false (fun h => zero 26 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_27 : Q 27 := iff_of_true ⟨by norm_num, one 27 0 1 0 0 0 0 (by norm_num) (by norm_num)
    (by decide)⟩ (by decide)
set_option maxRecDepth 100000 in
lemma d_28 : Q 28 := iff_of_false (fun h => zero 28 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_29 : Q 29 := iff_of_false (fun h => zero 29 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_30 : Q 30 := iff_of_false (fun h => zero 30 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_31 : Q 31 := iff_of_false (fun h => zero 31 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_32 : Q 32 := iff_of_true ⟨by norm_num, one 32 4 0 0 0 0 0 (by norm_num) (by norm_num)
    (by decide)⟩ (by decide)
set_option maxRecDepth 100000 in
lemma d_33 : Q 33 := iff_of_false (fun h => zero 33 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_34 : Q 34 := iff_of_false (fun h => zero 34 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_35 : Q 35 := iff_of_true ⟨by norm_num, one 35 1 1 0 0 0 0 (by norm_num) (by norm_num)
    (by decide)⟩ (by decide)
set_option maxRecDepth 100000 in
lemma d_36 : Q 36 := iff_of_false (fun h => zero 36 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_37 : Q 37 := iff_of_false (fun h => zero 37 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_38 : Q 38 := iff_of_false (fun h => zero 38 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_39 : Q 39 := iff_of_false (fun h => zero 39 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_40 : Q 40 := iff_of_true ⟨by norm_num, one 40 5 0 0 0 0 0 (by norm_num) (by norm_num)
    (by decide)⟩ (by decide)
set_option maxRecDepth 100000 in
lemma d_41 : Q 41 := iff_of_false (fun h => zero 41 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_42 : Q 42 := iff_of_false (fun h => zero 42 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_43 : Q 43 := iff_of_true ⟨by norm_num, one 43 2 1 0 0 0 0 (by norm_num) (by norm_num)
    (by decide)⟩ (by decide)
set_option maxRecDepth 100000 in
lemma d_44 : Q 44 := iff_of_false (fun h => zero 44 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_45 : Q 45 := iff_of_false (fun h => zero 45 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_46 : Q 46 := iff_of_false (fun h => zero 46 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_47 : Q 47 := iff_of_false (fun h => zero 47 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_48 : Q 48 := iff_of_true ⟨by norm_num, one 48 6 0 0 0 0 0 (by norm_num) (by norm_num)
    (by decide)⟩ (by decide)
set_option maxRecDepth 100000 in
lemma d_49 : Q 49 := iff_of_false (fun h => zero 49 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_50 : Q 50 := iff_of_false (fun h => zero 50 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_51 : Q 51 := iff_of_true ⟨by norm_num, one 51 3 1 0 0 0 0 (by norm_num) (by norm_num)
    (by decide)⟩ (by decide)
set_option maxRecDepth 100000 in
lemma d_52 : Q 52 := iff_of_false (fun h => zero 52 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_53 : Q 53 := iff_of_false (fun h => zero 53 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_54 : Q 54 := iff_of_true ⟨by norm_num, one 54 0 2 0 0 0 0 (by norm_num) (by norm_num)
    (by decide)⟩ (by decide)
set_option maxRecDepth 100000 in
lemma d_55 : Q 55 := iff_of_false (fun h => zero 55 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_56 : Q 56 := iff_of_true ⟨by norm_num, one 56 7 0 0 0 0 0 (by norm_num) (by norm_num)
    (by decide)⟩ (by decide)
set_option maxRecDepth 100000 in
lemma d_57 : Q 57 := iff_of_false (fun h => zero 57 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_58 : Q 58 := iff_of_false (fun h => zero 58 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_59 : Q 59 := iff_of_true ⟨by norm_num, one 59 4 1 0 0 0 0 (by norm_num) (by norm_num)
    (by decide)⟩ (by decide)
set_option maxRecDepth 100000 in
lemma d_60 : Q 60 := iff_of_false (fun h => zero 60 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_61 : Q 61 := iff_of_false (fun h => zero 61 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_62 : Q 62 := iff_of_true ⟨by norm_num, one 62 1 2 0 0 0 0 (by norm_num) (by norm_num)
    (by decide)⟩ (by decide)
set_option maxRecDepth 100000 in
lemma d_63 : Q 63 := iff_of_false (fun h => zero 63 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_64 : Q 64 := iff_of_false (fun h => two 64 8 0 0 0 0 0 0 0 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_65 : Q 65 := iff_of_false (fun h => zero 65 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_66 : Q 66 := iff_of_false (fun h => zero 66 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_67 : Q 67 := iff_of_true ⟨by norm_num, one 67 5 1 0 0 0 0 (by norm_num) (by norm_num)
    (by decide)⟩ (by decide)
set_option maxRecDepth 100000 in
lemma d_68 : Q 68 := iff_of_false (fun h => zero 68 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_69 : Q 69 := iff_of_false (fun h => zero 69 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_70 : Q 70 := iff_of_true ⟨by norm_num, one 70 2 2 0 0 0 0 (by norm_num) (by norm_num)
    (by decide)⟩ (by decide)
set_option maxRecDepth 100000 in
lemma d_71 : Q 71 := iff_of_false (fun h => zero 71 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_72 : Q 72 := iff_of_false (fun h => two 72 9 0 0 0 0 0 1 0 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_73 : Q 73 := iff_of_false (fun h => zero 73 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_74 : Q 74 := iff_of_false (fun h => zero 74 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_75 : Q 75 := iff_of_true ⟨by norm_num, one 75 6 1 0 0 0 0 (by norm_num) (by norm_num)
    (by decide)⟩ (by decide)
set_option maxRecDepth 100000 in
lemma d_76 : Q 76 := iff_of_false (fun h => zero 76 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_77 : Q 77 := iff_of_false (fun h => zero 77 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_78 : Q 78 := iff_of_true ⟨by norm_num, one 78 3 2 0 0 0 0 (by norm_num) (by norm_num)
    (by decide)⟩ (by decide)
set_option maxRecDepth 100000 in
lemma d_79 : Q 79 := iff_of_false (fun h => zero 79 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_80 : Q 80 := iff_of_false (fun h => two 80 10 0 0 0 0 0 2 0 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_81 : Q 81 := iff_of_true ⟨by norm_num, one 81 0 3 0 0 0 0 (by norm_num) (by norm_num)
    (by decide)⟩ (by decide)
set_option maxRecDepth 100000 in
lemma d_82 : Q 82 := iff_of_false (fun h => zero 82 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_83 : Q 83 := iff_of_true ⟨by norm_num, one 83 7 1 0 0 0 0 (by norm_num) (by norm_num)
    (by decide)⟩ (by decide)
set_option maxRecDepth 100000 in
lemma d_84 : Q 84 := iff_of_false (fun h => zero 84 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_85 : Q 85 := iff_of_false (fun h => zero 85 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_86 : Q 86 := iff_of_true ⟨by norm_num, one 86 4 2 0 0 0 0 (by norm_num) (by norm_num)
    (by decide)⟩ (by decide)
set_option maxRecDepth 100000 in
lemma d_87 : Q 87 := iff_of_false (fun h => zero 87 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_88 : Q 88 := iff_of_false (fun h => two 88 11 0 0 0 0 0 3 0 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_89 : Q 89 := iff_of_true ⟨by norm_num, one 89 1 3 0 0 0 0 (by norm_num) (by norm_num)
    (by decide)⟩ (by decide)
set_option maxRecDepth 100000 in
lemma d_90 : Q 90 := iff_of_false (fun h => zero 90 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_91 : Q 91 := iff_of_false (fun h => two 91 8 1 0 0 0 0 0 1 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_92 : Q 92 := iff_of_false (fun h => zero 92 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_93 : Q 93 := iff_of_false (fun h => zero 93 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_94 : Q 94 := iff_of_true ⟨by norm_num, one 94 5 2 0 0 0 0 (by norm_num) (by norm_num)
    (by decide)⟩ (by decide)
set_option maxRecDepth 100000 in
lemma d_95 : Q 95 := iff_of_false (fun h => zero 95 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_96 : Q 96 := iff_of_false (fun h => two 96 12 0 0 0 0 0 4 0 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_97 : Q 97 := iff_of_true ⟨by norm_num, one 97 2 3 0 0 0 0 (by norm_num) (by norm_num)
    (by decide)⟩ (by decide)
set_option maxRecDepth 100000 in
lemma d_98 : Q 98 := iff_of_false (fun h => zero 98 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_99 : Q 99 := iff_of_false (fun h => two 99 9 1 0 0 0 0 1 1 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_100 : Q 100 := iff_of_false (fun h => zero 100 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_101 : Q 101 := iff_of_false (fun h => zero 101 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_102 : Q 102 := iff_of_true ⟨by norm_num, one 102 6 2 0 0 0 0 (by norm_num) (by norm_num)
    (by decide)⟩ (by decide)
set_option maxRecDepth 100000 in
lemma d_103 : Q 103 := iff_of_false (fun h => zero 103 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_104 : Q 104 := iff_of_false (fun h => two 104 13 0 0 0 0 0 5 0 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_105 : Q 105 := iff_of_true ⟨by norm_num, one 105 3 3 0 0 0 0 (by norm_num) (by norm_num)
    (by decide)⟩ (by decide)
set_option maxRecDepth 100000 in
lemma d_106 : Q 106 := iff_of_false (fun h => zero 106 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_107 : Q 107 := iff_of_false (fun h => two 107 10 1 0 0 0 0 2 1 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_108 : Q 108 := iff_of_true ⟨by norm_num, one 108 0 4 0 0 0 0 (by norm_num) (by norm_num)
    (by decide)⟩ (by decide)
set_option maxRecDepth 100000 in
lemma d_109 : Q 109 := iff_of_false (fun h => zero 109 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_110 : Q 110 := iff_of_true ⟨by norm_num, one 110 7 2 0 0 0 0 (by norm_num) (by norm_num)
    (by decide)⟩ (by decide)
set_option maxRecDepth 100000 in
lemma d_111 : Q 111 := iff_of_false (fun h => zero 111 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_112 : Q 112 := iff_of_false (fun h => two 112 14 0 0 0 0 0 6 0 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_113 : Q 113 := iff_of_true ⟨by norm_num, one 113 4 3 0 0 0 0 (by norm_num) (by norm_num)
    (by decide)⟩ (by decide)
set_option maxRecDepth 100000 in
lemma d_114 : Q 114 := iff_of_false (fun h => zero 114 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_115 : Q 115 := iff_of_false (fun h => two 115 11 1 0 0 0 0 3 1 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_116 : Q 116 := iff_of_true ⟨by norm_num, one 116 1 4 0 0 0 0 (by norm_num) (by norm_num)
    (by decide)⟩ (by decide)
set_option maxRecDepth 100000 in
lemma d_117 : Q 117 := iff_of_false (fun h => zero 117 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_118 : Q 118 := iff_of_false (fun h => two 118 8 2 0 0 0 0 0 2 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_119 : Q 119 := iff_of_false (fun h => zero 119 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_120 : Q 120 := iff_of_false (fun h => two 120 15 0 0 0 0 0 7 0 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_121 : Q 121 := iff_of_true ⟨by norm_num, one 121 5 3 0 0 0 0 (by norm_num) (by norm_num)
    (by decide)⟩ (by decide)
set_option maxRecDepth 100000 in
lemma d_122 : Q 122 := iff_of_false (fun h => zero 122 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_123 : Q 123 := iff_of_false (fun h => two 123 12 1 0 0 0 0 4 1 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_124 : Q 124 := iff_of_true ⟨by norm_num, one 124 2 4 0 0 0 0 (by norm_num) (by norm_num)
    (by decide)⟩ (by decide)
set_option maxRecDepth 100000 in
lemma d_125 : Q 125 := iff_of_true ⟨by norm_num, one 125 0 0 0 1 0 0 (by norm_num) (by norm_num)
    (by decide)⟩ (by decide)
set_option maxRecDepth 100000 in
lemma d_126 : Q 126 := iff_of_false (fun h => two 126 9 2 0 0 0 0 1 2 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_127 : Q 127 := iff_of_false (fun h => zero 127 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_128 : Q 128 := iff_of_false (fun h => two 128 16 0 0 0 0 0 8 0 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_129 : Q 129 := iff_of_true ⟨by norm_num, one 129 6 3 0 0 0 0 (by norm_num) (by norm_num)
    (by decide)⟩ (by decide)
set_option maxRecDepth 100000 in
lemma d_130 : Q 130 := iff_of_false (fun h => zero 130 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_131 : Q 131 := iff_of_false (fun h => two 131 13 1 0 0 0 0 5 1 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_132 : Q 132 := iff_of_true ⟨by norm_num, one 132 3 4 0 0 0 0 (by norm_num) (by norm_num)
    (by decide)⟩ (by decide)
set_option maxRecDepth 100000 in
lemma d_133 : Q 133 := iff_of_true ⟨by norm_num, one 133 1 0 0 1 0 0 (by norm_num) (by norm_num)
    (by decide)⟩ (by decide)
set_option maxRecDepth 100000 in
lemma d_134 : Q 134 := iff_of_false (fun h => two 134 10 2 0 0 0 0 2 2 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_135 : Q 135 := iff_of_true ⟨by norm_num, one 135 0 5 0 0 0 0 (by norm_num) (by norm_num)
    (by decide)⟩ (by decide)
set_option maxRecDepth 100000 in
lemma d_136 : Q 136 := iff_of_false (fun h => two 136 17 0 0 0 0 0 9 0 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_137 : Q 137 := iff_of_true ⟨by norm_num, one 137 7 3 0 0 0 0 (by norm_num) (by norm_num)
    (by decide)⟩ (by decide)
set_option maxRecDepth 100000 in
lemma d_138 : Q 138 := iff_of_false (fun h => zero 138 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_139 : Q 139 := iff_of_false (fun h => two 139 14 1 0 0 0 0 6 1 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_140 : Q 140 := iff_of_true ⟨by norm_num, one 140 4 4 0 0 0 0 (by norm_num) (by norm_num)
    (by decide)⟩ (by decide)
set_option maxRecDepth 100000 in
lemma d_141 : Q 141 := iff_of_true ⟨by norm_num, one 141 2 0 0 1 0 0 (by norm_num) (by norm_num)
    (by decide)⟩ (by decide)
set_option maxRecDepth 100000 in
lemma d_142 : Q 142 := iff_of_false (fun h => two 142 11 2 0 0 0 0 3 2 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_143 : Q 143 := iff_of_true ⟨by norm_num, one 143 1 5 0 0 0 0 (by norm_num) (by norm_num)
    (by decide)⟩ (by decide)
set_option maxRecDepth 100000 in
lemma d_144 : Q 144 := iff_of_false (fun h => two 144 18 0 0 0 0 0 10 0 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_145 : Q 145 := iff_of_false (fun h => two 145 8 3 0 0 0 0 0 3 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_146 : Q 146 := iff_of_false (fun h => zero 146 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_147 : Q 147 := iff_of_false (fun h => two 147 15 1 0 0 0 0 7 1 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_148 : Q 148 := iff_of_true ⟨by norm_num, one 148 5 4 0 0 0 0 (by norm_num) (by norm_num)
    (by decide)⟩ (by decide)
set_option maxRecDepth 100000 in
lemma d_149 : Q 149 := iff_of_true ⟨by norm_num, one 149 3 0 0 1 0 0 (by norm_num) (by norm_num)
    (by decide)⟩ (by decide)
set_option maxRecDepth 100000 in
lemma d_150 : Q 150 := iff_of_false (fun h => two 150 12 2 0 0 0 0 4 2 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_151 : Q 151 := iff_of_true ⟨by norm_num, one 151 2 5 0 0 0 0 (by norm_num) (by norm_num)
    (by decide)⟩ (by decide)
set_option maxRecDepth 100000 in
lemma d_152 : Q 152 := iff_of_false (fun h => two 152 19 0 0 0 0 0 11 0 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_153 : Q 153 := iff_of_false (fun h => two 153 9 3 0 0 0 0 1 3 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_154 : Q 154 := iff_of_false (fun h => zero 154 (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_155 : Q 155 := iff_of_false (fun h => two 155 16 1 0 0 0 0 8 1 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_156 : Q 156 := iff_of_true ⟨by norm_num, one 156 6 4 0 0 0 0 (by norm_num) (by norm_num)
    (by decide)⟩ (by decide)
set_option maxRecDepth 100000 in
lemma d_157 : Q 157 := iff_of_true ⟨by norm_num, one 157 4 0 0 1 0 0 (by norm_num) (by norm_num)
    (by decide)⟩ (by decide)
set_option maxRecDepth 100000 in
lemma d_158 : Q 158 := iff_of_false (fun h => two 158 13 2 0 0 0 0 5 2 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_159 : Q 159 := iff_of_true ⟨by norm_num, one 159 3 5 0 0 0 0 (by norm_num) (by norm_num)
    (by decide)⟩ (by decide)
set_option maxRecDepth 100000 in
lemma d_160 : Q 160 := iff_of_false (fun h => two 160 20 0 0 0 0 0 12 0 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_161 : Q 161 := iff_of_false (fun h => two 161 10 3 0 0 0 0 2 3 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_162 : Q 162 := iff_of_true ⟨by norm_num, one 162 0 6 0 0 0 0 (by norm_num) (by norm_num)
    (by decide)⟩ (by decide)
set_option maxRecDepth 100000 in
lemma d_163 : Q 163 := iff_of_false (fun h => two 163 17 1 0 0 0 0 9 1 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_164 : Q 164 := iff_of_true ⟨by norm_num, one 164 7 4 0 0 0 0 (by norm_num) (by norm_num)
    (by decide)⟩ (by decide)
set_option maxRecDepth 100000 in
lemma d_165 : Q 165 := iff_of_true ⟨by norm_num, one 165 5 0 0 1 0 0 (by norm_num) (by norm_num)
    (by decide)⟩ (by decide)
set_option maxRecDepth 100000 in
lemma d_166 : Q 166 := iff_of_false (fun h => two 166 14 2 0 0 0 0 6 2 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_167 : Q 167 := iff_of_true ⟨by norm_num, one 167 4 5 0 0 0 0 (by norm_num) (by norm_num)
    (by decide)⟩ (by decide)
set_option maxRecDepth 100000 in
lemma d_168 : Q 168 := iff_of_false (fun h => two 168 21 0 0 0 0 0 13 0 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_169 : Q 169 := iff_of_false (fun h => two 169 11 3 0 0 0 0 3 3 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_170 : Q 170 := iff_of_true ⟨by norm_num, one 170 1 6 0 0 0 0 (by norm_num) (by norm_num)
    (by decide)⟩ (by decide)
set_option maxRecDepth 100000 in
lemma d_171 : Q 171 := iff_of_false (fun h => two 171 18 1 0 0 0 0 10 1 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_172 : Q 172 := iff_of_false (fun h => two 172 8 4 0 0 0 0 0 4 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_173 : Q 173 := iff_of_true ⟨by norm_num, one 173 6 0 0 1 0 0 (by norm_num) (by norm_num)
    (by decide)⟩ (by decide)
set_option maxRecDepth 100000 in
lemma d_174 : Q 174 := iff_of_false (fun h => two 174 15 2 0 0 0 0 7 2 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_175 : Q 175 := iff_of_true ⟨by norm_num, one 175 5 5 0 0 0 0 (by norm_num) (by norm_num)
    (by decide)⟩ (by decide)
set_option maxRecDepth 100000 in
lemma d_176 : Q 176 := iff_of_false (fun h => two 176 22 0 0 0 0 0 14 0 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_177 : Q 177 := iff_of_false (fun h => two 177 12 3 0 0 0 0 4 3 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_178 : Q 178 := iff_of_true ⟨by norm_num, one 178 2 6 0 0 0 0 (by norm_num) (by norm_num)
    (by decide)⟩ (by decide)
set_option maxRecDepth 100000 in
lemma d_179 : Q 179 := iff_of_false (fun h => two 179 19 1 0 0 0 0 11 1 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_180 : Q 180 := iff_of_false (fun h => two 180 9 4 0 0 0 0 1 4 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_181 : Q 181 := iff_of_true ⟨by norm_num, one 181 7 0 0 1 0 0 (by norm_num) (by norm_num)
    (by decide)⟩ (by decide)
set_option maxRecDepth 100000 in
lemma d_182 : Q 182 := iff_of_false (fun h => two 182 16 2 0 0 0 0 8 2 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_183 : Q 183 := iff_of_true ⟨by norm_num, one 183 6 5 0 0 0 0 (by norm_num) (by norm_num)
    (by decide)⟩ (by decide)
set_option maxRecDepth 100000 in
lemma d_184 : Q 184 := iff_of_false (fun h => two 184 23 0 0 0 0 0 15 0 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_185 : Q 185 := iff_of_false (fun h => two 185 13 3 0 0 0 0 5 3 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_186 : Q 186 := iff_of_true ⟨by norm_num, one 186 3 6 0 0 0 0 (by norm_num) (by norm_num)
    (by decide)⟩ (by decide)
set_option maxRecDepth 100000 in
lemma d_187 : Q 187 := iff_of_false (fun h => two 187 20 1 0 0 0 0 12 1 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_188 : Q 188 := iff_of_false (fun h => two 188 10 4 0 0 0 0 2 4 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_189 : Q 189 := iff_of_false (fun h => two 189 0 7 0 0 0 0 8 0 0 1 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_190 : Q 190 := iff_of_false (fun h => two 190 17 2 0 0 0 0 9 2 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_191 : Q 191 := iff_of_true ⟨by norm_num, one 191 7 5 0 0 0 0 (by norm_num) (by norm_num)
    (by decide)⟩ (by decide)
set_option maxRecDepth 100000 in
lemma d_192 : Q 192 := iff_of_false (fun h => two 192 24 0 0 0 0 0 16 0 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_193 : Q 193 := iff_of_false (fun h => two 193 14 3 0 0 0 0 6 3 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_194 : Q 194 := iff_of_true ⟨by norm_num, one 194 4 6 0 0 0 0 (by norm_num) (by norm_num)
    (by decide)⟩ (by decide)
set_option maxRecDepth 100000 in
lemma d_195 : Q 195 := iff_of_false (fun h => two 195 21 1 0 0 0 0 13 1 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_196 : Q 196 := iff_of_false (fun h => two 196 11 4 0 0 0 0 3 4 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_197 : Q 197 := iff_of_false (fun h => two 197 1 7 0 0 0 0 9 0 0 1 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_198 : Q 198 := iff_of_false (fun h => two 198 18 2 0 0 0 0 10 2 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_199 : Q 199 := iff_of_false (fun h => two 199 8 5 0 0 0 0 0 5 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_200 : Q 200 := iff_of_false (fun h => two 200 25 0 0 0 0 0 17 0 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_201 : Q 201 := iff_of_false (fun h => two 201 15 3 0 0 0 0 7 3 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_202 : Q 202 := iff_of_true ⟨by norm_num, one 202 5 6 0 0 0 0 (by norm_num) (by norm_num)
    (by decide)⟩ (by decide)
set_option maxRecDepth 100000 in
lemma d_203 : Q 203 := iff_of_false (fun h => two 203 22 1 0 0 0 0 14 1 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_204 : Q 204 := iff_of_false (fun h => two 204 12 4 0 0 0 0 4 4 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_205 : Q 205 := iff_of_false (fun h => two 205 2 7 0 0 0 0 10 0 0 1 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_206 : Q 206 := iff_of_false (fun h => two 206 19 2 0 0 0 0 11 2 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_207 : Q 207 := iff_of_false (fun h => two 207 9 5 0 0 0 0 1 5 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_208 : Q 208 := iff_of_false (fun h => two 208 26 0 0 0 0 0 18 0 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_209 : Q 209 := iff_of_false (fun h => two 209 16 3 0 0 0 0 8 3 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_210 : Q 210 := iff_of_true ⟨by norm_num, one 210 6 6 0 0 0 0 (by norm_num) (by norm_num)
    (by decide)⟩ (by decide)
set_option maxRecDepth 100000 in
lemma d_211 : Q 211 := iff_of_false (fun h => two 211 23 1 0 0 0 0 15 1 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_212 : Q 212 := iff_of_false (fun h => two 212 13 4 0 0 0 0 5 4 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_213 : Q 213 := iff_of_false (fun h => two 213 3 7 0 0 0 0 11 0 0 1 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_214 : Q 214 := iff_of_false (fun h => two 214 20 2 0 0 0 0 12 2 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_215 : Q 215 := iff_of_false (fun h => two 215 10 5 0 0 0 0 2 5 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_216 : Q 216 := iff_of_false (fun h => two 216 27 0 0 0 0 0 0 8 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_217 : Q 217 := iff_of_false (fun h => two 217 17 3 0 0 0 0 9 3 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_218 : Q 218 := iff_of_true ⟨by norm_num, one 218 7 6 0 0 0 0 (by norm_num) (by norm_num)
    (by decide)⟩ (by decide)
set_option maxRecDepth 100000 in
lemma d_219 : Q 219 := iff_of_false (fun h => two 219 24 1 0 0 0 0 16 1 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_220 : Q 220 := iff_of_false (fun h => two 220 14 4 0 0 0 0 6 4 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_221 : Q 221 := iff_of_false (fun h => two 221 4 7 0 0 0 0 12 0 0 1 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_222 : Q 222 := iff_of_false (fun h => two 222 21 2 0 0 0 0 13 2 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_223 : Q 223 := iff_of_false (fun h => two 223 11 5 0 0 0 0 3 5 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_224 : Q 224 := iff_of_false (fun h => two 224 28 0 0 0 0 0 1 8 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_225 : Q 225 := iff_of_false (fun h => two 225 18 3 0 0 0 0 10 3 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_226 : Q 226 := iff_of_false (fun h => two 226 8 6 0 0 0 0 0 6 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_227 : Q 227 := iff_of_false (fun h => two 227 25 1 0 0 0 0 17 1 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_228 : Q 228 := iff_of_false (fun h => two 228 15 4 0 0 0 0 7 4 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_229 : Q 229 := iff_of_false (fun h => two 229 5 7 0 0 0 0 13 0 0 1 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_230 : Q 230 := iff_of_false (fun h => two 230 22 2 0 0 0 0 14 2 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_231 : Q 231 := iff_of_false (fun h => two 231 12 5 0 0 0 0 4 5 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_232 : Q 232 := iff_of_false (fun h => two 232 29 0 0 0 0 0 2 8 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_233 : Q 233 := iff_of_false (fun h => two 233 19 3 0 0 0 0 11 3 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_234 : Q 234 := iff_of_false (fun h => two 234 9 6 0 0 0 0 1 6 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_235 : Q 235 := iff_of_false (fun h => two 235 26 1 0 0 0 0 18 1 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_236 : Q 236 := iff_of_false (fun h => two 236 16 4 0 0 0 0 8 4 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_237 : Q 237 := iff_of_false (fun h => two 237 6 7 0 0 0 0 14 0 0 1 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_238 : Q 238 := iff_of_false (fun h => two 238 23 2 0 0 0 0 15 2 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_239 : Q 239 := iff_of_false (fun h => two 239 13 5 0 0 0 0 5 5 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_240 : Q 240 := iff_of_false (fun h => two 240 30 0 0 0 0 0 3 8 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_241 : Q 241 := iff_of_false (fun h => two 241 20 3 0 0 0 0 12 3 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_242 : Q 242 := iff_of_false (fun h => two 242 10 6 0 0 0 0 2 6 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_243 : Q 243 := iff_of_false (fun h => two 243 27 1 0 0 0 0 0 9 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_244 : Q 244 := iff_of_false (fun h => two 244 17 4 0 0 0 0 9 4 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_245 : Q 245 := iff_of_false (fun h => two 245 7 7 0 0 0 0 15 0 0 1 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_246 : Q 246 := iff_of_false (fun h => two 246 24 2 0 0 0 0 16 2 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_247 : Q 247 := iff_of_false (fun h => two 247 14 5 0 0 0 0 6 5 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_248 : Q 248 := iff_of_false (fun h => two 248 31 0 0 0 0 0 4 8 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_249 : Q 249 := iff_of_false (fun h => two 249 21 3 0 0 0 0 13 3 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_250 : Q 250 := iff_of_false (fun h => two 250 11 6 0 0 0 0 3 6 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_251 : Q 251 := iff_of_false (fun h => two 251 28 1 0 0 0 0 1 9 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_252 : Q 252 := iff_of_false (fun h => two 252 18 4 0 0 0 0 10 4 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_253 : Q 253 := iff_of_false (fun h => two 253 8 7 0 0 0 0 0 7 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_254 : Q 254 := iff_of_false (fun h => two 254 25 2 0 0 0 0 17 2 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_255 : Q 255 := iff_of_false (fun h => two 255 15 5 0 0 0 0 7 5 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_256 : Q 256 := iff_of_false (fun h => two 256 32 0 0 0 0 0 5 8 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_257 : Q 257 := iff_of_false (fun h => two 257 22 3 0 0 0 0 14 3 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_258 : Q 258 := iff_of_false (fun h => two 258 12 6 0 0 0 0 4 6 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_259 : Q 259 := iff_of_false (fun h => two 259 29 1 0 0 0 0 2 9 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_260 : Q 260 := iff_of_false (fun h => two 260 19 4 0 0 0 0 11 4 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_261 : Q 261 := iff_of_false (fun h => two 261 9 7 0 0 0 0 1 7 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_262 : Q 262 := iff_of_false (fun h => two 262 26 2 0 0 0 0 18 2 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_263 : Q 263 := iff_of_false (fun h => two 263 16 5 0 0 0 0 8 5 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_264 : Q 264 := iff_of_false (fun h => two 264 33 0 0 0 0 0 6 8 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_265 : Q 265 := iff_of_false (fun h => two 265 23 3 0 0 0 0 15 3 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_266 : Q 266 := iff_of_false (fun h => two 266 13 6 0 0 0 0 5 6 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_267 : Q 267 := iff_of_false (fun h => two 267 30 1 0 0 0 0 3 9 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_268 : Q 268 := iff_of_false (fun h => two 268 20 4 0 0 0 0 12 4 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_269 : Q 269 := iff_of_false (fun h => two 269 10 7 0 0 0 0 2 7 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_270 : Q 270 := iff_of_false (fun h => two 270 27 2 0 0 0 0 0 10 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_271 : Q 271 := iff_of_false (fun h => two 271 17 5 0 0 0 0 9 5 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_272 : Q 272 := iff_of_false (fun h => two 272 34 0 0 0 0 0 7 8 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_273 : Q 273 := iff_of_false (fun h => two 273 24 3 0 0 0 0 16 3 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_274 : Q 274 := iff_of_false (fun h => two 274 14 6 0 0 0 0 6 6 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_275 : Q 275 := iff_of_false (fun h => two 275 31 1 0 0 0 0 4 9 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_276 : Q 276 := iff_of_false (fun h => two 276 21 4 0 0 0 0 13 4 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_277 : Q 277 := iff_of_false (fun h => two 277 11 7 0 0 0 0 3 7 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_278 : Q 278 := iff_of_false (fun h => two 278 28 2 0 0 0 0 1 10 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_279 : Q 279 := iff_of_false (fun h => two 279 18 5 0 0 0 0 10 5 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_280 : Q 280 := iff_of_false (fun h => two 280 35 0 0 0 0 0 8 8 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_281 : Q 281 := iff_of_false (fun h => two 281 25 3 0 0 0 0 17 3 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_282 : Q 282 := iff_of_false (fun h => two 282 15 6 0 0 0 0 7 6 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_283 : Q 283 := iff_of_false (fun h => two 283 32 1 0 0 0 0 5 9 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_284 : Q 284 := iff_of_false (fun h => two 284 22 4 0 0 0 0 14 4 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_285 : Q 285 := iff_of_false (fun h => two 285 12 7 0 0 0 0 4 7 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_286 : Q 286 := iff_of_false (fun h => two 286 29 2 0 0 0 0 2 10 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_287 : Q 287 := iff_of_false (fun h => two 287 19 5 0 0 0 0 11 5 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_288 : Q 288 := iff_of_false (fun h => two 288 36 0 0 0 0 0 9 8 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_289 : Q 289 := iff_of_false (fun h => two 289 26 3 0 0 0 0 18 3 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_290 : Q 290 := iff_of_false (fun h => two 290 16 6 0 0 0 0 8 6 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_291 : Q 291 := iff_of_false (fun h => two 291 33 1 0 0 0 0 6 9 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_292 : Q 292 := iff_of_false (fun h => two 292 23 4 0 0 0 0 15 4 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_293 : Q 293 := iff_of_false (fun h => two 293 13 7 0 0 0 0 5 7 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_294 : Q 294 := iff_of_false (fun h => two 294 30 2 0 0 0 0 3 10 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_295 : Q 295 := iff_of_false (fun h => two 295 20 5 0 0 0 0 12 5 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_296 : Q 296 := iff_of_false (fun h => two 296 37 0 0 0 0 0 10 8 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_297 : Q 297 := iff_of_false (fun h => two 297 27 3 0 0 0 0 0 11 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_298 : Q 298 := iff_of_false (fun h => two 298 17 6 0 0 0 0 9 6 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_299 : Q 299 := iff_of_false (fun h => two 299 34 1 0 0 0 0 7 9 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_300 : Q 300 := iff_of_false (fun h => two 300 24 4 0 0 0 0 16 4 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_301 : Q 301 := iff_of_false (fun h => two 301 14 7 0 0 0 0 6 7 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_302 : Q 302 := iff_of_false (fun h => two 302 31 2 0 0 0 0 4 10 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_303 : Q 303 := iff_of_false (fun h => two 303 21 5 0 0 0 0 13 5 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_304 : Q 304 := iff_of_false (fun h => two 304 38 0 0 0 0 0 11 8 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_305 : Q 305 := iff_of_false (fun h => two 305 28 3 0 0 0 0 1 11 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_306 : Q 306 := iff_of_false (fun h => two 306 18 6 0 0 0 0 10 6 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_307 : Q 307 := iff_of_false (fun h => two 307 35 1 0 0 0 0 8 9 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_308 : Q 308 := iff_of_false (fun h => two 308 25 4 0 0 0 0 17 4 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_309 : Q 309 := iff_of_false (fun h => two 309 15 7 0 0 0 0 7 7 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_310 : Q 310 := iff_of_false (fun h => two 310 32 2 0 0 0 0 5 10 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_311 : Q 311 := iff_of_false (fun h => two 311 22 5 0 0 0 0 14 5 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_312 : Q 312 := iff_of_false (fun h => two 312 39 0 0 0 0 0 12 8 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_313 : Q 313 := iff_of_false (fun h => two 313 29 3 0 0 0 0 2 11 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_314 : Q 314 := iff_of_false (fun h => two 314 19 6 0 0 0 0 11 6 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_315 : Q 315 := iff_of_false (fun h => two 315 36 1 0 0 0 0 9 9 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_316 : Q 316 := iff_of_false (fun h => two 316 26 4 0 0 0 0 18 4 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_317 : Q 317 := iff_of_false (fun h => two 317 16 7 0 0 0 0 8 7 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_318 : Q 318 := iff_of_false (fun h => two 318 33 2 0 0 0 0 6 10 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_319 : Q 319 := iff_of_false (fun h => two 319 23 5 0 0 0 0 15 5 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_320 : Q 320 := iff_of_false (fun h => two 320 40 0 0 0 0 0 13 8 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_321 : Q 321 := iff_of_false (fun h => two 321 30 3 0 0 0 0 3 11 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_322 : Q 322 := iff_of_false (fun h => two 322 20 6 0 0 0 0 12 6 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_323 : Q 323 := iff_of_false (fun h => two 323 37 1 0 0 0 0 10 9 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_324 : Q 324 := iff_of_false (fun h => two 324 27 4 0 0 0 0 0 12 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_325 : Q 325 := iff_of_false (fun h => two 325 17 7 0 0 0 0 9 7 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_326 : Q 326 := iff_of_false (fun h => two 326 34 2 0 0 0 0 7 10 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_327 : Q 327 := iff_of_false (fun h => two 327 24 5 0 0 0 0 16 5 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_328 : Q 328 := iff_of_false (fun h => two 328 41 0 0 0 0 0 14 8 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_329 : Q 329 := iff_of_false (fun h => two 329 31 3 0 0 0 0 4 11 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_330 : Q 330 := iff_of_false (fun h => two 330 21 6 0 0 0 0 13 6 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_331 : Q 331 := iff_of_false (fun h => two 331 38 1 0 0 0 0 11 9 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_332 : Q 332 := iff_of_false (fun h => two 332 28 4 0 0 0 0 1 12 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_333 : Q 333 := iff_of_false (fun h => two 333 18 7 0 0 0 0 10 7 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_334 : Q 334 := iff_of_false (fun h => two 334 35 2 0 0 0 0 8 10 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_335 : Q 335 := iff_of_false (fun h => two 335 25 5 0 0 0 0 17 5 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_336 : Q 336 := iff_of_false (fun h => two 336 42 0 0 0 0 0 15 8 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_337 : Q 337 := iff_of_false (fun h => two 337 32 3 0 0 0 0 5 11 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_338 : Q 338 := iff_of_false (fun h => two 338 22 6 0 0 0 0 14 6 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_339 : Q 339 := iff_of_false (fun h => two 339 39 1 0 0 0 0 12 9 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_340 : Q 340 := iff_of_false (fun h => two 340 29 4 0 0 0 0 2 12 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_341 : Q 341 := iff_of_false (fun h => two 341 19 7 0 0 0 0 11 7 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_342 : Q 342 := iff_of_false (fun h => two 342 36 2 0 0 0 0 9 10 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_343 : Q 343 := iff_of_false (fun h => two 343 26 5 0 0 0 0 18 5 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_344 : Q 344 := iff_of_false (fun h => two 344 43 0 0 0 0 0 16 8 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_345 : Q 345 := iff_of_false (fun h => two 345 33 3 0 0 0 0 6 11 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_346 : Q 346 := iff_of_false (fun h => two 346 23 6 0 0 0 0 15 6 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_347 : Q 347 := iff_of_false (fun h => two 347 40 1 0 0 0 0 13 9 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_348 : Q 348 := iff_of_false (fun h => two 348 30 4 0 0 0 0 3 12 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_349 : Q 349 := iff_of_false (fun h => two 349 20 7 0 0 0 0 12 7 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_350 : Q 350 := iff_of_false (fun h => two 350 37 2 0 0 0 0 10 10 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_351 : Q 351 := iff_of_false (fun h => two 351 27 5 0 0 0 0 0 13 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_352 : Q 352 := iff_of_false (fun h => two 352 44 0 0 0 0 0 17 8 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_353 : Q 353 := iff_of_false (fun h => two 353 34 3 0 0 0 0 7 11 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_354 : Q 354 := iff_of_false (fun h => two 354 24 6 0 0 0 0 16 6 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_355 : Q 355 := iff_of_false (fun h => two 355 41 1 0 0 0 0 14 9 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_356 : Q 356 := iff_of_false (fun h => two 356 31 4 0 0 0 0 4 12 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_357 : Q 357 := iff_of_false (fun h => two 357 21 7 0 0 0 0 13 7 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_358 : Q 358 := iff_of_false (fun h => two 358 38 2 0 0 0 0 11 10 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_359 : Q 359 := iff_of_false (fun h => two 359 28 5 0 0 0 0 1 13 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_360 : Q 360 := iff_of_false (fun h => two 360 45 0 0 0 0 0 18 8 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_361 : Q 361 := iff_of_false (fun h => two 361 35 3 0 0 0 0 8 11 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_362 : Q 362 := iff_of_false (fun h => two 362 25 6 0 0 0 0 17 6 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_363 : Q 363 := iff_of_false (fun h => two 363 42 1 0 0 0 0 15 9 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_364 : Q 364 := iff_of_false (fun h => two 364 32 4 0 0 0 0 5 12 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_365 : Q 365 := iff_of_false (fun h => two 365 22 7 0 0 0 0 14 7 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_366 : Q 366 := iff_of_false (fun h => two 366 39 2 0 0 0 0 12 10 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_367 : Q 367 := iff_of_false (fun h => two 367 29 5 0 0 0 0 2 13 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_368 : Q 368 := iff_of_false (fun h => two 368 46 0 0 0 0 0 19 8 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_369 : Q 369 := iff_of_false (fun h => two 369 36 3 0 0 0 0 9 11 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_370 : Q 370 := iff_of_false (fun h => two 370 26 6 0 0 0 0 18 6 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_371 : Q 371 := iff_of_false (fun h => two 371 43 1 0 0 0 0 16 9 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_372 : Q 372 := iff_of_false (fun h => two 372 33 4 0 0 0 0 6 12 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_373 : Q 373 := iff_of_false (fun h => two 373 23 7 0 0 0 0 15 7 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_374 : Q 374 := iff_of_false (fun h => two 374 40 2 0 0 0 0 13 10 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_375 : Q 375 := iff_of_false (fun h => two 375 30 5 0 0 0 0 3 13 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_376 : Q 376 := iff_of_false (fun h => two 376 47 0 0 0 0 0 20 8 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_377 : Q 377 := iff_of_false (fun h => two 377 37 3 0 0 0 0 10 11 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_378 : Q 378 := iff_of_false (fun h => two 378 27 6 0 0 0 0 0 14 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_379 : Q 379 := iff_of_false (fun h => two 379 44 1 0 0 0 0 17 9 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_380 : Q 380 := iff_of_false (fun h => two 380 34 4 0 0 0 0 7 12 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_381 : Q 381 := iff_of_false (fun h => two 381 24 7 0 0 0 0 16 7 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_382 : Q 382 := iff_of_false (fun h => two 382 41 2 0 0 0 0 14 10 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_383 : Q 383 := iff_of_false (fun h => two 383 31 5 0 0 0 0 4 13 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_384 : Q 384 := iff_of_false (fun h => two 384 48 0 0 0 0 0 21 8 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_385 : Q 385 := iff_of_false (fun h => two 385 38 3 0 0 0 0 11 11 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_386 : Q 386 := iff_of_false (fun h => two 386 28 6 0 0 0 0 1 14 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_387 : Q 387 := iff_of_false (fun h => two 387 45 1 0 0 0 0 18 9 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_388 : Q 388 := iff_of_false (fun h => two 388 35 4 0 0 0 0 8 12 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_389 : Q 389 := iff_of_false (fun h => two 389 25 7 0 0 0 0 17 7 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_390 : Q 390 := iff_of_false (fun h => two 390 42 2 0 0 0 0 15 10 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_391 : Q 391 := iff_of_false (fun h => two 391 32 5 0 0 0 0 5 13 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_392 : Q 392 := iff_of_false (fun h => two 392 49 0 0 0 0 0 22 8 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_393 : Q 393 := iff_of_false (fun h => two 393 39 3 0 0 0 0 12 11 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_394 : Q 394 := iff_of_false (fun h => two 394 29 6 0 0 0 0 2 14 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_395 : Q 395 := iff_of_false (fun h => two 395 46 1 0 0 0 0 19 9 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_396 : Q 396 := iff_of_false (fun h => two 396 36 4 0 0 0 0 9 12 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_397 : Q 397 := iff_of_false (fun h => two 397 26 7 0 0 0 0 18 7 1 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_398 : Q 398 := iff_of_false (fun h => two 398 43 2 0 0 0 0 16 10 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_399 : Q 399 := iff_of_false (fun h => two 399 33 5 0 0 0 0 6 13 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_400 : Q 400 := iff_of_false (fun h => two 400 50 0 0 0 0 0 23 8 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_401 : Q 401 := iff_of_false (fun h => two 401 40 3 0 0 0 0 13 11 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_402 : Q 402 := iff_of_false (fun h => two 402 30 6 0 0 0 0 3 14 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_403 : Q 403 := iff_of_false (fun h => two 403 47 1 0 0 0 0 20 9 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma d_404 : Q 404 := iff_of_false (fun h => two 404 37 4 0 0 0 0 10 12 0 0 0 0 (by norm_num) (by norm_num)
    (by decide) h.2) (by decide)
set_option maxRecDepth 100000 in
lemma up_27 : ∀ n < 27, Q n := (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step base d_0) d_1) d_2) d_3) d_4) d_5) d_6) d_7) d_8) d_9) d_10) d_11) d_12) d_13) d_14) d_15) d_16) d_17) d_18) d_19) d_20) d_21) d_22) d_23) d_24) d_25) d_26)
set_option maxRecDepth 100000 in
lemma up_54 : ∀ n < 54, Q n := (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step up_27 d_27) d_28) d_29) d_30) d_31) d_32) d_33) d_34) d_35) d_36) d_37) d_38) d_39) d_40) d_41) d_42) d_43) d_44) d_45) d_46) d_47) d_48) d_49) d_50) d_51) d_52) d_53)
set_option maxRecDepth 100000 in
lemma up_81 : ∀ n < 81, Q n := (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step up_54 d_54) d_55) d_56) d_57) d_58) d_59) d_60) d_61) d_62) d_63) d_64) d_65) d_66) d_67) d_68) d_69) d_70) d_71) d_72) d_73) d_74) d_75) d_76) d_77) d_78) d_79) d_80)
set_option maxRecDepth 100000 in
lemma up_108 : ∀ n < 108, Q n := (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step up_81 d_81) d_82) d_83) d_84) d_85) d_86) d_87) d_88) d_89) d_90) d_91) d_92) d_93) d_94) d_95) d_96) d_97) d_98) d_99) d_100) d_101) d_102) d_103) d_104) d_105) d_106) d_107)
set_option maxRecDepth 100000 in
lemma up_135 : ∀ n < 135, Q n := (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step up_108 d_108) d_109) d_110) d_111) d_112) d_113) d_114) d_115) d_116) d_117) d_118) d_119) d_120) d_121) d_122) d_123) d_124) d_125) d_126) d_127) d_128) d_129) d_130) d_131) d_132) d_133) d_134)
set_option maxRecDepth 100000 in
lemma up_162 : ∀ n < 162, Q n := (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step up_135 d_135) d_136) d_137) d_138) d_139) d_140) d_141) d_142) d_143) d_144) d_145) d_146) d_147) d_148) d_149) d_150) d_151) d_152) d_153) d_154) d_155) d_156) d_157) d_158) d_159) d_160) d_161)
set_option maxRecDepth 100000 in
lemma up_189 : ∀ n < 189, Q n := (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step up_162 d_162) d_163) d_164) d_165) d_166) d_167) d_168) d_169) d_170) d_171) d_172) d_173) d_174) d_175) d_176) d_177) d_178) d_179) d_180) d_181) d_182) d_183) d_184) d_185) d_186) d_187) d_188)
set_option maxRecDepth 100000 in
lemma up_216 : ∀ n < 216, Q n := (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step up_189 d_189) d_190) d_191) d_192) d_193) d_194) d_195) d_196) d_197) d_198) d_199) d_200) d_201) d_202) d_203) d_204) d_205) d_206) d_207) d_208) d_209) d_210) d_211) d_212) d_213) d_214) d_215)
set_option maxRecDepth 100000 in
lemma up_243 : ∀ n < 243, Q n := (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step up_216 d_216) d_217) d_218) d_219) d_220) d_221) d_222) d_223) d_224) d_225) d_226) d_227) d_228) d_229) d_230) d_231) d_232) d_233) d_234) d_235) d_236) d_237) d_238) d_239) d_240) d_241) d_242)
set_option maxRecDepth 100000 in
lemma up_270 : ∀ n < 270, Q n := (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step up_243 d_243) d_244) d_245) d_246) d_247) d_248) d_249) d_250) d_251) d_252) d_253) d_254) d_255) d_256) d_257) d_258) d_259) d_260) d_261) d_262) d_263) d_264) d_265) d_266) d_267) d_268) d_269)
set_option maxRecDepth 100000 in
lemma up_297 : ∀ n < 297, Q n := (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step up_270 d_270) d_271) d_272) d_273) d_274) d_275) d_276) d_277) d_278) d_279) d_280) d_281) d_282) d_283) d_284) d_285) d_286) d_287) d_288) d_289) d_290) d_291) d_292) d_293) d_294) d_295) d_296)
set_option maxRecDepth 100000 in
lemma up_324 : ∀ n < 324, Q n := (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step up_297 d_297) d_298) d_299) d_300) d_301) d_302) d_303) d_304) d_305) d_306) d_307) d_308) d_309) d_310) d_311) d_312) d_313) d_314) d_315) d_316) d_317) d_318) d_319) d_320) d_321) d_322) d_323)
set_option maxRecDepth 100000 in
lemma up_351 : ∀ n < 351, Q n := (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step up_324 d_324) d_325) d_326) d_327) d_328) d_329) d_330) d_331) d_332) d_333) d_334) d_335) d_336) d_337) d_338) d_339) d_340) d_341) d_342) d_343) d_344) d_345) d_346) d_347) d_348) d_349) d_350)
set_option maxRecDepth 100000 in
lemma up_378 : ∀ n < 378, Q n := (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step up_351 d_351) d_352) d_353) d_354) d_355) d_356) d_357) d_358) d_359) d_360) d_361) d_362) d_363) d_364) d_365) d_366) d_367) d_368) d_369) d_370) d_371) d_372) d_373) d_374) d_375) d_376) d_377)
set_option maxRecDepth 100000 in
lemma up_405 : ∀ n < 405, Q n := (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step (step up_378 d_378) d_379) d_380) d_381) d_382) d_383) d_384) d_385) d_386) d_387) d_388) d_389) d_390) d_391) d_392) d_393) d_394) d_395) d_396) d_397) d_398) d_399) d_400) d_401) d_402) d_403) d_404)

set_option maxRecDepth 100000 in
lemma set_eq : {n : ℕ | 0 < n ∧ numCubePartitions n = 1} = ↑L := by
  ext n
  simp only [Set.mem_setOf_eq, Finset.mem_coe]
  by_cases hn : n < 405
  · exact up_405 n hn
  · have hL : ∀ x ∈ L, x ≤ 218 := by decide
    constructor
    · intro h; exact absurd h.2 (bound n (by omega))
    · intro h; have := hL n h; omega

end KB1A078130C2

set_option maxRecDepth 100000 in
open KB1A078130C2 OMA.S_oeis_a078130_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a078130_c2.main := by
  have hfun : (fun n => 0 < n ∧ numCubePartitions n = 1) = (fun n => n ∈ L) := by
    funext n
    have := congrArg (n ∈ ·) set_eq
    simpa using this
  refine ⟨part_i, ?_, ?_, ?_⟩
  · rw [set_eq, Set.ncard_coe_finset]; decide
  · rw [hfun]
    have h := Nat.nth_count (p := fun n => n ∈ L) (n := 218) (by decide)
    have hc : Nat.count (fun n => n ∈ L) 218 = 62 := by
      rw [Nat.count_eq_card_filter_range]; decide
    rw [hc] at h
    exact h
  · intro n hn
    rw [set_eq] at hn
    have hL : ∀ x ∈ L, x ≤ 218 := by decide
    exact hL n hn
