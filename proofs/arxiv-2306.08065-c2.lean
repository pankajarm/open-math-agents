import OMAStatements.S_arxiv_2306_08065_c2
import Mathlib

/-!
# Proof of descent tops and descent bottoms on 231-, 312-, 3142-, 3241-, and 4132-avoiders

Credits:
- Parent statement on main: statements/arxiv-2306.08065.lean by @marcusbuffett (PR #54359, commit e18ad6d811)
- Parent proof on main: first solved by @marcusbuffett (PR #55473, commit db7901abdf);
  shortened on main by @hafidh561 (PR #171177, commit a733ca0e67)
- Corrected edition and 4-letter bijection proof: @pankajarm

References:
- Alexander Burstein, Distribution of sets of descent tops and descent bottoms on restricted
  permutations, arXiv:2306.08065 / DMTCS 26:1 (2025), #8.
- R. D. P. Zhou, Y. Zang, and S. H. F. Yan, Further refinements of Wilf-equivalence for patterns
  of length 4, J. Combin. Theory Ser. A 204 (2024), 105863.

Overview:
1. Conjunct 1 (`231` vs `312`): proved by the maximal decreasing-run rearrangement bijection
   preserved from the parent proof on `main`.
2. Conjunct 2 (`3142` vs `3241`): proved via the explicit recursive block-sorting bijection
   `Φ = S_1 ∘ ... ∘ S_n` and its two-sided inverse `Ψ = R_1 ∘ ... ∘ R_n` (Zhou, Zang, Yan 2024).
   Each elementary operation `blockOp i asc` splits the suffix after `i` into maximal alternating
   blocks of entries `< i` and `> i` and sorts the `(< i)` blocks by their first entry while
   keeping every `(> i)` block fixed, preserving `Perm`, `descentTops`, `descentBottoms`,
   `ascentTops`, and the `k`-skeleton for `i ≤ k`. Two-sided invertibility is proved directly by
   descending induction on the `k`-skeleton.
3. Conjunct 3 (`3142` vs `4132`): deduced from Conjunct 2 by the reverse-complement involution
   `x ↦ n + 1 - x` followed by reversal, which preserves `3142`-avoidance, exchanges
   `3241`-avoidance with `4132`-avoidance, and swaps `descentTops` and `descentBottoms`.
-/

open OMA.S_arxiv_2306_08065_c2 List

namespace Arxiv230608065

/-- First entry of a list. -/
def hd : List ℕ → ℕ
  | [] => 0
  | a :: _ => a

/-- Last entry of a list. -/
def lD : List ℕ → ℕ
  | [] => 0
  | [a] => a
  | _ :: b :: t => lD (b :: t)

/-- A run: a nonempty strictly decreasing list. -/
def Run (R : List ℕ) : Prop := R ≠ [] ∧ R.Pairwise (· > ·)

/-- Consecutive rs meet in a non-descent. -/
def Jn : List (List ℕ) → Prop
  | R :: S :: rest => lD R ≤ hd S ∧ Jn (S :: rest)
  | _ => True

/-- One step of the decomposition into maximal decreasing rs. -/
def step (a : ℕ) : List (List ℕ) → List (List ℕ)
  | [] => [[a]]
  | [] :: rest => [a] :: [] :: rest
  | (b :: S) :: rest => if b < a then (a :: b :: S) :: rest else [a] :: (b :: S) :: rest

/-- The maximal decreasing rs of a list. -/
def rs : List ℕ → List (List ℕ)
  | [] => []
  | a :: l => step a (rs l)

lemma hd_mem {R : List ℕ} (h : R ≠ []) : hd R ∈ R := by
  cases R with
  | nil => exact absurd rfl h
  | cons a t => simp [hd]

lemma lastD_mem : ∀ {R : List ℕ}, R ≠ [] → lD R ∈ R
  | [], h => absurd rfl h
  | [a], _ => by simp [lD]
  | a :: b :: t, _ => by
    have := lastD_mem (R := b :: t) (by simp)
    simp only [lD] at this ⊢
    exact mem_cons_of_mem a this

lemma le_hd {R : List ℕ} (hR : R.Pairwise (· > ·)) {x : ℕ} (hx : x ∈ R) : x ≤ hd R := by
  cases R with
  | nil => simp at hx
  | cons a t =>
    simp only [hd]
    rcases mem_cons.1 hx with rfl | h
    · exact le_rfl
    · exact le_of_lt ((pairwise_cons.1 hR).1 x h)

lemma lastD_le : ∀ {R : List ℕ}, R.Pairwise (· > ·) → ∀ {x : ℕ}, x ∈ R → lD R ≤ x
  | [], _, _, hx => by simp at hx
  | [a], _, x, hx => by simp [lD] at hx ⊢; omega
  | a :: b :: t, hR, x, hx => by
    have ih : ∀ {y : ℕ}, y ∈ b :: t → lD (b :: t) ≤ y := fun hy => lastD_le (pairwise_cons.1 hR).2 hy
    simp only [lD]
    rcases mem_cons.1 hx with rfl | h
    · have h1 : lD (b :: t) ≤ b := ih (by simp)
      have h2 : b < x := (pairwise_cons.1 hR).1 b (by simp)
      omega
    · exact ih h

lemma sub_hd {R : List ℕ} {x : ℕ} (hx : x ∈ R) (hne : x ≠ hd R) : [hd R, x] <+ R := by
  cases R with
  | nil => simp at hx
  | cons a t =>
    simp only [hd] at hne ⊢
    rcases mem_cons.1 hx with rfl | h
    · exact absurd rfl hne
    · exact Sublist.cons_cons a (singleton_sublist.2 h)

lemma sub_lastD : ∀ {R : List ℕ} {x : ℕ}, x ∈ R → x ≠ lD R → [x, lD R] <+ R
  | [], _, hx, _ => by simp at hx
  | [a], x, hx, hne => by simp [lD] at hx hne; exact absurd hx hne
  | a :: b :: t, x, hx, hne => by
    simp only [lD] at hne ⊢
    rcases mem_cons.1 hx with rfl | h
    · exact Sublist.cons_cons x (singleton_sublist.2 (lastD_mem (by simp)))
    · exact Sublist.cons a (sub_lastD h hne)

lemma lastD_le_hd {R : List ℕ} (hR : Run R) : lD R ≤ hd R :=
  le_hd hR.2 (lastD_mem hR.1)

/-- The rs of a list are rs, they meet in non-descents, and they concatenate to the list. -/
lemma runs_spec : ∀ l : List ℕ,
    (∀ R ∈ rs l, Run R) ∧ Jn (rs l) ∧ (rs l).flatten = l
  | [] => by simp [rs, Jn]
  | a :: l => by
    obtain ⟨h1, h2, h3⟩ := runs_spec l
    simp only [rs]
    generalize rs l = L at h1 h2 h3
    match L, h1, h2, h3 with
    | [], _, _, h3 =>
      simp at h3
      subst h3
      refine ⟨?_, ?_, ?_⟩
      · intro R hR
        simp [step] at hR
        subst hR
        exact ⟨by simp, by simp⟩
      · simp [step, Jn]
      · simp [step]
    | [] :: rest, h1, _, _ =>
      exact absurd rfl (h1 [] (by simp)).1
    | (b :: S) :: rest, h1, h2, h3 =>
      have hb : Run (b :: S) := h1 _ (by simp)
      simp only [step]
      split_ifs with hba
      · refine ⟨?_, ?_, ?_⟩
        · intro R hR
          rcases mem_cons.1 hR with rfl | hR
          · refine ⟨by simp, ?_⟩
            refine pairwise_cons.2 ⟨?_, hb.2⟩
            intro y hy
            rcases mem_cons.1 hy with rfl | hy
            · exact hba
            · exact lt_trans ((pairwise_cons.1 hb.2).1 y hy) hba
          · exact h1 R (mem_cons_of_mem _ hR)
        · cases rest with
          | nil => simp [Jn]
          | cons U rest => simpa [Jn, lD] using h2
        · simp at h3 ⊢
          exact h3
      · refine ⟨?_, ?_, ?_⟩
        · intro R hR
          rcases mem_cons.1 hR with rfl | hR
          · exact ⟨by simp, by simp⟩
          · exact h1 R hR
        · refine ⟨?_, h2⟩
          simp only [lD, hd]
          omega
        · simp at h3 ⊢
          exact h3

/-- The decomposition into rs is unique. -/
lemma runs_append (rest : List (List ℕ)) (hrest : rs rest.flatten = rest)
    (hne : ∀ S ∈ rest, S ≠ []) :
    ∀ R : List ℕ, Run R → Jn (R :: rest) → rs (R ++ rest.flatten) = R :: rest
  | [], hR, _ => absurd rfl hR.1
  | [a], _, hJ => by
    simp only [singleton_append, rs, hrest]
    match rest, hne, hJ with
    | [], _, _ => simp [step]
    | [] :: _, hne, _ => exact absurd rfl (hne [] (by simp))
    | (b :: S) :: rest', _, hJ =>
      simp only [Jn, lD, hd] at hJ
      simp only [step]
      rw [if_neg (by omega)]
  | a :: b :: t, hR, hJ => by
    have hR' : Run (b :: t) := ⟨by simp, (pairwise_cons.1 hR.2).2⟩
    have hJ' : Jn ((b :: t) :: rest) := by
      cases rest with
      | nil => simp [Jn]
      | cons U rest => simpa [Jn, lD] using hJ
    have ih := runs_append rest hrest hne (b :: t) hR' hJ'
    have hba : b < a := (pairwise_cons.1 hR.2).1 b (by simp)
    rw [cons_append, rs, ih]
    simp only [step]
    rw [if_pos hba]

lemma runs_flatten : ∀ L : List (List ℕ), (∀ R ∈ L, Run R) → Jn L → rs L.flatten = L
  | [], _, _ => by simp [rs]
  | R :: rest, hR, hJ => by
    have hJ' : Jn rest := by
      cases rest with
      | nil => simp [Jn]
      | cons U rest => exact hJ.2
    have ih := runs_flatten rest (fun S hS => hR S (mem_cons_of_mem _ hS)) hJ'
    rw [flatten_cons]
    exact runs_append rest ih (fun S hS => (hR S (mem_cons_of_mem _ hS)).1) R
      (hR R (by simp)) hJ

/-- A descent of `l`, as an adjacent pair. -/
def Desc (l : List ℕ) (x y : ℕ) : Prop := IsInfix [x, y] l ∧ y < x

lemma pair_prefix_iff {x y a : ℕ} {l : List ℕ} :
    [x, y] <+: a :: l ↔ x = a ∧ l.head? = some y := by
  cases l with
  | nil => simp
  | cons b t => simp [cons_prefix_cons, eq_comm]

/-- The descents of a list are exactly the adjacent pairs inside its rs. -/
lemma desc_runs : ∀ (l : List ℕ) (x y : ℕ), Desc l x y ↔ ∃ R ∈ rs l, [x, y] <:+: R
  | [], x, y => by
    simp [Desc, rs]
  | a :: l, x, y => by
    have ih := desc_runs l x y
    obtain ⟨h1, _, h3⟩ := runs_spec l
    have hD : Desc (a :: l) x y ↔ ((x = a ∧ l.head? = some y) ∧ y < x) ∨ Desc l x y := by
      simp only [Desc, infix_cons_iff, pair_prefix_iff]
      constructor
      · rintro ⟨h | h, hlt⟩
        · exact Or.inl ⟨h, hlt⟩
        · exact Or.inr ⟨h, hlt⟩
      · rintro (⟨h, hlt⟩ | ⟨h, hlt⟩)
        · exact ⟨Or.inl h, hlt⟩
        · exact ⟨Or.inr h, hlt⟩
    rw [hD, ih]
    simp only [rs]
    generalize rs l = L at h1 h3
    match L, h1, h3 with
    | [], _, h3 =>
      simp at h3
      subst h3
      simp [step]
      intro h
      have := h.length_le
      simp at this
    | [] :: rest, h1, _ => exact absurd rfl (h1 [] (by simp)).1
    | (b :: S) :: rest, h1, h3 =>
      have hl : l.head? = some b := by rw [← h3]; simp
      simp only [hl, Option.some.injEq, step]
      split_ifs with hba
      · constructor
        · rintro (⟨⟨rfl, rfl⟩, _⟩ | ⟨R, hR, h⟩)
          · exact ⟨_, mem_cons_self .., infix_cons_iff.2 (Or.inl (pair_prefix_iff.2 ⟨rfl, rfl⟩))⟩
          · rcases mem_cons.1 hR with rfl | hR
            · exact ⟨_, mem_cons_self .., infix_cons h⟩
            · exact ⟨R, mem_cons_of_mem _ hR, h⟩
        · rintro ⟨R, hR, h⟩
          rcases mem_cons.1 hR with rfl | hR
          · rcases infix_cons_iff.1 h with h | h
            · obtain ⟨rfl, h'⟩ := pair_prefix_iff.1 h
              simp at h'
              exact Or.inl ⟨⟨rfl, h'⟩, by omega⟩
            · exact Or.inr ⟨_, mem_cons_self .., h⟩
          · exact Or.inr ⟨R, mem_cons_of_mem _ hR, h⟩
      · constructor
        · rintro (⟨⟨rfl, rfl⟩, h⟩ | ⟨R, hR, h⟩)
          · exact absurd h hba
          · exact ⟨R, mem_cons_of_mem _ hR, h⟩
        · rintro ⟨R, hR, h⟩
          rcases mem_cons.1 hR with rfl | hR
          · have := h.length_le
            simp at this
          · exact Or.inr ⟨R, hR, h⟩


/-- Decreasing rs: all members of a list of lists are rs. -/
def Runs (L : List (List ℕ)) : Prop := ∀ R ∈ L, Run R

lemma split3 {x y z : ℕ} {l1 l2 : List ℕ} (h : [x, y, z] = l1 ++ l2) :
    (l1 = [] ∧ l2 = [x, y, z]) ∨ (l1 = [x] ∧ l2 = [y, z]) ∨ (l1 = [x, y] ∧ l2 = [z]) ∨
      (l1 = [x, y, z] ∧ l2 = []) := by
  rcases l1 with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l1⟩⟩⟩⟩ <;> simp_all

lemma split2 {x y : ℕ} {l1 l2 : List ℕ} (h : [x, y] = l1 ++ l2) :
    (l1 = [] ∧ l2 = [x, y]) ∨ (l1 = [x] ∧ l2 = [y]) ∨ (l1 = [x, y] ∧ l2 = []) := by
  rcases l1 with _ | ⟨a, _ | ⟨b, _ | ⟨c, l1⟩⟩⟩ <;> simp_all

lemma sub3_cons {x y z : ℕ} {R : List ℕ} {L : List (List ℕ)}
    (h : [x, y, z] <+ (R :: L).flatten) :
    [x, y, z] <+ L.flatten ∨ (x ∈ R ∧ [y, z] <+ L.flatten) ∨ ([x, y] <+ R ∧ z ∈ L.flatten) ∨
      [x, y, z] <+ R := by
  rw [flatten_cons, sublist_append_iff] at h
  obtain ⟨l1, l2, heq, h1, h2⟩ := h
  rcases split3 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl h2
  · exact Or.inr (Or.inl ⟨singleton_sublist.1 h1, h2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h1, singleton_sublist.1 h2⟩))
  · exact Or.inr (Or.inr (Or.inr h1))

lemma sub2_cons {x y : ℕ} {R : List ℕ} {L : List (List ℕ)}
    (h : [x, y] <+ (R :: L).flatten) :
    [x, y] <+ L.flatten ∨ (x ∈ R ∧ y ∈ L.flatten) ∨ [x, y] <+ R := by
  rw [flatten_cons, sublist_append_iff] at h
  obtain ⟨l1, l2, heq, h1, h2⟩ := h
  rcases split2 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl h2
  · exact Or.inr (Or.inl ⟨singleton_sublist.1 h1, singleton_sublist.1 h2⟩)
  · exact Or.inr (Or.inr h1)

lemma pair_cons_of_mem {α : Type*} {R S : α} {L : List α} (h : S ∈ L) : [R, S] <+ R :: L :=
  Sublist.cons_cons R (singleton_sublist.2 h)

/-- A pair inside the concatenation lies in one run or in two rs in this order. -/
lemma sub2_flatten {x y : ℕ} : ∀ {L : List (List ℕ)}, [x, y] <+ L.flatten →
    (∃ Q ∈ L, [x, y] <+ Q) ∨ (∃ Q U, [Q, U] <+ L ∧ x ∈ Q ∧ y ∈ U)
  | [], h => by simp at h
  | R :: L, h => by
    rcases sub2_cons h with h | ⟨hx, hy⟩ | h
    · rcases sub2_flatten h with ⟨Q, hQ, h⟩ | ⟨Q, U, hQU, hx, hy⟩
      · exact Or.inl ⟨Q, mem_cons_of_mem _ hQ, h⟩
      · exact Or.inr ⟨Q, U, hQU.cons R, hx, hy⟩
    · obtain ⟨U, hU, hyU⟩ := mem_flatten.1 hy
      exact Or.inr ⟨R, U, pair_cons_of_mem hU, hx, hyU⟩
    · exact Or.inl ⟨R, mem_cons_self .., h⟩

lemma not_sub_lt {R : List ℕ} (hR : R.Pairwise (· > ·)) {x y : ℕ} (h : [x, y] <+ R)
    (hxy : x < y) : False := by
  have := pairwise_iff_forall_sublist.1 hR h
  omega

lemma sub_tail3 {x y z : ℕ} {R : List ℕ} (h : [x, y, z] <+ R) : [y, z] <+ R :=
  (sublist_cons_self x [y, z]).trans h

lemma sub_init3 {x y z : ℕ} {R : List ℕ} (h : [x, y, z] <+ R) : [x, y] <+ R :=
  (Sublist.cons_cons x (Sublist.cons_cons y (nil_sublist [z]))).trans h

/-- Extracting a `312` occurrence `c, a, b` (`a < b < c`) from a concatenation of rs. -/
lemma extract312 {c a b : ℕ} (hab : a < b) : ∀ {L : List (List ℕ)}, Runs L →
    [c, a, b] <+ L.flatten →
    ∃ Q S, [Q, S] <+ L ∧ a ∈ Q ∧ b ∈ S ∧ (c ∈ Q ∨ ∃ P, [P, Q] <+ L ∧ c ∈ P)
  | [], _, h => by simp at h
  | R :: L, hL, h => by
    have hL' : Runs L := fun S hS => hL S (mem_cons_of_mem _ hS)
    have hR := (hL R (mem_cons_self ..)).2
    rcases sub3_cons h with h | ⟨hc, h⟩ | ⟨h, hb⟩ | h
    · obtain ⟨Q, S, hQS, ha, hb, hc⟩ := extract312 hab hL' h
      refine ⟨Q, S, hQS.cons R, ha, hb, ?_⟩
      rcases hc with hc | ⟨P, hPQ, hc⟩
      · exact Or.inl hc
      · exact Or.inr ⟨P, hPQ.cons R, hc⟩
    · rcases sub2_flatten h with ⟨Q, hQ, h⟩ | ⟨Q, U, hQU, ha, hb⟩
      · exact (not_sub_lt (hL' Q hQ).2 h hab).elim
      · exact ⟨Q, U, hQU.cons R, ha, hb, Or.inr ⟨R, pair_cons_of_mem (hQU.subset (by simp)), hc⟩⟩
    · obtain ⟨U, hU, hbU⟩ := mem_flatten.1 hb
      exact ⟨R, U, pair_cons_of_mem hU, h.subset (by simp), hbU, Or.inl (h.subset (by simp))⟩
    · exact (not_sub_lt hR (sub_tail3 h) hab).elim

/-- Extracting a `231` occurrence `x, y, z` (`x < y`) from a concatenation of rs. -/
lemma extract231 {x y z : ℕ} (hxy : x < y) : ∀ {L : List (List ℕ)}, Runs L →
    [x, y, z] <+ L.flatten →
    ∃ S Q, [S, Q] <+ L ∧ x ∈ S ∧ y ∈ Q ∧ (z ∈ Q ∨ ∃ U, [Q, U] <+ L ∧ z ∈ U)
  | [], _, h => by simp at h
  | R :: L, hL, h => by
    have hL' : Runs L := fun S hS => hL S (mem_cons_of_mem _ hS)
    have hR := (hL R (mem_cons_self ..)).2
    rcases sub3_cons h with h | ⟨hx, h⟩ | ⟨h, _⟩ | h
    · obtain ⟨S, Q, hSQ, hx, hy, hz⟩ := extract231 hxy hL' h
      refine ⟨S, Q, hSQ.cons R, hx, hy, ?_⟩
      rcases hz with hz | ⟨U, hQU, hz⟩
      · exact Or.inl hz
      · exact Or.inr ⟨U, hQU.cons R, hz⟩
    · rcases sub2_flatten h with ⟨Q, hQ, h⟩ | ⟨Q, U, hQU, hy, hz⟩
      · exact ⟨R, Q, pair_cons_of_mem hQ, hx, h.subset (by simp), Or.inl (h.subset (by simp))⟩
      · exact ⟨R, Q, pair_cons_of_mem (hQU.subset (by simp)), hx, hy, Or.inr ⟨U, hQU.cons R, hz⟩⟩
    · exact (not_sub_lt hR h hxy).elim
    · exact (not_sub_lt hR (sub_init3 h) hxy).elim

lemma flatten_pair_sub {Q S : List ℕ} {L : List (List ℕ)} (h : [Q, S] <+ L) :
    Q ++ S <+ L.flatten := by
  have := h.flatten
  simpa using this

/-- Building an occurrence from one entry of a run and two entries of a later run. -/
lemma build_1_2 {Q S : List ℕ} {L : List (List ℕ)} (h : [Q, S] <+ L) {x y z : ℕ} (hx : x ∈ Q)
    (hyz : [y, z] <+ S) : [x, y, z] <+ L.flatten := by
  have : [x] ++ [y, z] <+ Q ++ S := (singleton_sublist.2 hx).append hyz
  exact this.trans (flatten_pair_sub h)

/-- Building an occurrence from two entries of a run and one entry of a later run. -/
lemma build_2_1 {Q S : List ℕ} {L : List (List ℕ)} (h : [Q, S] <+ L) {x y z : ℕ}
    (hxy : [x, y] <+ Q) (hz : z ∈ S) : [x, y, z] <+ L.flatten := by
  have : [x, y] ++ [z] <+ Q ++ S := hxy.append (singleton_sublist.2 hz)
  exact this.trans (flatten_pair_sub h)

/-- Entries of two different rs of a list without repetitions are different. -/
lemma ne_of_pair {Q S : List ℕ} {L : List (List ℕ)} (h : [Q, S] <+ L) (hnd : L.flatten.Nodup)
    {u v : ℕ} (hu : u ∈ Q) (hv : v ∈ S) : u ≠ v := by
  have := (nodup_append.1 ((flatten_pair_sub h).nodup hnd)).2.2
  exact this u hu v hv

lemma pair_or {α : Type*} {Q S : α} : ∀ {L : List α}, Q ∈ L → S ∈ L →
    Q = S ∨ [Q, S] <+ L ∨ [S, Q] <+ L
  | [], hQ, _ => by simp at hQ
  | R :: L, hQ, hS => by
    rcases mem_cons.1 hQ with rfl | hQ <;> rcases mem_cons.1 hS with rfl | hS
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (pair_cons_of_mem (by assumption)))
    · exact Or.inr (Or.inr (pair_cons_of_mem (by assumption)))
    · rcases pair_or hQ hS with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (h.cons R))
      · exact Or.inr (Or.inr (h.cons R))

/-- Two lists that are permutations of each other and both sorted for an asymmetric relation
are equal. -/
lemma eq_of_perm_pairwise {α : Type*} {r : α → α → Prop} (hr : ∀ a b, r a b → ¬ r b a) :
    ∀ {l₁ l₂ : List α}, l₁.Perm l₂ → l₁.Pairwise r → l₂.Pairwise r → l₁ = l₂
  | [], l₂, hp, _, _ => (nil_perm.1 hp).symm
  | a :: t₁, [], hp, _, _ => by simpa using hp.length_eq
  | a :: t₁, b :: t₂, hp, h1, h2 => by
    have hab : a = b := by
      by_contra hne
      have hb : b ∈ t₁ := by
        have : b ∈ a :: t₁ := hp.symm.subset (mem_cons_self ..)
        rcases mem_cons.1 this with h | h
        · exact absurd h.symm hne
        · exact h
      have ha : a ∈ t₂ := by
        have : a ∈ b :: t₂ := hp.subset (mem_cons_self ..)
        rcases mem_cons.1 this with h | h
        · exact absurd h hne
        · exact h
      exact hr a b ((pairwise_cons.1 h1).1 b hb) ((pairwise_cons.1 h2).1 a ha)
    subst hab
    rw [eq_of_perm_pairwise hr (Perm.cons_inv hp) (pairwise_cons.1 h1).2
      (pairwise_cons.1 h2).2]

lemma junc_of_pairwise : ∀ {L : List (List ℕ)}, L.Pairwise (fun R S => lD R ≤ hd S) → Jn L
  | [], _ => by simp [Jn]
  | [_], _ => by simp [Jn]
  | R :: S :: rest, h => ⟨(pairwise_cons.1 h).1 S (mem_cons_self ..),
      junc_of_pairwise (pairwise_cons.1 h).2⟩

/-- Sorting rs by their first entry. -/
def sH (L : List (List ℕ)) : List (List ℕ) := L.mergeSort (fun R S => decide (hd R ≤ hd S))

/-- Sorting rs by their last entry. -/
def sT (L : List (List ℕ)) : List (List ℕ) :=
  L.mergeSort (fun R S => decide (lD R ≤ lD S))

lemma sortH_pairwise (L : List (List ℕ)) : (sH L).Pairwise (fun R S => hd R ≤ hd S) := by
  have := pairwise_mergeSort (le := fun R S => decide (hd R ≤ hd S))
    (by intro a b c h1 h2; simp only [decide_eq_true_eq] at *; omega)
    (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) L
  simpa [sH] using this

lemma sortT_pairwise (L : List (List ℕ)) :
    (sT L).Pairwise (fun R S => lD R ≤ lD S) := by
  have := pairwise_mergeSort (le := fun R S => decide (lD R ≤ lD S))
    (by intro a b c h1 h2; simp only [decide_eq_true_eq] at *; omega)
    (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) L
  simpa [sT] using this

/-- Rearranging the rs of a list so that their first entries increase. -/
def F (l : List ℕ) : List ℕ := (sH (rs l)).flatten

/-- Rearranging the rs of a list so that their last entries increase. -/
def G (l : List ℕ) : List ℕ := (sT (rs l)).flatten

lemma runs_F (l : List ℕ) : rs (F l) = sH (rs l) := by
  obtain ⟨h1, _, _⟩ := runs_spec l
  have hp : (sH (rs l)).Perm (rs l) := mergeSort_perm _ _
  have hR : Runs (sH (rs l)) := fun R hR => h1 R (hp.subset hR)
  refine runs_flatten _ hR (junc_of_pairwise ?_)
  exact (sortH_pairwise _).imp_of_mem (fun hR' _ h => le_trans (lastD_le_hd (hR _ hR')) h)

lemma runs_G (l : List ℕ) : rs (G l) = sT (rs l) := by
  obtain ⟨h1, _, _⟩ := runs_spec l
  have hp : (sT (rs l)).Perm (rs l) := mergeSort_perm _ _
  have hR : Runs (sT (rs l)) := fun R hR => h1 R (hp.subset hR)
  refine runs_flatten _ hR (junc_of_pairwise ?_)
  exact (sortT_pairwise _).imp_of_mem (fun _ hS' h => le_trans h (lastD_le_hd (hR _ hS')))

lemma F_perm (l : List ℕ) : (F l).Perm l := by
  have := (mergeSort_perm (rs l) (fun R S => decide (hd R ≤ hd S))).flatten
  rw [(runs_spec l).2.2] at this
  exact this

lemma G_perm (l : List ℕ) : (G l).Perm l := by
  have := (mergeSort_perm (rs l) (fun R S => decide (lD R ≤ lD S))).flatten
  rw [(runs_spec l).2.2] at this
  exact this

lemma desc_perm {l l' : List ℕ} (h : (rs l').Perm (rs l)) (x y : ℕ) :
    Desc l' x y ↔ Desc l x y := by
  rw [desc_runs, desc_runs]
  exact ⟨fun ⟨R, hR, h'⟩ => ⟨R, h.subset hR, h'⟩, fun ⟨R, hR, h'⟩ => ⟨R, h.symm.subset hR, h'⟩⟩

lemma tops_eq {l l' : List ℕ} (h : (rs l').Perm (rs l)) :
    descentTops l' = descentTops l := by
  ext x
  exact exists_congr (fun y => desc_perm h x y)

lemma bottoms_eq {l l' : List ℕ} (h : (rs l').Perm (rs l)) :
    descentBottoms l' = descentBottoms l := by
  ext y
  exact exists_congr (fun x => desc_perm h x y)

lemma flatten_sub_cons (R : List ℕ) (L : List (List ℕ)) : L.flatten <+ (R :: L).flatten := by
  rw [flatten_cons]
  exact sublist_append_right R _

/-- In a `231`-avoider the last entries of the rs increase. -/
lemma tails_sorted : ∀ {L : List (List ℕ)}, Runs L → Jn L → L.flatten.Nodup →
    ¬ Contains231 L.flatten → L.Pairwise (fun R S => lD R < lD S)
  | [], _, _, _, _ => by simp
  | [_], _, _, _, _ => by simp
  | R :: S :: rest, hL, hJ, hnd, hav => by
    have hsub := flatten_sub_cons R (S :: rest)
    have ih := tails_sorted (L := S :: rest) (fun U hU => hL U (mem_cons_of_mem _ hU)) hJ.2
      (hnd.sublist hsub) (fun ⟨a, b, c, h, h1, h2⟩ => hav ⟨a, b, c, h.trans hsub, h1, h2⟩)
    have hRun := hL R (mem_cons_self ..)
    have hSun := hL S (mem_cons_of_mem _ (mem_cons_self ..))
    have hpair : [R, S] <+ R :: S :: rest := pair_cons_of_mem (mem_cons_self ..)
    have hRS : lD R < lD S := by
      by_contra hle
      rw [not_lt] at hle
      have hj : lD R ≤ hd S := hJ.1
      have hne1 : lD R ≠ hd S := ne_of_pair hpair hnd (lastD_mem hRun.1) (hd_mem hSun.1)
      have hne2 : lD R ≠ lD S := ne_of_pair hpair hnd (lastD_mem hRun.1) (lastD_mem hSun.1)
      exact hav ⟨lD R, hd S, lD S, build_1_2 hpair (lastD_mem hRun.1)
        (sub_hd (lastD_mem hSun.1) (by omega)), by omega, by omega⟩
    refine pairwise_cons.2 ⟨fun U hU => ?_, ih⟩
    rcases mem_cons.1 hU with rfl | hU
    · exact hRS
    · exact lt_trans hRS ((pairwise_cons.1 ih).1 U hU)

/-- In a `312`-avoider the first entries of the rs increase. -/
lemma heads_sorted : ∀ {L : List (List ℕ)}, Runs L → Jn L → L.flatten.Nodup →
    ¬ Contains312 L.flatten → L.Pairwise (fun R S => hd R < hd S)
  | [], _, _, _, _ => by simp
  | [_], _, _, _, _ => by simp
  | R :: S :: rest, hL, hJ, hnd, hav => by
    have hsub := flatten_sub_cons R (S :: rest)
    have ih := heads_sorted (L := S :: rest) (fun U hU => hL U (mem_cons_of_mem _ hU)) hJ.2
      (hnd.sublist hsub) (fun ⟨a, b, c, h, h1, h2⟩ => hav ⟨a, b, c, h.trans hsub, h1, h2⟩)
    have hRun := hL R (mem_cons_self ..)
    have hSun := hL S (mem_cons_of_mem _ (mem_cons_self ..))
    have hpair : [R, S] <+ R :: S :: rest := pair_cons_of_mem (mem_cons_self ..)
    have hRS : hd R < hd S := by
      by_contra hle
      rw [not_lt] at hle
      have hj : lD R ≤ hd S := hJ.1
      have hne1 : lD R ≠ hd S := ne_of_pair hpair hnd (lastD_mem hRun.1) (hd_mem hSun.1)
      have hne2 : hd R ≠ hd S := ne_of_pair hpair hnd (hd_mem hRun.1) (hd_mem hSun.1)
      exact hav ⟨hd R, lD R, hd S, build_2_1 hpair
        (sub_lastD (hd_mem hRun.1) (by omega)) (hd_mem hSun.1), by omega, by omega⟩
    refine pairwise_cons.2 ⟨fun U hU => ?_, ih⟩
    rcases mem_cons.1 hU with rfl | hU
    · exact hRS
    · exact lt_trans hRS ((pairwise_cons.1 ih).1 U hU)

lemma nodup_of_perm {L M : List (List ℕ)} (h : M.Perm L) (hnd : L.flatten.Nodup) :
    M.flatten.Nodup :=
  h.flatten.nodup_iff.2 hnd

/-- Rearranging the rs of a `231`-avoider by first entries gives a `312`-avoider. -/
lemma F_avoid {l : List ℕ} (hnd : l.Nodup) (hav : ¬ Contains231 l) : ¬ Contains312 (F l) := by
  rintro ⟨p, q, r, hsub, hqr, hrp⟩
  obtain ⟨h1, _, hl⟩ := runs_spec l
  have hp : (sH (rs l)).Perm (rs l) := mergeSort_perm _ _
  have hR : Runs (sH (rs l)) := fun R hR => h1 R (hp.subset hR)
  have hnd0 : (rs l).flatten.Nodup := by rw [hl]; exact hnd
  have hnd' := nodup_of_perm hp hnd0
  obtain ⟨Q, S, hQS, hq, hr, hc⟩ := extract312 hqr hR hsub
  have hsorted := sortH_pairwise (rs l)
  have hQ' : Q ∈ sH (rs l) := hQS.subset (by simp)
  have hS' : S ∈ sH (rs l) := hQS.subset (by simp)
  have hQrun := hR Q hQ'
  have hSrun := hR S hS'
  have hle : hd Q ≤ hd S := pairwise_iff_forall_sublist.1 hsorted hQS
  have hne : hd Q ≠ hd S := ne_of_pair hQS hnd' (hd_mem hQrun.1) (hd_mem hSrun.1)
  have hpQ : p ≤ hd Q := by
    rcases hc with hc | ⟨P, hPQ, hc⟩
    · exact le_hd hQrun.2 hc
    · have hPrun := hR P (hPQ.subset (by simp))
      exact le_trans (le_hd hPrun.2 hc) (pairwise_iff_forall_sublist.1 hsorted hPQ)
  have hqQ : lD Q ≤ q := lastD_le hQrun.2 hq
  apply hav
  rw [← hl]
  rcases pair_or (hp.subset hQ') (hp.subset hS') with heq | h | h
  · exact absurd (congrArg hd heq) hne
  · exact ⟨hd Q, hd S, r, build_1_2 h (hd_mem hQrun.1) (sub_hd hr (by omega)), by omega,
      by omega⟩
  · exact ⟨r, hd Q, lD Q, build_1_2 h hr (sub_hd (lastD_mem hQrun.1) (by omega)), by omega,
      by omega⟩

/-- Rearranging the rs of a `312`-avoider by last entries gives a `231`-avoider. -/
lemma G_avoid {l : List ℕ} (hnd : l.Nodup) (hav : ¬ Contains312 l) : ¬ Contains231 (G l) := by
  rintro ⟨x, y, z, hsub, hzx, hxy⟩
  obtain ⟨h1, _, hl⟩ := runs_spec l
  have hp : (sT (rs l)).Perm (rs l) := mergeSort_perm _ _
  have hR : Runs (sT (rs l)) := fun R hR => h1 R (hp.subset hR)
  have hnd0 : (rs l).flatten.Nodup := by rw [hl]; exact hnd
  have hnd' := nodup_of_perm hp hnd0
  obtain ⟨S, Q, hSQ, hx, hy, hz⟩ := extract231 hxy hR hsub
  have hsorted := sortT_pairwise (rs l)
  have hS' : S ∈ sT (rs l) := hSQ.subset (by simp)
  have hQ' : Q ∈ sT (rs l) := hSQ.subset (by simp)
  have hQrun := hR Q hQ'
  have hSrun := hR S hS'
  have hle : lD S ≤ lD Q := pairwise_iff_forall_sublist.1 hsorted hSQ
  have hne : lD S ≠ lD Q := ne_of_pair hSQ hnd' (lastD_mem hSrun.1) (lastD_mem hQrun.1)
  have hQz : lD Q ≤ z := by
    rcases hz with hz | ⟨U, hQU, hz⟩
    · exact lastD_le hQrun.2 hz
    · have hUrun := hR U (hQU.subset (by simp))
      exact le_trans (pairwise_iff_forall_sublist.1 hsorted hQU) (lastD_le hUrun.2 hz)
  apply hav
  rw [← hl]
  rcases pair_or (hp.subset hS') (hp.subset hQ') with heq | h | h
  · exact absurd (congrArg lD heq) hne
  · exact ⟨x, lD S, lD Q, build_2_1 h (sub_lastD hx (by omega)) (lastD_mem hQrun.1),
      by omega, by omega⟩
  · exact ⟨y, lD Q, x, build_2_1 h (sub_lastD hy (by omega)) hx, by omega, by omega⟩

lemma strict_of_sorted {key : List ℕ → ℕ} {M : List (List ℕ)} (hnd : M.flatten.Nodup)
    (hR : Runs M) (hmem : ∀ R, Run R → key R ∈ R)
    (h : M.Pairwise (fun R S => key R ≤ key S)) : M.Pairwise (fun R S => key R < key S) := by
  rw [pairwise_iff_forall_sublist] at h ⊢
  intro R S hRS
  have h1 := h hRS
  have h2 := ne_of_pair hRS hnd (hmem R (hR R (hRS.subset (by simp))))
    (hmem S (hR S (hRS.subset (by simp))))
  omega

/-- Sorting back by last entries recovers a `231`-avoider. -/
lemma GF {l : List ℕ} (hnd : l.Nodup) (hav : ¬ Contains231 l) : G (F l) = l := by
  obtain ⟨h1, hJ, hl⟩ := runs_spec l
  have hnd0 : (rs l).flatten.Nodup := by rw [hl]; exact hnd
  have hp1 : (sH (rs l)).Perm (rs l) := mergeSort_perm _ _
  have hp2 : (sT (sH (rs l))).Perm (sH (rs l)) := mergeSort_perm _ _
  have hp := hp2.trans hp1
  have hR : Runs (sT (sH (rs l))) := fun R hR => h1 R (hp.subset hR)
  have hA := tails_sorted h1 hJ hnd0 (by rw [hl]; exact hav)
  have hB := strict_of_sorted (nodup_of_perm hp hnd0) hR (fun R hR => lastD_mem hR.1)
    (sortT_pairwise _)
  have heq := eq_of_perm_pairwise (r := fun R S => lD R < lD S)
    (fun a b h h' => by omega) hp hB hA
  rw [G, runs_F, heq, hl]

/-- Sorting back by first entries recovers a `312`-avoider. -/
lemma FG {l : List ℕ} (hnd : l.Nodup) (hav : ¬ Contains312 l) : F (G l) = l := by
  obtain ⟨h1, hJ, hl⟩ := runs_spec l
  have hnd0 : (rs l).flatten.Nodup := by rw [hl]; exact hnd
  have hp1 : (sT (rs l)).Perm (rs l) := mergeSort_perm _ _
  have hp2 : (sH (sT (rs l))).Perm (sT (rs l)) := mergeSort_perm _ _
  have hp := hp2.trans hp1
  have hR : Runs (sH (sT (rs l))) := fun R hR => h1 R (hp.subset hR)
  have hA := heads_sorted h1 hJ hnd0 (by rw [hl]; exact hav)
  have hB := strict_of_sorted (nodup_of_perm hp hnd0) hR (fun R hR => hd_mem hR.1)
    (sortH_pairwise _)
  have heq := eq_of_perm_pairwise (r := fun R S => hd R < hd S)
    (fun a b h h' => by omega) hp hB hA
  rw [F, runs_G, heq, hl]

theorem main_thm (n : ℕ) (T B : Set ℕ) :
    {l : List ℕ | l.Perm (range' 1 n) ∧ ¬ Contains231 l ∧
        descentTops l = T ∧ descentBottoms l = B}.ncard =
      {l : List ℕ | l.Perm (range' 1 n) ∧ ¬ Contains312 l ∧
        descentTops l = T ∧ descentBottoms l = B}.ncard := by
  have hr : (range' 1 n).Nodup := nodup_range'
  apply Set.ncard_congr (fun l _ => F l)
  · rintro l ⟨hperm, hav, hT, hB⟩
    have hnd : l.Nodup := hperm.nodup_iff.2 hr
    have hp : (rs (F l)).Perm (rs l) := by rw [runs_F]; exact mergeSort_perm _ _
    exact ⟨(F_perm l).trans hperm, F_avoid hnd hav, (tops_eq hp).trans hT,
      (bottoms_eq hp).trans hB⟩
  · rintro a b ⟨ha, hav, -, -⟩ ⟨hb, hbv, -, -⟩ hab
    rw [← GF (ha.nodup_iff.2 hr) hav, ← GF (hb.nodup_iff.2 hr) hbv]
    exact congrArg G hab
  · rintro σ ⟨hperm, hav, hT, hB⟩
    have hnd : σ.Nodup := hperm.nodup_iff.2 hr
    have hp : (rs (G σ)).Perm (rs σ) := by rw [runs_G]; exact mergeSort_perm _ _
    exact ⟨G σ, ⟨(G_perm σ).trans hperm, G_avoid hnd hav, (tops_eq hp).trans hT,
      (bottoms_eq hp).trans hB⟩, FG hnd hav⟩

end Arxiv230608065

namespace Arxiv230608065Four

def ascentTops (l : List ℕ) : Set ℕ :=
  {y | ∃ x, List.IsInfix [x, y] l ∧ x < y}

/-! ### Part 2: Reverse-complement reduction (3142 vs 4132 from 3142 vs 3241) -/

def revComp (n : ℕ) (l : List ℕ) : List ℕ :=
  (l.map (fun x => n + 1 - x)).reverse

lemma mem_range'_one {n x : ℕ} (hx : x ∈ range' 1 n) : 1 ≤ x ∧ x ≤ n := by
  rw [mem_range'] at hx
  omega

lemma revComp_invol {n : ℕ} {l : List ℕ} (hb : ∀ x ∈ l, x ≤ n) :
    revComp n (revComp n l) = l := by
  simp only [revComp, map_reverse, reverse_reverse, map_map]
  conv_rhs => rw [← map_id l]
  apply map_congr_left
  intro x hx
  have := hb x hx
  simp only [Function.comp_apply, id_eq]
  omega

lemma range'_one_revComp (n : ℕ) : (revComp n (range' 1 n)).Perm (range' 1 n) := by
  have hnd : (revComp n (range' 1 n)).Nodup := by
    rw [revComp, nodup_reverse]
    exact (nodup_map_iff_inj_on nodup_range').2 fun x hx y hy hxy => by
      have hx' := mem_range'_one hx
      have hy' := mem_range'_one hy
      omega
  refine (perm_ext_iff_of_nodup hnd nodup_range').2 ?_
  intro x
  simp only [revComp, mem_reverse, mem_map, mem_range']
  constructor
  · rintro ⟨y, ⟨i, hi, rfl⟩, rfl⟩
    refine ⟨n - 1 - i, by omega, by omega⟩
  · rintro ⟨i, hi, rfl⟩
    refine ⟨n - i, ⟨n - 1 - i, by omega, by omega⟩, by omega⟩

lemma revComp_perm {n : ℕ} {l : List ℕ} (hp : l.Perm (range' 1 n)) :
    (revComp n l).Perm (range' 1 n) := by
  have h1 : (revComp n l).Perm (revComp n (range' 1 n)) :=
    (reverse_perm _).trans ((hp.map (fun x => n + 1 - x)).trans (reverse_perm _).symm)
  exact h1.trans (range'_one_revComp n)

lemma sublist_revComp_iff {n : ℕ} {l s : List ℕ}
    (hl : ∀ x ∈ l, x ≤ n) (hs : ∀ x ∈ s, x ≤ n) :
    s <+ revComp n l ↔ (revComp n s) <+ l := by
  constructor
  · intro h
    have h1 : revComp n s <+ revComp n (revComp n l) := (h.map (fun x => n + 1 - x)).reverse
    rwa [revComp_invol hl] at h1
  · intro h
    have h1 : revComp n (revComp n s) <+ revComp n l := (h.map (fun x => n + 1 - x)).reverse
    rwa [revComp_invol hs] at h1

lemma contains3142_revComp {n : ℕ} {l : List ℕ} (hl : ∀ x ∈ l, 1 ≤ x ∧ x ≤ n) :
    Contains3142 (revComp n l) ↔ Contains3142 l := by
  constructor
  · rintro ⟨a, b, c, d, hsub, h1, h2, h3⟩
    have hle : ∀ x ∈ [a, b, c, d], x ≤ n := by
      intro x hx
      have hx' := hsub.subset hx
      simp only [revComp, mem_reverse, mem_map] at hx'
      rcases hx' with ⟨y, hy, rfl⟩
      have := hl y hy
      omega
    have hsub' := (sublist_revComp_iff (fun x hx => (hl x hx).2) hle).1 hsub
    simp only [revComp, map_cons, map_nil, reverse_cons, reverse_nil, nil_append,
      cons_append] at hsub'
    have ha := hle a (by simp)
    have hb := hle b (by simp)
    have hc := hle c (by simp)
    have hd' := hle d (by simp)
    exact ⟨n + 1 - d, n + 1 - c, n + 1 - b, n + 1 - a, hsub', by omega, by omega, by omega⟩
  · rintro ⟨a, b, c, d, hsub, h1, h2, h3⟩
    have ha := hl a (hsub.subset (by simp))
    have hb := hl b (hsub.subset (by simp))
    have hc := hl c (hsub.subset (by simp))
    have hd' := hl d (hsub.subset (by simp))
    have hsub' := (hsub.map (fun x => n + 1 - x)).reverse
    simp only [map_cons, map_nil, reverse_cons, reverse_nil, nil_append, cons_append] at hsub'
    exact ⟨n + 1 - d, n + 1 - c, n + 1 - b, n + 1 - a, hsub', by omega, by omega, by omega⟩

lemma contains4132_revComp {n : ℕ} {l : List ℕ} (hl : ∀ x ∈ l, 1 ≤ x ∧ x ≤ n) :
    Contains4132 (revComp n l) ↔ Contains3241 l := by
  constructor
  · rintro ⟨a, b, c, d, hsub, h1, h2, h3⟩
    have hle : ∀ x ∈ [a, b, c, d], x ≤ n := by
      intro x hx
      have hx' := hsub.subset hx
      simp only [revComp, mem_reverse, mem_map] at hx'
      rcases hx' with ⟨y, hy, rfl⟩
      have := hl y hy
      omega
    have hsub' := (sublist_revComp_iff (fun x hx => (hl x hx).2) hle).1 hsub
    simp only [revComp, map_cons, map_nil, reverse_cons, reverse_nil, nil_append,
      cons_append] at hsub'
    have ha := hle a (by simp)
    have hb := hle b (by simp)
    have hc := hle c (by simp)
    have hd' := hle d (by simp)
    exact ⟨n + 1 - d, n + 1 - c, n + 1 - b, n + 1 - a, hsub', by omega, by omega, by omega⟩
  · rintro ⟨a, b, c, d, hsub, h1, h2, h3⟩
    have ha := hl a (hsub.subset (by simp))
    have hb := hl b (hsub.subset (by simp))
    have hc := hl c (hsub.subset (by simp))
    have hd' := hl d (hsub.subset (by simp))
    have hsub' := (hsub.map (fun x => n + 1 - x)).reverse
    simp only [map_cons, map_nil, reverse_cons, reverse_nil, nil_append, cons_append] at hsub'
    exact ⟨n + 1 - d, n + 1 - c, n + 1 - b, n + 1 - a, hsub', by omega, by omega, by omega⟩

lemma pair_infix_revComp {n : ℕ} {l : List ℕ} (hl : ∀ x ∈ l, 1 ≤ x ∧ x ≤ n) {x y : ℕ} :
    ([x, y] <:+: revComp n l ∧ y < x) ↔
      (1 ≤ x ∧ x ≤ n ∧ 1 ≤ y ∧ y ≤ n ∧ [n + 1 - y, n + 1 - x] <:+: l ∧ n + 1 - x < n + 1 - y) := by
  constructor
  · rintro ⟨⟨s, t, heq⟩, hyx⟩
    have hxmem : x ∈ revComp n l := by rw [← heq]; simp
    have hymem : y ∈ revComp n l := by rw [← heq]; simp
    simp only [revComp, mem_reverse, mem_map] at hxmem hymem
    rcases hxmem with ⟨x0, hx0, rfl⟩
    rcases hymem with ⟨y0, hy0, rfl⟩
    have hx0' := hl x0 hx0
    have hy0' := hl y0 hy0
    have hrev := congrArg (fun u => revComp n u) heq
    have hinv : revComp n (revComp n l) = l := revComp_invol (fun z hz => (hl z hz).2)
    rw [hinv] at hrev
    simp only [revComp, map_append, map_cons, reverse_append, reverse_cons,
      nil_append, cons_append, append_assoc] at hrev
    have h1 : n + 1 - (n + 1 - y0) = y0 := by omega
    have h2 : n + 1 - (n + 1 - x0) = x0 := by omega
    refine ⟨by omega, by omega, by omega, by omega, ?_, by omega⟩
    refine ⟨(t.map (fun z => n + 1 - z)).reverse, (s.map (fun z => n + 1 - z)).reverse, ?_⟩
    simpa [h1, h2, append_assoc] using hrev
  · rintro ⟨hx1, hx2, hy1, hy2, ⟨s, t, heq⟩, hlt⟩
    refine ⟨⟨(t.map (fun z => n + 1 - z)).reverse, (s.map (fun z => n + 1 - z)).reverse, ?_⟩,
      by omega⟩
    have hrev := congrArg (fun u => revComp n u) heq
    simp only [revComp, map_append, map_cons, reverse_append, reverse_cons,
      nil_append, cons_append, append_assoc] at hrev
    have h1 : n + 1 - (n + 1 - x) = x := by omega
    have h2 : n + 1 - (n + 1 - y) = y := by omega
    simpa [revComp, h1, h2, append_assoc] using hrev

lemma descentTops_revComp {n : ℕ} {l : List ℕ} (hl : ∀ x ∈ l, 1 ≤ x ∧ x ≤ n) :
    descentTops (revComp n l) = (fun x => n + 1 - x) '' descentBottoms l := by
  ext x
  simp only [descentTops, descentBottoms, Set.mem_image]
  constructor
  · rintro ⟨y, h⟩
    obtain ⟨hx1, hx2, hy1, hy2, hinf, hlt⟩ := (pair_infix_revComp hl).1 h
    exact ⟨n + 1 - x, ⟨n + 1 - y, hinf, hlt⟩, by omega⟩
  · rintro ⟨z, ⟨w, hinf, hlt⟩, rfl⟩
    have hz := hl z (hinf.subset (by simp))
    have hw := hl w (hinf.subset (by simp))
    refine ⟨n + 1 - w, (pair_infix_revComp hl).2 ⟨by omega, by omega, by omega, by omega, ?_, by omega⟩⟩
    have h1 : n + 1 - (n + 1 - w) = w := by omega
    have h2 : n + 1 - (n + 1 - z) = z := by omega
    simpa [h1, h2] using hinf

lemma descentBottoms_revComp {n : ℕ} {l : List ℕ} (hl : ∀ x ∈ l, 1 ≤ x ∧ x ≤ n) :
    descentBottoms (revComp n l) = (fun x => n + 1 - x) '' descentTops l := by
  ext y
  simp only [descentTops, descentBottoms, Set.mem_image]
  constructor
  · rintro ⟨x, h⟩
    obtain ⟨hx1, hx2, hy1, hy2, hinf, hlt⟩ := (pair_infix_revComp hl).1 h
    exact ⟨n + 1 - y, ⟨n + 1 - x, hinf, hlt⟩, by omega⟩
  · rintro ⟨z, ⟨w, hinf, hlt⟩, rfl⟩
    have hz := hl z (hinf.subset (by simp))
    have hw := hl w (hinf.subset (by simp))
    refine ⟨n + 1 - w, (pair_infix_revComp hl).2 ⟨by omega, by omega, by omega, by omega, ?_, by omega⟩⟩
    have h1 : n + 1 - (n + 1 - z) = z := by omega
    have h2 : n + 1 - (n + 1 - w) = w := by omega
    simpa [h1, h2] using hinf

lemma comp_image_invol {n : ℕ} {S : Set ℕ} (hS : ∀ x ∈ S, 1 ≤ x ∧ x ≤ n) :
    (fun x => n + 1 - x) '' ((fun x => n + 1 - x) '' S) = S := by
  ext x
  simp only [Set.mem_image]
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    have := hS z hz
    have : n + 1 - (n + 1 - z) = z := by omega
    rwa [this]
  · intro hx
    have := hS x hx
    exact ⟨n + 1 - x, ⟨x, hx, rfl⟩, by omega⟩

lemma ncard_3142_eq_4132
    (h3142_3241 : ∀ (n : ℕ) (T B : Set ℕ),
      {l : List ℕ | l.Perm (range' 1 n) ∧ ¬ Contains3142 l ∧
          descentTops l = T ∧ descentBottoms l = B}.ncard =
        {l : List ℕ | l.Perm (range' 1 n) ∧ ¬ Contains3241 l ∧
          descentTops l = T ∧ descentBottoms l = B}.ncard)
    (n : ℕ) (T B : Set ℕ) :
    {l : List ℕ | l.Perm (range' 1 n) ∧ ¬ Contains3142 l ∧
        descentTops l = T ∧ descentBottoms l = B}.ncard =
      {l : List ℕ | l.Perm (range' 1 n) ∧ ¬ Contains4132 l ∧
        descentTops l = T ∧ descentBottoms l = B}.ncard := by
  let T' : Set ℕ := (fun x => n + 1 - x) '' B
  let B' : Set ℕ := (fun x => n + 1 - x) '' T
  have h1 :
      {l : List ℕ | l.Perm (range' 1 n) ∧ ¬ Contains3142 l ∧
          descentTops l = T ∧ descentBottoms l = B}.ncard =
        {l : List ℕ | l.Perm (range' 1 n) ∧ ¬ Contains3142 l ∧
          descentTops l = T' ∧ descentBottoms l = B'}.ncard := by
    apply Set.ncard_congr (fun l _ => revComp n l)
    · rintro l ⟨hp, hav, hT, hB⟩
      have hl : ∀ x ∈ l, 1 ≤ x ∧ x ≤ n := fun x hx => mem_range'_one (hp.subset hx)
      refine ⟨revComp_perm hp, ?_, ?_, ?_⟩
      · rwa [contains3142_revComp hl]
      · rw [descentTops_revComp hl, hB]
      · rw [descentBottoms_revComp hl, hT]
    · rintro a b ⟨ha, -, -, -⟩ ⟨hb, -, -, -⟩ hab
      have hla : ∀ x ∈ a, x ≤ n := fun x hx => (mem_range'_one (ha.subset hx)).2
      have hlb : ∀ x ∈ b, x ≤ n := fun x hx => (mem_range'_one (hb.subset hx)).2
      rw [← revComp_invol hla, ← revComp_invol hlb, hab]
    · rintro σ ⟨hp, hav, hT, hB⟩
      have hσ : ∀ x ∈ σ, 1 ≤ x ∧ x ≤ n := fun x hx => mem_range'_one (hp.subset hx)
      have hT'sub : ∀ x ∈ T', 1 ≤ x ∧ x ≤ n := by
        rw [← hT]; rintro x ⟨y, hinf, _⟩; exact hσ x (hinf.subset (by simp))
      have hB'sub : ∀ x ∈ B', 1 ≤ x ∧ x ≤ n := by
        rw [← hB]; rintro x ⟨y, hinf, _⟩; exact hσ x (hinf.subset (by simp))
      have hTbd : ∀ x ∈ T, 1 ≤ x ∧ x ≤ n := by
        intro x hx
        have h := hB'sub (n + 1 - x) ⟨x, hx, rfl⟩
        omega
      have hBbd : ∀ x ∈ B, 1 ≤ x ∧ x ≤ n := by
        intro x hx
        have h := hT'sub (n + 1 - x) ⟨x, hx, rfl⟩
        omega
      refine ⟨revComp n σ, ⟨revComp_perm hp, ?_, ?_, ?_⟩, revComp_invol (fun x hx => (hσ x hx).2)⟩
      · rwa [contains3142_revComp hσ]
      · rw [descentTops_revComp hσ, hB]; exact comp_image_invol hTbd
      · rw [descentBottoms_revComp hσ, hT]; exact comp_image_invol hBbd
  have h2 :
      {l : List ℕ | l.Perm (range' 1 n) ∧ ¬ Contains3241 l ∧
          descentTops l = T' ∧ descentBottoms l = B'}.ncard =
        {l : List ℕ | l.Perm (range' 1 n) ∧ ¬ Contains4132 l ∧
          descentTops l = T ∧ descentBottoms l = B}.ncard := by
    apply Set.ncard_congr (fun l _ => revComp n l)
    · rintro l ⟨hp, hav, hT, hB⟩
      have hl : ∀ x ∈ l, 1 ≤ x ∧ x ≤ n := fun x hx => mem_range'_one (hp.subset hx)
      have hT'sub : ∀ x ∈ T', 1 ≤ x ∧ x ≤ n := by
        rw [← hT]; rintro x ⟨y, hinf, _⟩; exact hl x (hinf.subset (by simp))
      have hB'sub : ∀ x ∈ B', 1 ≤ x ∧ x ≤ n := by
        rw [← hB]; rintro x ⟨y, hinf, _⟩; exact hl x (hinf.subset (by simp))
      have hTbd : ∀ x ∈ T, 1 ≤ x ∧ x ≤ n := fun x hx => by
        have h := hB'sub (n + 1 - x) ⟨x, hx, rfl⟩; omega
      have hBbd : ∀ x ∈ B, 1 ≤ x ∧ x ≤ n := fun x hx => by
        have h := hT'sub (n + 1 - x) ⟨x, hx, rfl⟩; omega
      refine ⟨revComp_perm hp, ?_, ?_, ?_⟩
      · rwa [contains4132_revComp hl]
      · rw [descentTops_revComp hl, hB]; exact comp_image_invol hTbd
      · rw [descentBottoms_revComp hl, hT]; exact comp_image_invol hBbd
    · rintro a b ⟨ha, -, -, -⟩ ⟨hb, -, -, -⟩ hab
      have hla : ∀ x ∈ a, x ≤ n := fun x hx => (mem_range'_one (ha.subset hx)).2
      have hlb : ∀ x ∈ b, x ≤ n := fun x hx => (mem_range'_one (hb.subset hx)).2
      rw [← revComp_invol hla, ← revComp_invol hlb, hab]
    · rintro σ ⟨hp, hav, hT, hB⟩
      have hσ : ∀ x ∈ σ, 1 ≤ x ∧ x ≤ n := fun x hx => mem_range'_one (hp.subset hx)
      have hrcσ : ∀ x ∈ revComp n σ, 1 ≤ x ∧ x ≤ n := fun x hx =>
        mem_range'_one ((revComp_perm hp).subset hx)
      refine ⟨revComp n σ, ⟨revComp_perm hp, ?_, ?_, ?_⟩, revComp_invol (fun x hx => (hσ x hx).2)⟩
      · intro h3241
        apply hav
        rw [← revComp_invol (fun x hx => (hσ x hx).2)]
        exact (contains4132_revComp hrcσ).2 h3241
      · rw [descentTops_revComp hσ, hB]
      · rw [descentBottoms_revComp hσ, hT]
  rw [h1, h3142_3241 n T' B', h2]

/-! ### Part 3A: Block decomposition, sorting operator, and statistic/skeleton invariance -/

def hd : List ℕ → ℕ
  | [] => 0
  | a :: _ => a

lemma hd_mem {R : List ℕ} (h : R ≠ []) : hd R ∈ R := by
  cases R with
  | nil => exact absurd rfl h
  | cons a t => simp [hd]

def splitAtVal (i : ℕ) : List ℕ → Option (List ℕ × List ℕ)
  | [] => none
  | a :: t =>
      if a = i then some ([], t)
      else (splitAtVal i t).map (fun p => (a :: p.1, p.2))

lemma splitAtVal_none {i : ℕ} : ∀ {w : List ℕ}, splitAtVal i w = none ↔ i ∉ w
  | [] => by simp [splitAtVal]
  | a :: t => by
    simp only [splitAtVal, mem_cons]
    split_ifs with h
    · subst h; simp
    · rw [Option.map_eq_none_iff, splitAtVal_none]
      exact ⟨fun ht h' => h'.elim (fun heq => h heq.symm) ht, fun h' ht => h' (Or.inr ht)⟩

lemma splitAtVal_some {i : ℕ} : ∀ {w pre suf : List ℕ},
    splitAtVal i w = some (pre, suf) ↔ w = pre ++ i :: suf ∧ i ∉ pre
  | [], pre, suf => by
    simp only [splitAtVal, reduceCtorEq, false_iff, not_and]
    intro h
    cases pre <;> simp at h
  | a :: t, pre, suf => by
    simp only [splitAtVal]
    split_ifs with h
    · subst h
      constructor
      · intro heq
        simp only [Option.some.injEq, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        simp
      · rintro ⟨heq, hni⟩
        cases pre with
        | nil => simp at heq; subst heq; rfl
        | cons b pre' =>
          simp only [cons_append, cons.injEq] at heq
          rcases heq with ⟨rfl, _⟩
          exact absurd (mem_cons_self ..) hni
    · constructor
      · intro heq
        simp only [Option.map_eq_some_iff] at heq
        rcases heq with ⟨⟨p, s⟩, hsp, heq2⟩
        simp only [Prod.mk.injEq] at heq2
        rcases heq2 with ⟨rfl, rfl⟩
        obtain ⟨ht, hnp⟩ := (splitAtVal_some).1 hsp
        refine ⟨by rw [ht]; rfl, fun hm => ?_⟩
        rcases mem_cons.1 hm with rfl | hm
        · exact h rfl
        · exact hnp hm
      · rintro ⟨heq, hni⟩
        cases pre with
        | nil => simp at heq; exact absurd heq.1 h
        | cons b pre' =>
          simp only [cons_append, cons.injEq] at heq
          rcases heq with ⟨rfl, ht⟩
          have hnp : i ∉ pre' := fun hm => hni (mem_cons_of_mem _ hm)
          have hsp : splitAtVal i t = some (pre', suf) := splitAtVal_some.2 ⟨ht, hnp⟩
          simp [hsp]

def stepBlk (i : ℕ) (a : ℕ) : List (Bool × List ℕ) → List (Bool × List ℕ)
  | [] => [(decide (a < i), [a])]
  | (b, blk) :: rest =>
      if decide (a < i) = b then (b, a :: blk) :: rest
      else (decide (a < i), [a]) :: (b, blk) :: rest

def splitBlocks (i : ℕ) : List ℕ → List (Bool × List ℕ)
  | [] => []
  | a :: t => stepBlk i a (splitBlocks i t)

def ValidBlks (i : ℕ) (L : List (Bool × List ℕ)) : Prop :=
  ∀ p ∈ L, p.2 ≠ [] ∧ ∀ x ∈ p.2, decide (x < i) = p.1

def Alt : List (Bool × List ℕ) → Prop
  | (b1, _) :: (b2, blk2) :: rest => b1 ≠ b2 ∧ Alt ((b2, blk2) :: rest)
  | _ => True

def flatBlks (L : List (Bool × List ℕ)) : List ℕ :=
  (L.map Prod.snd).flatten

lemma splitBlocks_spec (i : ℕ) : ∀ l : List ℕ,
    ValidBlks i (splitBlocks i l) ∧ Alt (splitBlocks i l) ∧ flatBlks (splitBlocks i l) = l
  | [] => by simp [splitBlocks, ValidBlks, Alt, flatBlks]
  | a :: t => by
    obtain ⟨hv, ha, hf⟩ := splitBlocks_spec i t
    simp only [splitBlocks]
    generalize splitBlocks i t = L at hv ha hf
    cases L with
    | nil =>
      simp only [flatBlks, map_nil, flatten_nil] at hf
      subst hf
      refine ⟨?_, ?_, ?_⟩
      · intro p hp; simp [stepBlk] at hp; subst hp; simp
      · simp [stepBlk, Alt]
      · simp [stepBlk, flatBlks]
    | cons p rest =>
      rcases p with ⟨b, blk⟩
      simp only [stepBlk]
      split_ifs with hba
      · refine ⟨?_, ?_, ?_⟩
        · intro q hq
          rcases mem_cons.1 hq with rfl | hq
          · refine ⟨by simp, ?_⟩
            intro x hx
            rcases mem_cons.1 hx with rfl | hx
            · exact hba
            · exact (hv (b, blk) (mem_cons_self ..)).2 x hx
          · exact hv q (mem_cons_of_mem _ hq)
        · cases rest with
          | nil => simp [Alt]
          | cons q rest' => exact ha
        · simp only [flatBlks, map_cons, flatten_cons] at hf ⊢
          simp [hf]
      · refine ⟨?_, ?_, ?_⟩
        · intro q hq
          rcases mem_cons.1 hq with rfl | hq
          · simp
          · exact hv q hq
        · exact ⟨hba, ha⟩
        · simp only [flatBlks, map_cons, flatten_cons] at hf ⊢
          simp [hf]

lemma splitBlocks_flatBlks (i : ℕ) : ∀ L : List (Bool × List ℕ),
    ValidBlks i L → Alt L → splitBlocks i (flatBlks L) = L := by
  intro L
  induction L with
  | nil => intro _ _; simp [flatBlks, splitBlocks]
  | cons p rest ih =>
    rcases p with ⟨b, blk⟩
    intro hv ha
    have hrest_v : ValidBlks i rest := fun q hq => hv q (mem_cons_of_mem _ hq)
    have hrest_a : Alt rest := by
      cases rest with
      | nil => simp [Alt]
      | cons q rest' => exact ha.2
    have hih := ih hrest_v hrest_a
    obtain ⟨hne, hmem⟩ := hv (b, blk) (mem_cons_self ..)
    have hhead_ne : ∀ b2 blk2 rest', rest = (b2, blk2) :: rest' → b ≠ b2 := by
      intro b2 blk2 rest' hr; subst hr; exact ha.1
    clear ha hv hrest_v hrest_a
    change splitBlocks i (blk ++ flatBlks rest) = (b, blk) :: rest
    induction blk with
    | nil => exact absurd rfl hne
    | cons a t iht =>
      cases t with
      | nil =>
        rw [singleton_append, splitBlocks, hih]
        cases rest with
        | nil =>
          simp only [stepBlk, hmem a (mem_cons_self ..)]
        | cons q rest' =>
          rcases q with ⟨b2, blk2⟩
          have hne_b : b ≠ b2 := hhead_ne b2 blk2 rest' rfl
          simp only [stepBlk, hmem a (mem_cons_self ..)]
          rw [if_neg hne_b]
      | cons a2 t2 =>
        have h1 : decide (a < i) = b := hmem a (mem_cons_self ..)
        have h2 : splitBlocks i ((a2 :: t2) ++ flatBlks rest) = (b, a2 :: t2) :: rest :=
          iht (by simp) (fun x hx => hmem x (mem_cons_of_mem _ hx))
        rw [cons_append, splitBlocks, h2]
        simp only [stepBlk, h1, ↓reduceIte]

def smallBlks (L : List (Bool × List ℕ)) : List (List ℕ) :=
  (L.filter Prod.fst).map Prod.snd

def replaceSmall : List (Bool × List ℕ) → List (List ℕ) → List (Bool × List ℕ)
  | [], _ => []
  | (true, _) :: rest, s :: ss => (true, s) :: replaceSmall rest ss
  | (true, blk) :: rest, [] => (true, blk) :: replaceSmall rest []
  | (false, blk) :: rest, ss => (false, blk) :: replaceSmall rest ss

lemma replaceSmall_map_fst : ∀ (L : List (Bool × List ℕ)) (ss : List (List ℕ)),
    (replaceSmall L ss).map Prod.fst = L.map Prod.fst
  | [], _ => rfl
  | (true, _) :: rest, _ :: ss => by simp [replaceSmall, replaceSmall_map_fst]
  | (true, _) :: rest, [] => by simp [replaceSmall, replaceSmall_map_fst]
  | (false, _) :: rest, ss => by simp [replaceSmall, replaceSmall_map_fst]

lemma alt_of_map_fst {L M : List (Bool × List ℕ)} (h : L.map Prod.fst = M.map Prod.fst) :
    Alt L ↔ Alt M := by
  induction L generalizing M with
  | nil => cases M <;> simp_all [Alt]
  | cons p L ih =>
    cases M with
    | nil => simp at h
    | cons q M =>
      rcases p with ⟨b1, blk1⟩
      rcases q with ⟨c1, mlk1⟩
      simp only [map_cons, cons.injEq] at h
      rcases h with ⟨rfl, htail⟩
      cases L with
      | nil => cases M <;> simp_all [Alt]
      | cons p2 L2 =>
        cases M with
        | nil => simp at htail
        | cons q2 M2 =>
          rcases p2 with ⟨b2, blk2⟩
          rcases q2 with ⟨c2, mlk2⟩
          simp only [map_cons, cons.injEq] at htail
          rcases htail with ⟨rfl, htail2⟩
          simp only [Alt]
          exact and_congr_right fun _ => ih (by simp [htail2])

lemma smallBlks_replaceSmall : ∀ (L : List (Bool × List ℕ)) (ss : List (List ℕ)),
    ss.length = (smallBlks L).length → smallBlks (replaceSmall L ss) = ss
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [smallBlks] at h
  | (true, _) :: rest, [], h => by simp [smallBlks] at h
  | (true, _) :: rest, s :: ss, h => by
    have h' : ss.length = (smallBlks rest).length := by
      simpa [smallBlks] using h
    have ih := smallBlks_replaceSmall rest ss h'
    simpa [replaceSmall, smallBlks] using ih
  | (false, _) :: rest, ss, h => by
    have h' : ss.length = (smallBlks rest).length := by
      simpa [smallBlks] using h
    have ih := smallBlks_replaceSmall rest ss h'
    simpa [replaceSmall, smallBlks] using ih

lemma filter_true_replaceSmall : ∀ (L : List (Bool × List ℕ)) (ss : List (List ℕ)),
    ss.length = (smallBlks L).length →
    (replaceSmall L ss).filter Prod.fst = ss.map (Prod.mk true)
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [smallBlks] at h
  | (true, _) :: rest, [], h => by simp [smallBlks] at h
  | (true, _) :: rest, s :: ss, h => by
    have h' : ss.length = (smallBlks rest).length := by simpa [smallBlks] using h
    simpa [replaceSmall] using filter_true_replaceSmall rest ss h'
  | (false, _) :: rest, ss, h => by
    have h' : ss.length = (smallBlks rest).length := by simpa [smallBlks] using h
    simpa [replaceSmall] using filter_true_replaceSmall rest ss h'

lemma filter_false_replaceSmall : ∀ (L : List (Bool × List ℕ)) (ss : List (List ℕ)),
    (replaceSmall L ss).filter (fun p => !p.1) = L.filter (fun p => !p.1)
  | [], _ => rfl
  | (true, _) :: rest, _ :: ss => by simpa [replaceSmall] using filter_false_replaceSmall rest ss
  | (true, _) :: rest, [] => by simpa [replaceSmall] using filter_false_replaceSmall rest []
  | (false, _) :: rest, ss => by simpa [replaceSmall] using filter_false_replaceSmall rest ss

lemma filter_true_eq_map (L : List (Bool × List ℕ)) :
    L.filter Prod.fst = (smallBlks L).map (Prod.mk true) := by
  induction L with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨b, blk⟩
    cases b
    · simpa [smallBlks] using ih
    · simp only [smallBlks, filter_cons, ↓reduceIte, map_cons] at ih ⊢
      exact congrArg (List.cons (true, blk)) ih

lemma perm_filter_split {α : Type*} (p : α → Bool) (L : List α) :
    L.Perm (L.filter p ++ L.filter (fun x => !p x)) := by
  induction L with
  | nil => simp
  | cons a t ih =>
    cases h : p a
    · rw [filter_cons, filter_cons]
      simp [h]
      exact (ih.cons a).trans perm_middle.symm
    · rw [filter_cons, filter_cons]
      simp [h]
      exact ih

lemma replaceSmall_perm {L : List (Bool × List ℕ)} {ss : List (List ℕ)}
    (hp : ss.Perm (smallBlks L)) :
    (replaceSmall L ss).Perm L := by
  have h1 := perm_filter_split Prod.fst (replaceSmall L ss)
  have h2 := perm_filter_split Prod.fst L
  rw [filter_true_replaceSmall L ss hp.length_eq, filter_false_replaceSmall] at h1
  rw [filter_true_eq_map] at h2
  exact h1.trans (((hp.map (Prod.mk true)).append_right _).trans h2.symm)

lemma validBlks_replaceSmall {i : ℕ} {L : List (Bool × List ℕ)} {ss : List (List ℕ)}
    (hv : ValidBlks i L) (hp : ss.Perm (smallBlks L)) :
    ValidBlks i (replaceSmall L ss) :=
  fun p hp' => hv p ((replaceSmall_perm hp).subset hp')

lemma flatBlks_replaceSmall_perm {L : List (Bool × List ℕ)} {ss : List (List ℕ)}
    (hp : ss.Perm (smallBlks L)) :
    (flatBlks (replaceSmall L ss)).Perm (flatBlks L) :=
  ((replaceSmall_perm hp).map Prod.snd).flatten

def sortBlks (asc : Bool) (ss : List (List ℕ)) : List (List ℕ) :=
  ss.mergeSort (fun U V => if asc then decide (hd U ≤ hd V) else decide (hd V ≤ hd U))

lemma sortBlks_perm (asc : Bool) (ss : List (List ℕ)) : (sortBlks asc ss).Perm ss :=
  mergeSort_perm _ _

def blockOp (i : ℕ) (asc : Bool) (w : List ℕ) : List ℕ :=
  match splitAtVal i w with
  | none => w
  | some (pre, suf) =>
      let L := splitBlocks i suf
      let ss := sortBlks asc (smallBlks L)
      pre ++ i :: flatBlks (replaceSmall L ss)

def runOp (asc : Bool) : ℕ → List ℕ → List ℕ
  | 0, w => w
  | m + 1, w => runOp asc m (blockOp (m + 1) asc w)

lemma blockOp_perm (i : ℕ) (asc : Bool) (w : List ℕ) : (blockOp i asc w).Perm w := by
  unfold blockOp
  cases hsp : splitAtVal i w with
  | none => exact Perm.refl w
  | some ps =>
    rcases ps with ⟨pre, suf⟩
    obtain ⟨hw, _⟩ := splitAtVal_some.1 hsp
    have hspec := splitBlocks_spec i suf
    have hfp := flatBlks_replaceSmall_perm (L := splitBlocks i suf) (sortBlks_perm asc _)
    rw [hspec.2.2] at hfp
    rw [hw]
    exact (hfp.cons i).append_left pre

lemma runOp_perm (asc : Bool) : ∀ (m : ℕ) (w : List ℕ), (runOp asc m w).Perm w
  | 0, w => Perm.refl w
  | m + 1, w => (runOp_perm asc m _).trans (blockOp_perm (m + 1) asc w)

/-! ### Invariance of descentTops, descentBottoms, ascentTops under blockOp -/

lemma infix_pair_append_cons {x y i : ℕ} {pre suf : List ℕ} :
    [x, y] <:+: pre ++ i :: suf ↔
      [x, y] <:+: pre ∨ (pre.getLast? = some x ∧ y = i) ∨ [x, y] <:+: i :: suf := by
  constructor
  · rintro ⟨s, t, heq⟩
    induction pre generalizing s with
    | nil => exact Or.inr (Or.inr ⟨s, t, heq⟩)
    | cons a pre' ih =>
      cases s with
      | nil =>
        simp only [nil_append, cons_append, cons.injEq] at heq
        rcases heq with ⟨rfl, heq'⟩
        cases pre' with
        | nil =>
          simp only [nil_append, cons.injEq] at heq'
          exact Or.inr (Or.inl ⟨by simp, heq'.1⟩)
        | cons b pre'' =>
          simp only [cons_append, cons.injEq] at heq'
          rcases heq' with ⟨rfl, _⟩
          exact Or.inl ⟨[], pre'', by simp⟩
      | cons c s' =>
        simp only [cons_append, cons.injEq] at heq
        rcases heq with ⟨rfl, heq'⟩
        rcases ih s' heq' with ⟨s0, t0, h0⟩ | ⟨hlast, rfl⟩ | h3
        · exact Or.inl ⟨c :: s0, t0, by simp [h0]⟩
        · refine Or.inr (Or.inl ⟨?_, rfl⟩)
          cases pre' with
          | nil => simp at hlast
          | cons b pre'' => simpa using hlast
        · exact Or.inr (Or.inr h3)
  · rintro (⟨s, t, h⟩ | ⟨hlast, rfl⟩ | ⟨s, t, h⟩)
    · exact ⟨s, t ++ i :: suf, by simp [← h, append_assoc]⟩
    · have hne : pre ≠ [] := by rintro rfl; simp at hlast
      have hdrop : pre.dropLast ++ [x] = pre := by
        have h1 := dropLast_append_getLast hne
        rw [getLast?_eq_some_getLast hne, Option.some.injEq] at hlast
        rwa [hlast] at h1
      exact ⟨pre.dropLast, suf, by rw [← hdrop]; simp [append_assoc]⟩
    · exact ⟨pre ++ s, t, by rw [append_assoc, append_assoc, ← append_assoc s, h]⟩

lemma infix_pair_flatBlks : ∀ {L : List (Bool × List ℕ)} {x y : ℕ},
    (∀ p ∈ L, p.2 ≠ []) →
    ([x, y] <:+: flatBlks L ↔
      (∃ p ∈ L, [x, y] <:+: p.2) ∨
      (∃ p q, [p, q] <:+: L ∧ p.2.getLast? = some x ∧ q.2.head? = some y))
  | [], x, y, _ => by simp [flatBlks]
  | p :: rest, x, y, hne => by
    have hrest_ne : ∀ q ∈ rest, q.2 ≠ [] := fun q hq => hne q (mem_cons_of_mem _ hq)
    change [x, y] <:+: p.2 ++ flatBlks rest ↔ _
    cases rest with
    | nil =>
      constructor
      · intro h; exact Or.inl ⟨p, mem_cons_self .., by simpa [flatBlks] using h⟩
      · rintro (⟨q, hq, hinf⟩ | ⟨r1, r2, hr, -, -⟩)
        · simp at hq; subst hq; simpa [flatBlks] using hinf
        · have := hr.length_le; simp at this
    | cons q rest' =>
      have hqne : q.2 ≠ [] := hrest_ne q (mem_cons_self ..)
      rcases exists_cons_of_ne_nil hqne with ⟨qh, qt, hqeq⟩
      have hflat : flatBlks (q :: rest') = qh :: (qt ++ flatBlks rest') := by
        simp [flatBlks, hqeq]
      rw [hflat, infix_pair_append_cons, ← hflat, infix_pair_flatBlks hrest_ne]
      constructor
      · rintro (h1 | ⟨hlast, rfl⟩ | h2 | ⟨r1, r2, hr, hlast, hhead⟩)
        · exact Or.inl ⟨p, mem_cons_self .., h1⟩
        · exact Or.inr ⟨p, q, ⟨[], rest', by simp⟩, hlast, by simp [hqeq]⟩
        · rcases h2 with ⟨r, hr, hinf⟩
          exact Or.inl ⟨r, mem_cons_of_mem _ hr, hinf⟩
        · exact Or.inr ⟨r1, r2, infix_cons hr, hlast, hhead⟩
      · rintro (⟨r, hr, hinf⟩ | ⟨r1, r2, hr, hlast, hhead⟩)
        · rcases mem_cons.1 hr with rfl | hr'
          · exact Or.inl hinf
          · exact Or.inr (Or.inr (Or.inl ⟨r, hr', hinf⟩))
        · rcases infix_cons_iff.1 hr with hpref | htail
          · cases hpref with
            | intro t ht =>
              simp only [cons_append, cons.injEq] at ht
              rcases ht with ⟨rfl, rfl, _⟩
              simp only [hqeq, head?_cons, Option.some.injEq] at hhead
              subst hhead
              exact Or.inr (Or.inl ⟨hlast, rfl⟩)
          · exact Or.inr (Or.inr (Or.inr ⟨r1, r2, htail, hlast, hhead⟩))

lemma infix_pair_cons_flatBlks {i x y : ℕ} {L : List (Bool × List ℕ)}
    (hne : ∀ p ∈ L, p.2 ≠ []) :
    [x, y] <:+: i :: flatBlks L ↔
      (x = i ∧ ∃ p, L.head? = some p ∧ p.2.head? = some y) ∨
      (∃ p ∈ L, [x, y] <:+: p.2) ∨
      (∃ p q, [p, q] <:+: L ∧ p.2.getLast? = some x ∧ q.2.head? = some y) := by
  have h1 : [x, y] <:+: i :: flatBlks L ↔
      (x = i ∧ (flatBlks L).head? = some y) ∨ [x, y] <:+: flatBlks L := by
    rw [infix_cons_iff]
    constructor
    · rintro (h | h)
      · left
        rcases h with ⟨t, ht⟩
        simp only [cons_append, cons.injEq] at ht
        rcases ht with ⟨rfl, ht⟩
        exact ⟨rfl, by rw [← ht]; simp⟩
      · exact Or.inr h
    · rintro (⟨rfl, hhd⟩ | h)
      · left
        cases hf : flatBlks L with
        | nil => simp [hf] at hhd
        | cons b t =>
          simp only [hf, head?_cons, Option.some.injEq] at hhd
          subst hhd
          exact ⟨t, by simp⟩
      · exact Or.inr h
  rw [h1, infix_pair_flatBlks hne]
  have hhd_iff : (flatBlks L).head? = some y ↔ ∃ p, L.head? = some p ∧ p.2.head? = some y := by
    cases L with
    | nil => simp [flatBlks]
    | cons p rest =>
      have hpne := hne p (mem_cons_self ..)
      rcases exists_cons_of_ne_nil hpne with ⟨a, t, hpeq⟩
      simp [flatBlks, hpeq]
  rw [hhd_iff]

lemma alt_infix_ne {L : List (Bool × List ℕ)} {p q : Bool × List ℕ}
    (ha : Alt L) (hinf : [p, q] <:+: L) : p.1 ≠ q.1 := by
  induction L with
  | nil => simp at hinf
  | cons a rest ih =>
    rcases infix_cons_iff.1 hinf with ⟨t, ht⟩ | htail
    · cases rest with
      | nil => simp at ht
      | cons b rest' =>
        simp only [cons_append, cons.injEq] at ht
        rcases ht with ⟨rfl, rfl, _⟩
        exact ha.1
    · cases rest with
      | nil => simp at htail
      | cons b rest' => exact ih ha.2 htail

lemma valid_mem_lt {i x : ℕ} {L : List (Bool × List ℕ)} {p : Bool × List ℕ}
    (hv : ValidBlks i L) (hp : p ∈ L) (hx : x ∈ p.2) :
    (p.1 = true → x < i) ∧ (p.1 = false → i ≤ x) := by
  have h := (hv p hp).2 x hx
  constructor
  · intro ht; rw [ht] at h; exact of_decide_eq_true h
  · intro hf; rw [hf] at h; have := of_decide_eq_false h; omega

lemma head?_mem {α : Type*} {l : List α} {x : α} (h : l.head? = some x) : x ∈ l := by
  cases l with
  | nil => simp at h
  | cons a t => simp at h; subst h; exact mem_cons_self ..

lemma getLast?_mem {α : Type*} {l : List α} {x : α} (h : l.getLast? = some x) : x ∈ l := by
  have hne : l ≠ [] := by rintro rfl; simp at h
  rw [getLast?_eq_some_getLast hne, Option.some.injEq] at h
  subst h
  exact getLast_mem hne

lemma mem_dropLast_iff_exists_next {α : Type*} {L : List α} {p : α} :
    (∃ q, [p, q] <:+: L) ↔ p ∈ L.dropLast := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [dropLast_singleton, not_mem_nil, iff_false, not_exists]
      intro q h
      have := h.length_le
      simp at this
    | cons b rest' =>
      simp only [dropLast_cons_of_ne_nil (cons_ne_nil b rest'), mem_cons]
      constructor
      · rintro ⟨q, hinf⟩
        rcases infix_cons_iff.1 hinf with ⟨t, ht⟩ | htail
        · simp only [cons_append, cons.injEq] at ht
          exact Or.inl ht.1
        · exact Or.inr (ih.1 ⟨q, htail⟩)
      · rintro (rfl | hmem)
        · exact ⟨b, ⟨[], rest', by simp⟩⟩
        · obtain ⟨q, hq⟩ := ih.2 hmem
          exact ⟨q, infix_cons hq⟩

lemma mem_cons_not_head_iff {α : Type*} {L : List α} {q : α} :
    (L.head? = some q ∨ ∃ p, [p, q] <:+: L) ↔ q ∈ L := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    simp only [head?_cons, Option.some.injEq, mem_cons]
    constructor
    · rintro (rfl | ⟨p, hinf⟩)
      · exact Or.inl rfl
      · exact Or.inr (by
          rcases infix_cons_iff.1 hinf with ⟨t, ht⟩ | htail
          · cases rest with
            | nil => simp at ht
            | cons b rest' =>
              simp only [cons_append, cons.injEq] at ht
              rcases ht with ⟨_, rfl, _⟩
              exact mem_cons_self ..
          · exact ih.1 (Or.inr ⟨p, htail⟩))
    · rintro (rfl | hmem)
      · exact Or.inl rfl
      · right
        rcases ih.2 hmem with hhd | ⟨p, hinf⟩
        · cases rest with
          | nil => simp at hhd
          | cons b rest' =>
            simp only [head?_cons, Option.some.injEq] at hhd
            subst hhd
            exact ⟨a, ⟨[], rest', by simp⟩⟩
        · exact ⟨p, infix_cons hinf⟩

lemma descentBottoms_cons_flatBlks {i : ℕ} {L : List (Bool × List ℕ)}
    (hv : ValidBlks i L) (ha : Alt L) (hni : i ∉ flatBlks L) :
    descentBottoms (i :: flatBlks L) =
      {y | (∃ p ∈ L, y ∈ descentBottoms p.2) ∨ (∃ blk, (true, blk) ∈ L ∧ blk.head? = some y)} := by
  have hne : ∀ p ∈ L, p.2 ≠ [] := fun p hp => (hv p hp).1
  ext y
  simp only [descentBottoms, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hinf, hyx⟩
    rcases (infix_pair_cons_flatBlks hne).1 hinf with
      ⟨rfl, p, hhd, hpy⟩ | ⟨p, hp, hinfp⟩ | ⟨p, q, hpq, hpx, hqy⟩
    · have hp : p ∈ L := head?_mem hhd
      have hy := head?_mem hpy
      have hdec := (hv p hp).2 y hy
      have htrue : p.1 = true := by rw [← hdec]; exact decide_eq_true hyx
      right
      refine ⟨p.2, ?_, hpy⟩
      cases p; simp_all
    · exact Or.inl ⟨p, hp, x, hinfp, hyx⟩
    · have hp : p ∈ L := hpq.subset (by simp)
      have hq : q ∈ L := hpq.subset (by simp)
      have hx := getLast?_mem hpx
      have hy := head?_mem hqy
      have hne_b := alt_infix_ne ha hpq
      have hq_true : q.1 = true := by
        cases hq1 : q.1
        · have hp1 : p.1 = true := by cases hp' : p.1 <;> simp_all
          have h1 := (valid_mem_lt hv hp hx).1 hp1
          have h2 := (valid_mem_lt hv hq hy).2 hq1
          omega
        · rfl
      right
      refine ⟨q.2, ?_, hqy⟩
      cases q; simp_all
  · rintro (⟨p, hp, x, hinfp, hyx⟩ | ⟨blk, hmem, hhd⟩)
    · exact ⟨x, (infix_pair_cons_flatBlks hne).2 (Or.inr (Or.inl ⟨p, hp, hinfp⟩)), hyx⟩
    · have hy : y ∈ blk := head?_mem hhd
      have hyi : y < i := (valid_mem_lt hv hmem hy).1 rfl
      rcases mem_cons_not_head_iff.2 hmem with hLhd | ⟨p, hpq⟩
      · exact ⟨i, (infix_pair_cons_flatBlks hne).2 (Or.inl ⟨rfl, (true, blk), hLhd, hhd⟩), hyi⟩
      · have hp : p ∈ L := hpq.subset (by simp)
        have hpne : p.2 ≠ [] := hne p hp
        have hlast_eq : p.2.getLast? = some (p.2.getLast hpne) := getLast?_eq_some_getLast hpne
        have hne_b : p.1 ≠ true := alt_infix_ne ha hpq
        have hp1 : p.1 = false := by cases h : p.1 <;> simp_all
        have hge : i ≤ p.2.getLast hpne := (valid_mem_lt hv hp (getLast_mem hpne)).2 hp1
        exact ⟨p.2.getLast hpne,
          (infix_pair_cons_flatBlks hne).2 (Or.inr (Or.inr ⟨p, (true, blk), hpq, hlast_eq, hhd⟩)),
          by omega⟩

lemma ascentTops_cons_flatBlks {i : ℕ} {L : List (Bool × List ℕ)}
    (hv : ValidBlks i L) (ha : Alt L) (hni : i ∉ flatBlks L) :
    ascentTops (i :: flatBlks L) =
      {y | (∃ p ∈ L, y ∈ ascentTops p.2) ∨ (∃ blk, (false, blk) ∈ L ∧ blk.head? = some y)} := by
  have hne : ∀ p ∈ L, p.2 ≠ [] := fun p hp => (hv p hp).1
  ext y
  simp only [ascentTops, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hinf, hxy⟩
    rcases (infix_pair_cons_flatBlks hne).1 hinf with
      ⟨rfl, p, hhd, hpy⟩ | ⟨p, hp, hinfp⟩ | ⟨p, q, hpq, hpx, hqy⟩
    · have hp : p ∈ L := head?_mem hhd
      have hy := head?_mem hpy
      have hdec := (hv p hp).2 y hy
      have hfalse : p.1 = false := by rw [← hdec]; exact decide_eq_false (by omega)
      right
      refine ⟨p.2, ?_, hpy⟩
      cases p; simp_all
    · exact Or.inl ⟨p, hp, x, hinfp, hxy⟩
    · have hp : p ∈ L := hpq.subset (by simp)
      have hq : q ∈ L := hpq.subset (by simp)
      have hx := getLast?_mem hpx
      have hy := head?_mem hqy
      have hne_b := alt_infix_ne ha hpq
      have hq_false : q.1 = false := by
        cases hq1 : q.1
        · rfl
        · have hp1 : p.1 = false := by cases hp' : p.1 <;> simp_all
          have h1 := (valid_mem_lt hv hp hx).2 hp1
          have h2 := (valid_mem_lt hv hq hy).1 hq1
          omega
      right
      refine ⟨q.2, ?_, hqy⟩
      cases q; simp_all
  · rintro (⟨p, hp, x, hinfp, hxy⟩ | ⟨blk, hmem, hhd⟩)
    · exact ⟨x, (infix_pair_cons_flatBlks hne).2 (Or.inr (Or.inl ⟨p, hp, hinfp⟩)), hxy⟩
    · have hy : y ∈ blk := head?_mem hhd
      have hyi : i ≤ y := (valid_mem_lt hv hmem hy).2 rfl
      have hyne : y ≠ i := fun h => hni (by
        rw [← h]; exact mem_flatten.2 ⟨blk, mem_map.2 ⟨(false, blk), hmem, rfl⟩, hy⟩)
      rcases mem_cons_not_head_iff.2 hmem with hLhd | ⟨p, hpq⟩
      · exact ⟨i, (infix_pair_cons_flatBlks hne).2 (Or.inl ⟨rfl, (false, blk), hLhd, hhd⟩), by omega⟩
      · have hp : p ∈ L := hpq.subset (by simp)
        have hpne : p.2 ≠ [] := hne p hp
        have hlast_eq : p.2.getLast? = some (p.2.getLast hpne) := getLast?_eq_some_getLast hpne
        have hne_b : p.1 ≠ false := alt_infix_ne ha hpq
        have hp1 : p.1 = true := by cases h : p.1 <;> simp_all
        have hlt : p.2.getLast hpne < i := (valid_mem_lt hv hp (getLast_mem hpne)).1 hp1
        exact ⟨p.2.getLast hpne,
          (infix_pair_cons_flatBlks hne).2 (Or.inr (Or.inr ⟨p, (false, blk), hpq, hlast_eq, hhd⟩)),
          by omega⟩

lemma descentTops_cons_flatBlks {i : ℕ} {L : List (Bool × List ℕ)}
    (hv : ValidBlks i L) (ha : Alt L) (hni : i ∉ flatBlks L) :
    descentTops (i :: flatBlks L) =
      {x | (∃ p ∈ L, x ∈ descentTops p.2) ∨
           (x = i ∧ L.head?.map Prod.fst = some true) ∨
           (∃ blk, (false, blk) ∈ L.dropLast ∧ blk.getLast? = some x)} := by
  have hne : ∀ p ∈ L, p.2 ≠ [] := fun p hp => (hv p hp).1
  ext x
  simp only [descentTops, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, hinf, hyx⟩
    rcases (infix_pair_cons_flatBlks hne).1 hinf with
      ⟨rfl, p, hhd, hpy⟩ | ⟨p, hp, hinfp⟩ | ⟨p, q, hpq, hpx, hqy⟩
    · have hp : p ∈ L := head?_mem hhd
      have hy := head?_mem hpy
      have hdec := (hv p hp).2 y hy
      have htrue : p.1 = true := by rw [← hdec]; exact decide_eq_true hyx
      exact Or.inr (Or.inl ⟨rfl, by simp [hhd, htrue]⟩)
    · exact Or.inl ⟨p, hp, y, hinfp, hyx⟩
    · have hp : p ∈ L := hpq.subset (by simp)
      have hq : q ∈ L := hpq.subset (by simp)
      have hx := getLast?_mem hpx
      have hy := head?_mem hqy
      have hne_b := alt_infix_ne ha hpq
      have hp_false : p.1 = false := by
        cases hp1 : p.1
        · rfl
        · have hq1 : q.1 = false := by cases hq' : q.1 <;> simp_all
          have h1 := (valid_mem_lt hv hp hx).1 hp1
          have h2 := (valid_mem_lt hv hq hy).2 hq1
          omega
      refine Or.inr (Or.inr ⟨p.2, ?_, hpx⟩)
      have hp_dl : p ∈ L.dropLast := mem_dropLast_iff_exists_next.1 ⟨q, hpq⟩
      cases p; simp_all
  · rintro (⟨p, hp, y, hinfp, hyx⟩ | ⟨hxi, hhd⟩ | ⟨blk, hdl, hlast⟩)
    · exact ⟨y, (infix_pair_cons_flatBlks hne).2 (Or.inr (Or.inl ⟨p, hp, hinfp⟩)), hyx⟩
    · subst hxi
      cases L with
      | nil => simp at hhd
      | cons p rest =>
        simp only [head?_cons, Option.map_some, Option.some.injEq] at hhd
        have hpne := hne p (mem_cons_self ..)
        rcases exists_cons_of_ne_nil hpne with ⟨y, t, hpeq⟩
        have hy : y ∈ p.2 := by simp [hpeq]
        have hyi : y < x := (valid_mem_lt hv (mem_cons_self ..) hy).1 hhd
        exact ⟨y, (infix_pair_cons_flatBlks hne).2 (Or.inl ⟨rfl, p, rfl, by simp [hpeq]⟩), hyi⟩
    · obtain ⟨q, hpq⟩ := mem_dropLast_iff_exists_next.2 hdl
      have hp : (false, blk) ∈ L := hpq.subset (by simp)
      have hq : q ∈ L := hpq.subset (by simp)
      have hqne := hne q hq
      rcases exists_cons_of_ne_nil hqne with ⟨y, t, hqeq⟩
      have hne_b : false ≠ q.1 := alt_infix_ne ha hpq
      have hq1 : q.1 = true := by cases h : q.1 <;> simp_all
      have hyi : y < i := (valid_mem_lt hv hq (by simp [hqeq])).1 hq1
      have hxi : i ≤ x := (valid_mem_lt hv hp (getLast?_mem hlast)).2 rfl
      exact ⟨y,
        (infix_pair_cons_flatBlks hne).2 (Or.inr (Or.inr ⟨(false, blk), q, hpq, hlast, by simp [hqeq]⟩)),
        by omega⟩

lemma filter_false_dropLast_replaceSmall : ∀ (L : List (Bool × List ℕ)) (ss : List (List ℕ)),
    ((replaceSmall L ss).dropLast).filter (fun p => !p.1) = (L.dropLast).filter (fun p => !p.1)
  | [], _ => rfl
  | [(true, _)], _ :: _ => rfl
  | [(true, _)], [] => rfl
  | [(false, _)], _ => rfl
  | (true, _) :: q :: rest, _ :: ss => by
    have h1 : replaceSmall (q :: rest) ss ≠ [] := by
      cases q with
      | mk b blk => cases b <;> cases ss <;> simp [replaceSmall]
    simp only [replaceSmall, dropLast_cons_of_ne_nil h1, dropLast_cons_of_ne_nil (cons_ne_nil q rest),
      filter_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact filter_false_dropLast_replaceSmall (q :: rest) ss
  | (true, _) :: q :: rest, [] => by
    have h1 : replaceSmall (q :: rest) [] ≠ [] := by
      cases q with
      | mk b blk => cases b <;> simp [replaceSmall]
    simp only [replaceSmall, dropLast_cons_of_ne_nil h1, dropLast_cons_of_ne_nil (cons_ne_nil q rest),
      filter_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact filter_false_dropLast_replaceSmall (q :: rest) []
  | (false, blk) :: q :: rest, ss => by
    have h1 : replaceSmall (q :: rest) ss ≠ [] := by
      cases q with
      | mk b blk' => cases b <;> cases ss <;> simp [replaceSmall]
    simp only [replaceSmall, dropLast_cons_of_ne_nil h1, dropLast_cons_of_ne_nil (cons_ne_nil q rest),
      filter_cons, Bool.not_false, ↓reduceIte, cons.injEq, true_and]
    exact filter_false_dropLast_replaceSmall (q :: rest) ss

lemma blockOp_stats {i : ℕ} {asc : Bool} {w : List ℕ} (hnd : w.Nodup) :
    descentTops (blockOp i asc w) = descentTops w ∧
    descentBottoms (blockOp i asc w) = descentBottoms w ∧
    ascentTops (blockOp i asc w) = ascentTops w := by
  unfold blockOp
  cases hsp : splitAtVal i w with
  | none => exact ⟨rfl, rfl, rfl⟩
  | some ps =>
    rcases ps with ⟨pre, suf⟩
    obtain ⟨hw, _⟩ := splitAtVal_some.1 hsp
    subst hw
    have hni_suf : i ∉ suf := by
      have := (nodup_append.1 hnd).2.1
      exact (nodup_cons.1 this).1
    set L := splitBlocks i suf
    set ss := sortBlks asc (smallBlks L)
    set L' := replaceSmall L ss
    obtain ⟨hv, ha, hf⟩ := splitBlocks_spec i suf
    have hperm_ss : ss.Perm (smallBlks L) := sortBlks_perm asc _
    have hperm_L : L'.Perm L := replaceSmall_perm hperm_ss
    have hv' : ValidBlks i L' := validBlks_replaceSmall hv hperm_ss
    have hfst : L'.map Prod.fst = L.map Prod.fst := replaceSmall_map_fst L ss
    have ha' : Alt L' := (alt_of_map_fst hfst).2 ha
    have hni : i ∉ flatBlks L := by rwa [hf]
    have hni' : i ∉ flatBlks L' := fun h => hni ((flatBlks_replaceSmall_perm hperm_ss).subset h)
    have hDT_suf : descentTops (i :: flatBlks L') = descentTops (i :: flatBlks L) := by
      rw [descentTops_cons_flatBlks hv' ha' hni', descentTops_cons_flatBlks hv ha hni]
      ext x
      simp only [Set.mem_ofPred_eq]
      have hhd_eq : L'.head?.map Prod.fst = L.head?.map Prod.fst := by
        cases hL : L with
        | nil =>
          have : L' = [] := by
            have := congrArg List.length hfst; simp [hL] at this; exact this
          simp [this]
        | cons p rest =>
          cases hL' : L' with
          | nil =>
            have := congrArg List.length hfst; simp [hL, hL'] at this
          | cons q rest' =>
            simp only [hL, hL', map_cons, cons.injEq] at hfst
            simp [hfst.1]
      have hdl_eq : ∀ blk, (false, blk) ∈ L'.dropLast ↔ (false, blk) ∈ L.dropLast := by
        intro blk
        have hf_eq := filter_false_dropLast_replaceSmall L ss
        have h1 : (false, blk) ∈ L'.dropLast ↔ (false, blk) ∈ L'.dropLast.filter (fun p => !p.1) := by
          simp
        have h2 : (false, blk) ∈ L.dropLast ↔ (false, blk) ∈ L.dropLast.filter (fun p => !p.1) := by
          simp
        rw [h1, h2, hf_eq]
      constructor
      · rintro (⟨p, hp, h⟩ | ⟨rfl, h⟩ | ⟨blk, h1, h2⟩)
        · exact Or.inl ⟨p, hperm_L.subset hp, h⟩
        · exact Or.inr (Or.inl ⟨rfl, by rwa [← hhd_eq]⟩)
        · exact Or.inr (Or.inr ⟨blk, (hdl_eq blk).1 h1, h2⟩)
      · rintro (⟨p, hp, h⟩ | ⟨rfl, h⟩ | ⟨blk, h1, h2⟩)
        · exact Or.inl ⟨p, hperm_L.symm.subset hp, h⟩
        · exact Or.inr (Or.inl ⟨rfl, by rwa [hhd_eq]⟩)
        · exact Or.inr (Or.inr ⟨blk, (hdl_eq blk).2 h1, h2⟩)
    have hDB_suf : descentBottoms (i :: flatBlks L') = descentBottoms (i :: flatBlks L) := by
      rw [descentBottoms_cons_flatBlks hv' ha' hni', descentBottoms_cons_flatBlks hv ha hni]
      ext y
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro (⟨p, hp, h⟩ | ⟨blk, h1, h2⟩)
        · exact Or.inl ⟨p, hperm_L.subset hp, h⟩
        · exact Or.inr ⟨blk, hperm_L.subset h1, h2⟩
      · rintro (⟨p, hp, h⟩ | ⟨blk, h1, h2⟩)
        · exact Or.inl ⟨p, hperm_L.symm.subset hp, h⟩
        · exact Or.inr ⟨blk, hperm_L.symm.subset h1, h2⟩
    have hAT_suf : ascentTops (i :: flatBlks L') = ascentTops (i :: flatBlks L) := by
      rw [ascentTops_cons_flatBlks hv' ha' hni', ascentTops_cons_flatBlks hv ha hni]
      ext y
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro (⟨p, hp, h⟩ | ⟨blk, h1, h2⟩)
        · exact Or.inl ⟨p, hperm_L.subset hp, h⟩
        · exact Or.inr ⟨blk, hperm_L.subset h1, h2⟩
      · rintro (⟨p, hp, h⟩ | ⟨blk, h1, h2⟩)
        · exact Or.inl ⟨p, hperm_L.symm.subset hp, h⟩
        · exact Or.inr ⟨blk, hperm_L.symm.subset h1, h2⟩
    have hf' : suf = flatBlks L := hf.symm
    change descentTops (pre ++ i :: flatBlks L') = descentTops (pre ++ i :: suf) ∧
      descentBottoms (pre ++ i :: flatBlks L') = descentBottoms (pre ++ i :: suf) ∧
      ascentTops (pre ++ i :: flatBlks L') = ascentTops (pre ++ i :: suf)
    rw [hf']
    refine ⟨?_, ?_, ?_⟩
    · ext x
      simp only [descentTops, Set.mem_ofPred_eq, infix_pair_append_cons]
      have hx : (∃ y, [x, y] <:+: i :: flatBlks L' ∧ y < x) ↔
                (∃ y, [x, y] <:+: i :: flatBlks L ∧ y < x) :=
        Set.ext_iff.1 hDT_suf x
      constructor
      · rintro ⟨y, (h | h | h), hlt⟩
        · exact ⟨y, Or.inl h, hlt⟩
        · exact ⟨y, Or.inr (Or.inl h), hlt⟩
        · obtain ⟨y', hy', hlt'⟩ := hx.1 ⟨y, h, hlt⟩
          exact ⟨y', Or.inr (Or.inr hy'), hlt'⟩
      · rintro ⟨y, (h | h | h), hlt⟩
        · exact ⟨y, Or.inl h, hlt⟩
        · exact ⟨y, Or.inr (Or.inl h), hlt⟩
        · obtain ⟨y', hy', hlt'⟩ := hx.2 ⟨y, h, hlt⟩
          exact ⟨y', Or.inr (Or.inr hy'), hlt'⟩
    · ext y
      simp only [descentBottoms, Set.mem_ofPred_eq, infix_pair_append_cons]
      have hy : (∃ x, [x, y] <:+: i :: flatBlks L' ∧ y < x) ↔
                (∃ x, [x, y] <:+: i :: flatBlks L ∧ y < x) :=
        Set.ext_iff.1 hDB_suf y
      constructor
      · rintro ⟨x, (h | h | h), hlt⟩
        · exact ⟨x, Or.inl h, hlt⟩
        · exact ⟨x, Or.inr (Or.inl h), hlt⟩
        · obtain ⟨x', hx', hlt'⟩ := hy.1 ⟨x, h, hlt⟩
          exact ⟨x', Or.inr (Or.inr hx'), hlt'⟩
      · rintro ⟨x, (h | h | h), hlt⟩
        · exact ⟨x, Or.inl h, hlt⟩
        · exact ⟨x, Or.inr (Or.inl h), hlt⟩
        · obtain ⟨x', hx', hlt'⟩ := hy.2 ⟨x, h, hlt⟩
          exact ⟨x', Or.inr (Or.inr hx'), hlt'⟩
    · ext y
      simp only [ascentTops, Set.mem_ofPred_eq, infix_pair_append_cons]
      have hy : (∃ x, [x, y] <:+: i :: flatBlks L' ∧ x < y) ↔
                (∃ x, [x, y] <:+: i :: flatBlks L ∧ x < y) :=
        Set.ext_iff.1 hAT_suf y
      constructor
      · rintro ⟨x, (h | h | h), hlt⟩
        · exact ⟨x, Or.inl h, hlt⟩
        · exact ⟨x, Or.inr (Or.inl h), hlt⟩
        · obtain ⟨x', hx', hlt'⟩ := hy.1 ⟨x, h, hlt⟩
          exact ⟨x', Or.inr (Or.inr hx'), hlt'⟩
      · rintro ⟨x, (h | h | h), hlt⟩
        · exact ⟨x, Or.inl h, hlt⟩
        · exact ⟨x, Or.inr (Or.inl h), hlt⟩
        · obtain ⟨x', hx', hlt'⟩ := hy.2 ⟨x, h, hlt⟩
          exact ⟨x', Or.inr (Or.inr hx'), hlt'⟩

lemma runOp_stats {asc : Bool} : ∀ {m : ℕ} {w : List ℕ}, w.Nodup →
    descentTops (runOp asc m w) = descentTops w ∧
    descentBottoms (runOp asc m w) = descentBottoms w ∧
    ascentTops (runOp asc m w) = ascentTops w
  | 0, w, _ => ⟨rfl, rfl, rfl⟩
  | m + 1, w, hnd => by
    have h1 := blockOp_stats (i := m + 1) (asc := asc) hnd
    have hnd' : (blockOp (m + 1) asc w).Nodup := (blockOp_perm (m + 1) asc w).nodup_iff.2 hnd
    have h2 := runOp_stats (asc := asc) (m := m) hnd'
    exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

/-! ### Skeleton and skeleton preservation -/

def consNone : Option ℕ → List (Option ℕ) → List (Option ℕ)
  | none, none :: t => none :: t
  | x, t => x :: t

def collapseNone : List (Option ℕ) → List (Option ℕ)
  | [] => []
  | x :: t => consNone x (collapseNone t)

def skel (k : ℕ) (w : List ℕ) : List (Option ℕ) :=
  collapseNone (w.map (fun x => if k ≤ x then some x else none))

lemma collapseNone_append_right (a b : List (Option ℕ)) :
    collapseNone (a ++ b) = a.foldr consNone (collapseNone b) := by
  induction a with
  | nil => rfl
  | cons x t ih => simp [collapseNone, ih]

lemma collapseNone_append_left (a b : List (Option ℕ)) :
    collapseNone (a ++ b) = collapseNone (collapseNone a ++ b) := by
  induction a with
  | nil => rfl
  | cons x t ih =>
    simp only [cons_append, collapseNone]
    rw [ih]
    generalize collapseNone t = r
    cases x with
    | some v => simp [consNone, collapseNone]
    | none =>
      cases r with
      | nil => simp [consNone, collapseNone]
      | cons y r' =>
        cases y with
        | none =>
          simp only [consNone, cons_append, collapseNone]
          generalize collapseNone (r' ++ b) = s
          cases s with
          | nil => rfl
          | cons z s' => cases z <;> rfl
        | some v => simp [consNone, collapseNone]

lemma collapseNone_append_congr {a₁ a₂ b₁ b₂ : List (Option ℕ)}
    (ha : collapseNone a₁ = collapseNone a₂) (hb : collapseNone b₁ = collapseNone b₂) :
    collapseNone (a₁ ++ b₁) = collapseNone (a₂ ++ b₂) := by
  rw [collapseNone_append_left, ha, ← collapseNone_append_left,
      collapseNone_append_right, hb, ← collapseNone_append_right]

lemma skel_append_congr {k : ℕ} {a₁ a₂ b₁ b₂ : List ℕ}
    (ha : skel k a₁ = skel k a₂) (hb : skel k b₁ = skel k b₂) :
    skel k (a₁ ++ b₁) = skel k (a₂ ++ b₂) := by
  simp only [skel, map_append] at ha hb ⊢
  exact collapseNone_append_congr ha hb

lemma skel_all_lt {k : ℕ} : ∀ {blk : List ℕ}, blk ≠ [] → (∀ x ∈ blk, x < k) → skel k blk = [none]
  | [], hne, _ => absurd rfl hne
  | [a], _, hlt => by
    have h := hlt a (mem_cons_self ..)
    simp [skel, collapseNone, consNone, show ¬ (k ≤ a) by omega]
  | a :: b :: t, _, hlt => by
    have ha := hlt a (mem_cons_self ..)
    have ih := skel_all_lt (blk := b :: t) (cons_ne_nil b t)
      (fun x hx => hlt x (mem_cons_of_mem _ hx))
    simp only [skel, map_cons, collapseNone, show ¬ (k ≤ a) by omega, ↓reduceIte] at ih ⊢
    rw [ih]
    rfl

lemma skel_flatBlks_replaceSmall_aux {j k : ℕ} (hjk : j ≤ k) :
    ∀ (L : List (Bool × List ℕ)) (ss : List (List ℕ)),
      ValidBlks j L →
      (∀ s ∈ ss, s ≠ [] ∧ ∀ x ∈ s, x < j) →
      ss.length = (smallBlks L).length →
      skel k (flatBlks (replaceSmall L ss)) = skel k (flatBlks L)
  | [], _, _, _, _ => by simp [replaceSmall, flatBlks]
  | (true, blk) :: rest, [], _, _, hlen => by simp [smallBlks] at hlen
  | (true, blk) :: rest, s :: ss, hv, hss, hlen => by
    have hs_v := hss s (mem_cons_self ..)
    have hblk_v := hv (true, blk) (mem_cons_self ..)
    have hs_skel : skel k s = [none] :=
      skel_all_lt hs_v.1 (fun x hx => lt_of_lt_of_le (hs_v.2 x hx) hjk)
    have hblk_skel : skel k blk = [none] :=
      skel_all_lt hblk_v.1 (fun x hx => lt_of_lt_of_le (of_decide_eq_true (hblk_v.2 x hx)) hjk)
    have hlen' : ss.length = (smallBlks rest).length := by simpa [smallBlks] using hlen
    have ih := skel_flatBlks_replaceSmall_aux hjk rest ss
      (fun q hq => hv q (mem_cons_of_mem _ hq))
      (fun s' hs' => hss s' (mem_cons_of_mem _ hs')) hlen'
    change skel k (s ++ flatBlks (replaceSmall rest ss)) = skel k (blk ++ flatBlks rest)
    exact skel_append_congr (hs_skel.trans hblk_skel.symm) ih
  | (false, blk) :: rest, ss, hv, hss, hlen => by
    have hlen' : ss.length = (smallBlks rest).length := by simpa [smallBlks] using hlen
    have ih := skel_flatBlks_replaceSmall_aux hjk rest ss
      (fun q hq => hv q (mem_cons_of_mem _ hq)) hss hlen'
    change skel k (blk ++ flatBlks (replaceSmall rest ss)) = skel k (blk ++ flatBlks rest)
    exact skel_append_congr rfl ih

lemma skel_blockOp_le {j k : ℕ} (hjk : j ≤ k) (asc : Bool) (w : List ℕ) :
    skel k (blockOp j asc w) = skel k w := by
  unfold blockOp
  cases hsp : splitAtVal j w with
  | none => rfl
  | some ps =>
    rcases ps with ⟨pre, suf⟩
    obtain ⟨hw, _⟩ := splitAtVal_some.1 hsp
    subst hw
    obtain ⟨hv, _, hf⟩ := splitBlocks_spec j suf
    set L := splitBlocks j suf
    set ss := sortBlks asc (smallBlks L)
    have hperm : ss.Perm (smallBlks L) := sortBlks_perm asc _
    have hss : ∀ s ∈ ss, s ≠ [] ∧ ∀ x ∈ s, x < j := by
      intro s hs
      have hs' := hperm.subset hs
      simp only [smallBlks, mem_map, mem_filter] at hs'
      obtain ⟨⟨b, blk⟩, ⟨hmem, hb⟩, rfl⟩ := hs'
      have hvb := hv (b, blk) hmem
      exact ⟨hvb.1, fun x hx => of_decide_eq_true (by rw [← hb]; exact hvb.2 x hx)⟩
    have hflat := skel_flatBlks_replaceSmall_aux hjk L ss hv hss hperm.length_eq
    have hcons : skel k (j :: flatBlks (replaceSmall L ss)) = skel k (j :: flatBlks L) := by
      simpa using skel_append_congr (a₁ := [j]) (a₂ := [j]) rfl hflat
    change skel k (pre ++ j :: flatBlks (replaceSmall L ss)) = skel k (pre ++ j :: suf)
    rw [← hf]
    exact skel_append_congr rfl hcons

lemma skel_runOp_le {m k : ℕ} (hmk : m ≤ k) (asc : Bool) (w : List ℕ) :
    skel k (runOp asc m w) = skel k w := by
  induction m generalizing w with
  | zero => rfl
  | succ m ih =>
    simp only [runOp]
    rw [ih (by omega), skel_blockOp_le hmk]

lemma skel_one_eq_map {w : List ℕ} (h1 : ∀ x ∈ w, 1 ≤ x) :
    skel 1 w = w.map some := by
  induction w with
  | nil => rfl
  | cons a t ih =>
    have ha := h1 a (mem_cons_self ..)
    have ht := ih (fun x hx => h1 x (mem_cons_of_mem _ hx))
    simp only [skel, map_cons, collapseNone, ha, ↓reduceIte] at ht ⊢
    rw [ht]
    rfl

/-! ### Part 3B: Pattern avoidance and comparability invariants -/

def BlkLt (U V : List ℕ) : Prop := ∀ u ∈ U, ∀ v ∈ V, u < v

def BlkComp (L : List (List ℕ)) : Prop := L.Pairwise (fun U V => BlkLt U V ∨ BlkLt V U)

def BlkOrd (asc : Bool) (U V : List ℕ) : Prop := if asc then BlkLt U V else BlkLt V U

def smallBlksAt (j : ℕ) (w : List ℕ) : List (List ℕ) :=
  match splitAtVal j w with
  | none => []
  | some (_, suf) => smallBlks (splitBlocks j suf)

def NoPatAt (asc : Bool) (j : ℕ) (w : List ℕ) : Prop :=
  ∀ a c b, [j, a, c, b] <+ w → a < j → j < c → b < j →
    if asc then ¬ (b < a) else ¬ (a < b)

lemma pair_sub_of_mem {α : Type*} {x y : α} {L : List α} (h : y ∈ L) : [x, y] <+ x :: L :=
  Sublist.cons_cons x (singleton_sublist.2 h)

lemma split3_eq {x y z : ℕ} {l1 l2 : List ℕ} (h : [x, y, z] = l1 ++ l2) :
    (l1 = [] ∧ l2 = [x, y, z]) ∨ (l1 = [x] ∧ l2 = [y, z]) ∨ (l1 = [x, y] ∧ l2 = [z]) ∨
      (l1 = [x, y, z] ∧ l2 = []) := by
  rcases l1 with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l1⟩⟩⟩⟩ <;> simp_all

lemma split2_eq {x y : ℕ} {l1 l2 : List ℕ} (h : [x, y] = l1 ++ l2) :
    (l1 = [] ∧ l2 = [x, y]) ∨ (l1 = [x] ∧ l2 = [y]) ∨ (l1 = [x, y] ∧ l2 = []) := by
  rcases l1 with _ | ⟨a, _ | ⟨b, _ | ⟨c, l1⟩⟩⟩ <;> simp_all

lemma sub3_cons_flat {x y z : ℕ} {p : Bool × List ℕ} {L : List (Bool × List ℕ)}
    (h : [x, y, z] <+ flatBlks (p :: L)) :
    [x, y, z] <+ flatBlks L ∨ (x ∈ p.2 ∧ [y, z] <+ flatBlks L) ∨
      ([x, y] <+ p.2 ∧ z ∈ flatBlks L) ∨ [x, y, z] <+ p.2 := by
  change [x, y, z] <+ p.2 ++ flatBlks L at h
  rw [sublist_append_iff] at h
  obtain ⟨l1, l2, heq, h1, h2⟩ := h
  rcases split3_eq heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl h2
  · exact Or.inr (Or.inl ⟨singleton_sublist.1 h1, h2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h1, singleton_sublist.1 h2⟩))
  · exact Or.inr (Or.inr (Or.inr h1))

lemma sub2_cons_flat {x y : ℕ} {p : Bool × List ℕ} {L : List (Bool × List ℕ)}
    (h : [x, y] <+ flatBlks (p :: L)) :
    [x, y] <+ flatBlks L ∨ (x ∈ p.2 ∧ y ∈ flatBlks L) ∨ [x, y] <+ p.2 := by
  change [x, y] <+ p.2 ++ flatBlks L at h
  rw [sublist_append_iff] at h
  obtain ⟨l1, l2, heq, h1, h2⟩ := h
  rcases split2_eq heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl h2
  · exact Or.inr (Or.inl ⟨singleton_sublist.1 h1, singleton_sublist.1 h2⟩)
  · exact Or.inr (Or.inr h1)

lemma mem_flatBlks_iff {x : ℕ} {L : List (Bool × List ℕ)} :
    x ∈ flatBlks L ↔ ∃ p ∈ L, x ∈ p.2 := by
  simp only [flatBlks, mem_flatten, mem_map]
  constructor
  · rintro ⟨blk, ⟨p, hp, rfl⟩, hx⟩; exact ⟨p, hp, hx⟩
  · rintro ⟨p, hp, hx⟩; exact ⟨p.2, ⟨p, hp, rfl⟩, hx⟩

lemma sub3_flatBlks_to_small {j a c b : ℕ} (haj : a < j) (hjc : j < c) (hbj : b < j) :
    ∀ {L : List (Bool × List ℕ)}, ValidBlks j L → [a, c, b] <+ flatBlks L →
      ∃ U V, [U, V] <+ smallBlks L ∧ a ∈ U ∧ b ∈ V
  | [], _, h => by simp [flatBlks] at h
  | p :: L, hv, h => by
    have hv' : ValidBlks j L := fun q hq => hv q (mem_cons_of_mem _ hq)
    rcases sub3_cons_flat h with h1 | ⟨ha, hcb⟩ | ⟨hac, _⟩ | hacb
    · obtain ⟨U, V, hUV, haU, hbV⟩ := sub3_flatBlks_to_small haj hjc hbj hv' h1
      refine ⟨U, V, ?_, haU, hbV⟩
      cases hp1 : p.1
      · simpa [smallBlks, hp1] using hUV
      · simpa [smallBlks, hp1] using hUV.cons p.2
    · have hp1 : p.1 = true := by
        have := (hv p (mem_cons_self ..)).2 a ha
        rw [decide_eq_true haj] at this
        exact this.symm
      have hb_mem : b ∈ flatBlks L := hcb.subset (by simp)
      obtain ⟨q, hqL, hbq⟩ := mem_flatBlks_iff.1 hb_mem
      have hq1 : q.1 = true := by
        have := (hv' q hqL).2 b hbq
        rw [decide_eq_true hbj] at this
        exact this.symm
      have hq_sm : q.2 ∈ smallBlks L := by
        simp only [smallBlks, mem_map, mem_filter]
        exact ⟨q, ⟨hqL, hq1⟩, rfl⟩
      refine ⟨p.2, q.2, ?_, ha, hbq⟩
      simp only [smallBlks, filter_cons, hp1, ↓reduceIte, map_cons]
      exact pair_sub_of_mem hq_sm
    · have ha : a ∈ p.2 := hac.subset (by simp)
      have hc : c ∈ p.2 := hac.subset (by simp)
      have h1 := (hv p (mem_cons_self ..)).2 a ha
      have h2 := (hv p (mem_cons_self ..)).2 c hc
      rw [decide_eq_true haj] at h1
      rw [decide_eq_false (by omega)] at h2
      rw [← h1] at h2; cases h2
    · have ha : a ∈ p.2 := hacb.subset (by simp)
      have hc : c ∈ p.2 := hacb.subset (by simp)
      have h1 := (hv p (mem_cons_self ..)).2 a ha
      have h2 := (hv p (mem_cons_self ..)).2 c hc
      rw [decide_eq_true haj] at h1
      rw [decide_eq_false (by omega)] at h2
      rw [← h1] at h2; cases h2

lemma sub_smallBlks_to_L {U V : List ℕ} :
    ∀ {L : List (Bool × List ℕ)}, [U, V] <+ smallBlks L → [(true, U), (true, V)] <+ L
  | [], h => by simp [smallBlks] at h
  | (false, blk) :: L, h => by
    simp only [smallBlks, filter_cons, Bool.false_eq_true, ↓reduceIte] at h
    exact (sub_smallBlks_to_L h).cons _
  | (true, blk) :: L, h => by
    simp only [smallBlks, filter_cons, ↓reduceIte, map_cons] at h
    cases h with
    | cons _ h' => exact (sub_smallBlks_to_L h').cons _
    | cons_cons _ h' =>
      have hV : V ∈ smallBlks L := singleton_sublist.1 h'
      simp only [smallBlks, mem_map, mem_filter] at hV
      obtain ⟨⟨b, blk'⟩, ⟨hm, hb⟩, rfl⟩ := hV
      subst hb
      exact pair_sub_of_mem hm

lemma alt_pair_true_exists_false {U V : List ℕ} :
    ∀ {L : List (Bool × List ℕ)}, Alt L → [(true, U), (true, V)] <+ L →
      ∃ B, [(true, U), (false, B), (true, V)] <+ L
  | [], _, h => by simp at h
  | p :: rest, ha, h => by
    have ha_rest : Alt rest := by cases rest with | nil => trivial | cons q rest' => exact ha.2
    cases h with
    | cons _ h' =>
      obtain ⟨B, hB⟩ := alt_pair_true_exists_false ha_rest h'
      exact ⟨B, hB.cons p⟩
    | cons_cons _ h' =>
      have hV : (true, V) ∈ rest := singleton_sublist.1 h'
      cases rest with
      | nil => simp at hV
      | cons q rest' =>
        have hne : true ≠ q.1 := ha.1
        have hq1 : q.1 = false := by cases hq : q.1 <;> simp_all
        rcases mem_cons.1 hV with heq | hV'
        · rw [← heq] at hq1; cases hq1
        · refine ⟨q.2, ?_⟩
          rcases q with ⟨qb, qblk⟩
          subst hq1
          exact Sublist.cons_cons _ (Sublist.cons_cons _ (singleton_sublist.2 hV'))

lemma flatBlks_sub_of_sub3 {p q r : Bool × List ℕ} {L : List (Bool × List ℕ)}
    (h : [p, q, r] <+ L) {a c b : ℕ} (ha : a ∈ p.2) (hc : c ∈ q.2) (hb : b ∈ r.2) :
    [a, c, b] <+ flatBlks L := by
  have h1 : p.2 ++ q.2 ++ r.2 <+ flatBlks L := by
    have := (h.map Prod.snd).flatten
    simpa [flatBlks, append_assoc] using this
  have h2 : [a] ++ [c] ++ [b] <+ p.2 ++ q.2 ++ r.2 :=
    ((singleton_sublist.2 ha).append (singleton_sublist.2 hc)).append (singleton_sublist.2 hb)
  exact h2.trans h1

lemma sub3_flatBlks_of_small {j a b : ℕ} {L : List (Bool × List ℕ)}
    (hv : ValidBlks j L) (ha : Alt L) (hni : j ∉ flatBlks L)
    {U V : List ℕ} (hUV : [U, V] <+ smallBlks L) (haU : a ∈ U) (hbV : b ∈ V) :
    ∃ c, j < c ∧ [a, c, b] <+ flatBlks L := by
  obtain ⟨B, hB⟩ := alt_pair_true_exists_false ha (sub_smallBlks_to_L hUV)
  have hBmem : (false, B) ∈ L := hB.subset (by simp)
  have hBne : B ≠ [] := (hv (false, B) hBmem).1
  rcases exists_cons_of_ne_nil hBne with ⟨c, ct, hBeq⟩
  have hcB : c ∈ B := by simp [hBeq]
  have hjc_le : j ≤ c := (valid_mem_lt hv hBmem hcB).2 rfl
  have hcj : c ≠ j := fun h => hni (mem_flatBlks_iff.2 ⟨(false, B), hBmem, h ▸ hcB⟩)
  exact ⟨c, by omega, flatBlks_sub_of_sub3 hB haU hcB hbV⟩

lemma sub4_append_cons_of_not_mem {j a c b : ℕ} {pre suf : List ℕ} (hni : j ∉ pre) :
    [j, a, c, b] <+ pre ++ j :: suf ↔ [a, c, b] <+ suf := by
  constructor
  · intro h
    rw [sublist_append_iff] at h
    obtain ⟨l1, l2, heq, h1, h2⟩ := h
    cases l1 with
    | nil =>
      simp only [nil_append] at heq
      subst heq
      cases h2 with
      | cons _ h' => exact (sublist_cons_self j _).trans h'
      | cons_cons _ h' => exact h'
    | cons x l1' =>
      simp only [cons_append, cons.injEq] at heq
      rcases heq with ⟨rfl, _⟩
      exact absurd (h1.subset (mem_cons_self ..)) hni
  · intro h
    exact (Sublist.cons_cons j h).trans (sublist_append_right pre (j :: suf))

lemma noPatAt_iff_pairwise {asc : Bool} {j : ℕ} {w : List ℕ} (hnd : w.Nodup) :
    NoPatAt asc j w ↔ (smallBlksAt j w).Pairwise (BlkOrd asc) := by
  unfold smallBlksAt NoPatAt
  cases hsp : splitAtVal j w with
  | none =>
    have hni : j ∉ w := splitAtVal_none.1 hsp
    simp only [Pairwise.nil, iff_true]
    intro a c b hsub _ _ _
    exact absurd (hsub.subset (by simp)) hni
  | some ps =>
    rcases ps with ⟨pre, suf⟩
    obtain ⟨hw, hni_pre⟩ := splitAtVal_some.1 hsp
    subst hw
    have hni_suf : j ∉ suf := (nodup_cons.1 (nodup_append.1 hnd).2.1).1
    obtain ⟨hv, ha, hf⟩ := splitBlocks_spec j suf
    have hni_flat : j ∉ flatBlks (splitBlocks j suf) := by rwa [hf]
    rw [pairwise_iff_forall_sublist]
    constructor
    · intro hno U V hUV
      have hUmem : (true, U) ∈ splitBlocks j suf := (sub_smallBlks_to_L hUV).subset (by simp)
      have hVmem : (true, V) ∈ splitBlocks j suf := (sub_smallBlks_to_L hUV).subset (by simp)
      have hdisj : ∀ u ∈ U, ∀ v ∈ V, u ≠ v := by
        intro u hu v hv'
        have h1 : U ++ V <+ suf := by
          rw [← hf]
          have := ((sub_smallBlks_to_L hUV).map Prod.snd).flatten
          simpa [flatBlks] using this
        have hnd_uv : (U ++ V).Nodup := h1.nodup (nodup_cons.1 (nodup_append.1 hnd).2.1).2
        exact (nodup_append.1 hnd_uv).2.2 u hu v hv'
      cases asc
      · simp only [BlkOrd, Bool.false_eq_true, ↓reduceIte, BlkLt]
        intro v hv' u hu
        obtain ⟨c, hjc, hsub3⟩ := sub3_flatBlks_of_small hv ha hni_flat hUV hu hv'
        rw [hf] at hsub3
        have hsub4 : [j, u, c, v] <+ pre ++ j :: suf := (sub4_append_cons_of_not_mem hni_pre).2 hsub3
        have huj : u < j := (valid_mem_lt hv hUmem hu).1 rfl
        have hvj : v < j := (valid_mem_lt hv hVmem hv').1 rfl
        have hnot := hno u c v hsub4 huj hjc hvj
        simp only [Bool.false_eq_true, ↓reduceIte] at hnot
        have hne := hdisj u hu v hv'
        omega
      · simp only [BlkOrd, ↓reduceIte, BlkLt]
        intro u hu v hv'
        obtain ⟨c, hjc, hsub3⟩ := sub3_flatBlks_of_small hv ha hni_flat hUV hu hv'
        rw [hf] at hsub3
        have hsub4 : [j, u, c, v] <+ pre ++ j :: suf := (sub4_append_cons_of_not_mem hni_pre).2 hsub3
        have huj : u < j := (valid_mem_lt hv hUmem hu).1 rfl
        have hvj : v < j := (valid_mem_lt hv hVmem hv').1 rfl
        have hnot := hno u c v hsub4 huj hjc hvj
        simp only [↓reduceIte] at hnot
        have hne := hdisj u hu v hv'
        omega
    · intro hpw a c b hsub4 haj hjc hbj
      have hsub3 : [a, c, b] <+ flatBlks (splitBlocks j suf) := by
        rw [hf]; exact (sub4_append_cons_of_not_mem hni_pre).1 hsub4
      obtain ⟨U, V, hUV, haU, hbV⟩ := sub3_flatBlks_to_small haj hjc hbj hv hsub3
      have hord := hpw hUV
      cases asc
      · simp only [BlkOrd, Bool.false_eq_true, ↓reduceIte, BlkLt] at hord ⊢
        have := hord b hbV a haU
        omega
      · simp only [BlkOrd, ↓reduceIte, BlkLt] at hord ⊢
        have := hord a haU b hbV
        omega

lemma not_contains3142_iff (w : List ℕ) : ¬ Contains3142 w ↔ ∀ j, NoPatAt false j w := by
  constructor
  · intro hav j a c b hsub haj hjc hbj hab
    exact hav ⟨j, a, c, b, hsub, hab, hbj, hjc⟩
  · rintro hall ⟨j, a, c, b, hsub, hab, hbj, hjc⟩
    exact hall j a c b hsub (lt_trans hab hbj) hjc hbj hab

lemma not_contains3241_iff (w : List ℕ) : ¬ Contains3241 w ↔ ∀ j, NoPatAt true j w := by
  constructor
  · intro hav j a c b hsub haj hjc hbj hba
    exact hav ⟨j, a, c, b, hsub, hba, haj, hjc⟩
  · rintro hall ⟨j, a, c, b, hsub, hba, haj, hjc⟩
    exact hall j a c b hsub haj hjc (lt_trans hba haj) hba

lemma blkComp_of_pairwise_blkOrd {asc : Bool} {L : List (List ℕ)}
    (h : L.Pairwise (BlkOrd asc)) : BlkComp L := by
  refine h.imp ?_
  intro U V hord
  cases asc
  · exact Or.inr hord
  · exact Or.inl hord

lemma blkComp_perm {L M : List (List ℕ)} (hp : M.Perm L) (hc : BlkComp L) : BlkComp M := by
  exact (hp.pairwise_iff (fun {a b} h => h.symm)).2 hc

lemma sortBlks_pairwise_blkOrd {asc : Bool} {ss : List (List ℕ)}
    (hc : BlkComp ss) (hne : ∀ U ∈ ss, U ≠ []) :
    (sortBlks asc ss).Pairwise (BlkOrd asc) := by
  have hperm : (sortBlks asc ss).Perm ss := sortBlks_perm asc ss
  have hc' : (sortBlks asc ss).Pairwise (fun U V => BlkLt U V ∨ BlkLt V U) := blkComp_perm hperm hc
  have hms : (sortBlks asc ss).Pairwise
      (fun U V => if asc then hd U ≤ hd V else hd V ≤ hd U) := by
    cases asc
    · have := pairwise_mergeSort (le := fun U V => decide (hd V ≤ hd U))
        (by intro a b c h1 h2; simp only [decide_eq_true_eq] at *; omega)
        (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) ss
      simpa [sortBlks] using this
    · have := pairwise_mergeSort (le := fun U V => decide (hd U ≤ hd V))
        (by intro a b c h1 h2; simp only [decide_eq_true_eq] at *; omega)
        (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) ss
      simpa [sortBlks] using this
  rw [pairwise_iff_forall_sublist] at hc' hms ⊢
  intro U V hUV
  have hcomp := hc' hUV
  have hle := hms hUV
  have hUmem : hd U ∈ U := hd_mem (hne U (hperm.subset (hUV.subset (by simp))))
  have hVmem : hd V ∈ V := hd_mem (hne V (hperm.subset (hUV.subset (by simp))))
  cases asc
  · simp only [Bool.false_eq_true, ↓reduceIte] at hle
    simp only [BlkOrd, Bool.false_eq_true, ↓reduceIte]
    rcases hcomp with hlt | hgt
    · have := hlt (hd U) hUmem (hd V) hVmem; omega
    · exact hgt
  · simp only [↓reduceIte] at hle
    simp only [BlkOrd, ↓reduceIte]
    rcases hcomp with hlt | hgt
    · exact hlt
    · have := hgt (hd V) hVmem (hd U) hUmem; omega

lemma smallBlksAt_blockOp_self {i : ℕ} {asc : Bool} {w : List ℕ} :
    smallBlksAt i (blockOp i asc w) = sortBlks asc (smallBlksAt i w) := by
  unfold blockOp smallBlksAt
  cases hsp : splitAtVal i w with
  | none => simp [hsp, sortBlks]
  | some ps =>
    rcases ps with ⟨pre, suf⟩
    obtain ⟨hw, hni_pre⟩ := splitAtVal_some.1 hsp
    have hsp' : splitAtVal i (pre ++ i :: flatBlks (replaceSmall (splitBlocks i suf)
        (sortBlks asc (smallBlks (splitBlocks i suf))))) =
        some (pre, flatBlks (replaceSmall (splitBlocks i suf)
          (sortBlks asc (smallBlks (splitBlocks i suf))))) :=
      splitAtVal_some.2 ⟨rfl, hni_pre⟩
    rw [hsp']
    dsimp only
    obtain ⟨hv, ha, _⟩ := splitBlocks_spec i suf
    have hperm := sortBlks_perm asc (smallBlks (splitBlocks i suf))
    have hv' := validBlks_replaceSmall hv hperm
    have ha' := (alt_of_map_fst (replaceSmall_map_fst (splitBlocks i suf)
      (sortBlks asc (smallBlks (splitBlocks i suf))))).2 ha
    rw [splitBlocks_flatBlks i _ hv' ha', smallBlks_replaceSmall _ _ hperm.length_eq]

lemma blockOp_noPatAt_self {i : ℕ} {asc : Bool} {w : List ℕ}
    (hnd : w.Nodup) (hc : BlkComp (smallBlksAt i w)) :
    NoPatAt asc i (blockOp i asc w) := by
  have hnd' : (blockOp i asc w).Nodup := (blockOp_perm i asc w).nodup_iff.2 hnd
  rw [noPatAt_iff_pairwise hnd', smallBlksAt_blockOp_self]
  refine sortBlks_pairwise_blkOrd hc ?_
  intro U hU
  unfold smallBlksAt at hU
  cases hsp : splitAtVal i w with
  | none => simp [hsp] at hU
  | some ps =>
    rcases ps with ⟨pre, suf⟩
    simp only [hsp, smallBlks, mem_map, mem_filter] at hU
    obtain ⟨p, ⟨hp, _⟩, rfl⟩ := hU
    exact ((splitBlocks_spec i suf).1 p hp).1

/-! ### Helper lemmas for blockOp_preserves_noPatAt_gt and blockOp_preserves_comp_lt -/

lemma eq_of_perm_pairwise' {α : Type*} {r : α → α → Prop} (hr : ∀ a b, r a b → ¬ r b a) :
    ∀ {l₁ l₂ : List α}, l₁.Perm l₂ → l₁.Pairwise r → l₂.Pairwise r → l₁ = l₂
  | [], l₂, hp, _, _ => (nil_perm.1 hp).symm
  | a :: t₁, [], hp, _, _ => by simpa using hp.length_eq
  | a :: t₁, b :: t₂, hp, h1, h2 => by
    have hab : a = b := by
      by_contra hne
      have hb : b ∈ t₁ := by
        rcases mem_cons.1 (hp.symm.subset (mem_cons_self ..)) with h | h
        · exact absurd h.symm hne
        · exact h
      have ha : a ∈ t₂ := by
        rcases mem_cons.1 (hp.subset (mem_cons_self ..)) with h | h
        · exact absurd h hne
        · exact h
      exact hr a b ((pairwise_cons.1 h1).1 b hb) ((pairwise_cons.1 h2).1 a ha)
    subst hab
    rw [eq_of_perm_pairwise' hr (Perm.cons_inv hp) (pairwise_cons.1 h1).2
      (pairwise_cons.1 h2).2]

lemma blkOrd_asym {asc : Bool} {U V : List ℕ} (hU : U ≠ []) (hV : V ≠ [])
    (h1 : BlkOrd asc U V) (h2 : BlkOrd asc V U) : False := by
  have hu := hd_mem hU
  have hv := hd_mem hV
  cases asc <;> simp only [BlkOrd, Bool.false_eq_true, ↓reduceIte, BlkLt] at h1 h2
  · have := h1 _ hv _ hu; have := h2 _ hu _ hv; omega
  · have := h1 _ hu _ hv; have := h2 _ hv _ hu; omega

lemma filter_ge_flatBlks {i : ℕ} {L : List (Bool × List ℕ)} (hv : ValidBlks i L) :
    (flatBlks L).filter (fun x => decide (i ≤ x)) = flatBlks (L.filter (fun p => !p.1)) := by
  induction L with
  | nil => simp [flatBlks]
  | cons p rest ih =>
    rcases p with ⟨b, blk⟩
    have hv_rest : ValidBlks i rest := fun q hq => hv q (mem_cons_of_mem _ hq)
    have hmem := (hv (b, blk) (mem_cons_self ..)).2
    cases b
    · have hblk : blk.filter (fun x => decide (i ≤ x)) = blk := by
        rw [filter_eq_self]
        intro x hx
        have := hmem x hx
        have := of_decide_eq_false this
        exact decide_eq_true (by omega)
      simp only [flatBlks, map_cons, flatten_cons, filter_append, filter_cons, Bool.not_false,
        ↓reduceIte, hblk]
      exact congrArg (blk ++ ·) (ih hv_rest)
    · have hblk : blk.filter (fun x => decide (i ≤ x)) = [] := by
        rw [filter_eq_nil_iff]
        intro x hx
        have := of_decide_eq_true (hmem x hx)
        simp [show ¬ (i ≤ x) by omega]
      simp only [flatBlks, map_cons, flatten_cons, filter_append, filter_cons, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, hblk, nil_append]
      exact ih hv_rest

lemma sublist_ge_replaceSmall {i : ℕ} {L : List (Bool × List ℕ)} {ss : List (List ℕ)}
    (hv : ValidBlks i L) (hp : ss.Perm (smallBlks L)) {s : List ℕ}
    (hs : ∀ x ∈ s, i ≤ x) (hsub : s <+ flatBlks (replaceSmall L ss)) :
    s <+ flatBlks L := by
  have hv' := validBlks_replaceSmall hv hp
  have h1 : s.filter (fun x => decide (i ≤ x)) <+
      (flatBlks (replaceSmall L ss)).filter (fun x => decide (i ≤ x)) := hsub.filter _
  rw [filter_eq_self.2 (fun x hx => decide_eq_true (hs x hx)),
      filter_ge_flatBlks hv', filter_false_replaceSmall, ← filter_ge_flatBlks hv] at h1
  exact h1.trans (filter_sublist)

lemma replaceSmall_exists_small_sub {i : ℕ} :
    ∀ {L : List (Bool × List ℕ)} {ss : List (List ℕ)},
      ValidBlks i L →
      (∀ s ∈ ss, s ≠ [] ∧ ∀ x ∈ s, x < i) →
      ss.length = (smallBlks L).length →
      ∀ {s₁ s₂ : List ℕ} {b : ℕ},
        (∀ x ∈ s₁, i ≤ x) → (∀ x ∈ s₂, i ≤ x) → b < i →
        s₁ ++ b :: s₂ <+ flatBlks (replaceSmall L ss) →
        ∃ b', b' < i ∧ s₁ ++ b' :: s₂ <+ flatBlks L
  | [], _, _, _, _, s₁, s₂, b, _, _, _, hsub => by
    simp [replaceSmall, flatBlks] at hsub
  | (false, blk) :: rest, ss, hv, hss, hlen, s₁, s₂, b, hs1, hs2, hbi, hsub => by
    have hv_rest : ValidBlks i rest := fun q hq => hv q (mem_cons_of_mem _ hq)
    have hlen' : ss.length = (smallBlks rest).length := by simpa [smallBlks] using hlen
    change s₁ ++ b :: s₂ <+ blk ++ flatBlks (replaceSmall rest ss) at hsub
    rw [sublist_append_iff] at hsub
    obtain ⟨l1, l2, heq, h1, h2⟩ := hsub
    -- b cannot be in l1 since l1 <+ blk and all elements of blk are ≥ i
    have hb_not_l1 : b ∉ l1 := fun hb => by
      have := (valid_mem_lt hv (mem_cons_self ..) (h1.subset hb)).2 rfl
      omega
    -- Therefore l1 is a prefix of s₁ - s₁ = l1 ++ s1' and l2 = s1' ++ b  - - s₂
    have hsplit : ∃ s1', s₁ = l1 ++ s1' ∧ l2 = s1' ++ b :: s₂ := by
      clear h1 h2 hs1 hs2 hv hv_rest hss hlen hlen'
      induction l1 generalizing s₁ with
      | nil => exact ⟨s₁, by simp, by simpa using heq.symm⟩
      | cons a l1' ih =>
        cases s₁ with
        | nil =>
          simp only [nil_append, cons_append, cons.injEq] at heq
          rcases heq with ⟨rfl, _⟩
          exact absurd (mem_cons_self ..) hb_not_l1
        | cons a' s1'' =>
          simp only [cons_append, cons.injEq] at heq
          rcases heq with ⟨rfl, heq'⟩
          obtain ⟨s1', hs1', hl2'⟩ := ih (s₁ := s1'') heq' (fun h => hb_not_l1 (mem_cons_of_mem _ h))
          exact ⟨s1', by simp [hs1'], hl2'⟩
    obtain ⟨s1', rfl, rfl⟩ := hsplit
    obtain ⟨b', hb'lt, hsub'⟩ := replaceSmall_exists_small_sub hv_rest hss hlen'
      (fun x hx => hs1 x (mem_append_right l1 hx)) hs2 hbi h2
    refine ⟨b', hb'lt, ?_⟩
    change (l1 ++ s1') ++ b' :: s₂ <+ blk ++ flatBlks rest
    rw [append_assoc]
    exact h1.append hsub'
  | (true, blk) :: rest, [], _, _, hlen, _, _, _, _, _, _, _ => by
    simp [smallBlks] at hlen
  | (true, blk) :: rest, s :: ss, hv, hss, hlen, s₁, s₂, b, hs1, hs2, hbi, hsub => by
    have hv_rest : ValidBlks i rest := fun q hq => hv q (mem_cons_of_mem _ hq)
    have hss_rest : ∀ t ∈ ss, t ≠ [] ∧ ∀ x ∈ t, x < i := fun t ht => hss t (mem_cons_of_mem _ ht)
    have hlen' : ss.length = (smallBlks rest).length := by simpa [smallBlks] using hlen
    have hs_lt : ∀ x ∈ s, x < i := (hss s (mem_cons_self ..)).2
    change s₁ ++ b :: s₂ <+ s ++ flatBlks (replaceSmall rest ss) at hsub
    rw [sublist_append_iff] at hsub
    obtain ⟨l1, l2, heq, h1, h2⟩ := hsub
    -- No element of s₁ can be in l1 (since s₁ is all ≥ i and l1 <+ s is all < i)
    cases l1 with
    | nil =>
      simp only [nil_append] at heq
      subst heq
      obtain ⟨b', hb'lt, hsub'⟩ := replaceSmall_exists_small_sub hv_rest hss_rest hlen' hs1 hs2 hbi h2
      exact ⟨b', hb'lt, hsub'.trans (sublist_append_right blk (flatBlks rest))⟩
    | cons a l1' =>
      -- a ∈ s, so a < i; hence s₁ must be [] and a = b!
      have ha_lt : a < i := hs_lt a (h1.subset (mem_cons_self ..))
      cases s₁ with
      | cons x s1' =>
        simp only [cons_append, cons.injEq] at heq
        rcases heq with ⟨rfl, _⟩
        have := hs1 x (mem_cons_self ..)
        omega
      | nil =>
        simp only [nil_append, cons_append, cons.injEq] at heq
        rcases heq with ⟨rfl, heq'⟩
        -- l1' ++ l2 = s₂, and every element of s₂ is ≥ i, while every element of l1' is < i, so l1' = []!
        cases l1' with
        | cons y l1'' =>
          have hy_lt : y < i := hs_lt y (h1.subset (mem_cons_of_mem _ (mem_cons_self ..)))
          have hy_ge : i ≤ y := hs2 y (by rw [heq']; simp)
          omega
        | nil =>
          simp only [nil_append] at heq'
          subst heq'
          -- Now s₂ <+ flatBlks (replaceSmall rest ss) with all elements of s₂ ≥ i!
          have hv'_rest : ValidBlks i (replaceSmall rest ss) := by
            intro q hq
            have : ∀ (M : List (Bool × List ℕ)) (ts : List (List ℕ)),
                q ∈ replaceSmall M ts → q ∈ M ∨ (q.1 = true ∧ q.2 ∈ ts) := by
              intro M
              induction M with
              | nil => intro ts hq; simp [replaceSmall] at hq
              | cons p r ih =>
                intro ts hq
                rcases p with ⟨pb, pblk⟩
                cases pb
                · simp only [replaceSmall, mem_cons] at hq
                  rcases hq with rfl | hq
                  · exact Or.inl (mem_cons_self ..)
                  · rcases ih ts hq with h | h
                    · exact Or.inl (mem_cons_of_mem _ h)
                    · exact Or.inr h
                · cases ts with
                  | nil =>
                    simp only [replaceSmall, mem_cons] at hq
                    rcases hq with rfl | hq
                    · exact Or.inl (mem_cons_self ..)
                    · rcases ih [] hq with h | h
                      · exact Or.inl (mem_cons_of_mem _ h)
                      · exact Or.inr h
                  | cons u us =>
                    simp only [replaceSmall, mem_cons] at hq
                    rcases hq with rfl | hq
                    · exact Or.inr ⟨rfl, mem_cons_self ..⟩
                    · rcases ih us hq with h | ⟨h1', h2'⟩
                      · exact Or.inl (mem_cons_of_mem _ h)
                      · exact Or.inr ⟨h1', mem_cons_of_mem _ h2'⟩
            rcases this rest ss hq with h | ⟨hq1, hq2⟩
            · exact hv_rest q h
            · obtain ⟨hne', hlt'⟩ := hss_rest q.2 hq2
              exact ⟨hne', fun x hx => by rw [hq1]; exact decide_eq_true (hlt' x hx)⟩
          have hs2_rest : s₂ <+ flatBlks rest := by
            have hf1 : s₂.filter (fun x => decide (i ≤ x)) <+
                (flatBlks (replaceSmall rest ss)).filter (fun x => decide (i ≤ x)) := h2.filter _
            rw [filter_eq_self.2 (fun x hx => decide_eq_true (hs2 x hx)),
                filter_ge_flatBlks hv'_rest, filter_false_replaceSmall,
                ← filter_ge_flatBlks hv_rest] at hf1
            exact hf1.trans filter_sublist
          obtain ⟨hblk_ne, hblk_lt⟩ := hv (true, blk) (mem_cons_self ..)
          dsimp only at hblk_ne hblk_lt
          rcases exists_cons_of_ne_nil hblk_ne with ⟨b', blk', hblkeq⟩
          have hb'lt : b' < i := of_decide_eq_true (hblk_lt b' (by simp [hblkeq]))
          refine ⟨b', hb'lt, ?_⟩
          change b' :: s₂ <+ blk ++ flatBlks rest
          rw [hblkeq, cons_append]
          exact Sublist.cons_cons b' (hs2_rest.trans (sublist_append_right blk' (flatBlks rest)))

lemma blockOp_append_left {i : ℕ} {asc : Bool} {u v : List ℕ} (hni : i ∉ u) :
    blockOp i asc (u ++ v) = u ++ blockOp i asc v := by
  unfold blockOp
  cases hsp : splitAtVal i v with
  | none =>
    have hniv : i ∉ v := splitAtVal_none.1 hsp
    have hniuv : i ∉ u ++ v := by simp [hni, hniv]
    rw [splitAtVal_none.2 hniuv]
  | some ps =>
    rcases ps with ⟨pre, suf⟩
    obtain ⟨hv, hni_pre⟩ := splitAtVal_some.1 hsp
    have hsp' : splitAtVal i (u ++ v) = some (u ++ pre, suf) :=
      splitAtVal_some.2 ⟨by rw [hv, append_assoc], by simp [hni, hni_pre]⟩
    rw [hsp']
    dsimp only
    rw [append_assoc]

lemma splitBlocks_append_all_ge {i : ℕ} : ∀ {u v : List ℕ},
    (∀ x ∈ v, i ≤ x) →
    smallBlks (splitBlocks i (u ++ v)) = smallBlks (splitBlocks i u) ∧
    ∀ ss, ss.length = (smallBlks (splitBlocks i u)).length →
      flatBlks (replaceSmall (splitBlocks i (u ++ v)) ss) =
        flatBlks (replaceSmall (splitBlocks i u) ss) ++ v
  | u, [], _ => by simp
  | u, a :: v', hv => by
    have hge_all : ∀ x ∈ a :: v', decide (x < i) = false := fun x hx =>
      decide_eq_false (by have := hv x hx; omega)
    obtain ⟨hvu, hau, hfu⟩ := splitBlocks_spec i u
    set Lu := splitBlocks i u
    -- Look at whether Lu is empty, ends with true, or ends with false!
    cases hLu_rev : Lu.reverse with
    | nil =>
      have hLu : Lu = [] := by simpa using congrArg List.reverse hLu_rev
      have hu : u = [] := by rw [← hfu, hLu]; rfl
      subst hu
      have hsp_v : splitBlocks i (a :: v') = [(false, a :: v')] := by
        have hv1 : ValidBlks i [(false, a :: v')] := by
          intro p hp; simp at hp; subst hp; exact ⟨cons_ne_nil a v', hge_all⟩
        have ha1 : Alt [(false, a :: v')] := trivial
        have h1 := splitBlocks_flatBlks i [(false, a :: v')] hv1 ha1
        simpa [flatBlks] using h1
      rw [nil_append, hsp_v]
      refine ⟨by simp [hLu, smallBlks], fun ss hss => ?_⟩
      simp [hLu, smallBlks] at hss
      subst hss
      simp [hLu, replaceSmall, flatBlks]
    | cons last init_rev =>
      rcases last with ⟨b, blk⟩
      set init := init_rev.reverse
      have hLu_eq : Lu = init ++ [(b, blk)] := by
        have := congrArg List.reverse hLu_rev
        simpa [init] using this
      have hflat_u : u = flatBlks init ++ blk := by
        rw [← hfu, hLu_eq]
        simp [flatBlks]
      cases b
      · -- Lu ends with (false, blk): appending (a :: v') merges into (false, blk ++ a :: v')!
        set L' := init ++ [(false, blk ++ a :: v')]
        have hv' : ValidBlks i L' := by
          intro p hp
          simp only [L', mem_append, mem_singleton] at hp
          rcases hp with hp | rfl
          · exact hvu p (by rw [hLu_eq]; exact mem_append_left _ hp)
          · refine ⟨by simp, fun x hx => ?_⟩
            rcases mem_append.1 hx with hx | hx
            · exact (hvu (false, blk) (by rw [hLu_eq]; simp)).2 x hx
            · exact hge_all x hx
        have hfst' : L'.map Prod.fst = Lu.map Prod.fst := by
          simp [L', hLu_eq]
        have ha' : Alt L' := (alt_of_map_fst hfst').2 hau
        have hf' : flatBlks L' = u ++ a :: v' := by
          simp [L', flatBlks, hflat_u, append_assoc]
        have hsp_uv : splitBlocks i (u ++ a :: v') = L' := by
          rw [← hf', splitBlocks_flatBlks i L' hv' ha']
        rw [hsp_uv]
        have hsm : smallBlks L' = smallBlks Lu := by
          simp [L', hLu_eq, smallBlks]
        refine ⟨hsm, fun ss hlen => ?_⟩
        -- Prove replaceSmall (init ++ [(false, blk1)]) ss = replaceSmall init ss ++ [(false, blk1)]
        have hrep : ∀ (M : List (Bool × List ℕ)) (bl : List ℕ) (tt : List (List ℕ)),
            tt.length = (smallBlks M).length →
            replaceSmall (M ++ [(false, bl)]) tt = replaceSmall M tt ++ [(false, bl)] := by
          intro M bl
          induction M with
          | nil => intro tt ht; simp [smallBlks] at ht; subst ht; rfl
          | cons q r ih =>
            rcases q with ⟨qb, qblk⟩
            cases qb
            · intro tt ht
              have ht' : tt.length = (smallBlks r).length := by simpa [smallBlks] using ht
              simp [replaceSmall, ih tt ht']
            · intro tt ht
              cases tt with
              | nil => simp [smallBlks] at ht
              | cons s ts =>
                have ht' : ts.length = (smallBlks r).length := by simpa [smallBlks] using ht
                simp [replaceSmall, ih ts ht']
        have hlen_init : ss.length = (smallBlks init).length := by
          simpa [hLu_eq, smallBlks] using hlen
        change flatBlks (replaceSmall (init ++ [(false, blk ++ a :: v')]) ss) =
          flatBlks (replaceSmall Lu ss) ++ a :: v'
        rw [hLu_eq, hrep init (blk ++ a :: v') ss hlen_init, hrep init blk ss hlen_init]
        simp [flatBlks, append_assoc]
      · -- Lu ends with (true, blk): appending (a :: v') adds [(false, a :: v')] at the end!
        set L' := Lu ++ [(false, a :: v')]
        have hv' : ValidBlks i L' := by
          intro p hp
          simp only [L', mem_append, mem_singleton] at hp
          rcases hp with hp | rfl
          · exact hvu p hp
          · exact ⟨cons_ne_nil a v', hge_all⟩
        have ha' : Alt L' := by
          have : ∀ M : List (Bool × List ℕ), Alt (M ++ [(true, blk)]) →
              Alt ((M ++ [(true, blk)]) ++ [(false, a :: v')]) := by
            intro M
            induction M with
            | nil => intro _; simp [Alt]
            | cons q r ih =>
              intro h
              cases r with
              | nil => exact ⟨h.1, by simp [Alt]⟩
              | cons q2 r' => exact ⟨h.1, ih h.2⟩
          rw [hLu_eq] at hau
          simpa [L', hLu_eq] using this init hau
        have hf' : flatBlks L' = u ++ a :: v' := by
          simp [L', flatBlks, ← hfu]
        have hsp_uv : splitBlocks i (u ++ a :: v') = L' := by
          rw [← hf', splitBlocks_flatBlks i L' hv' ha']
        rw [hsp_uv]
        have hsm : smallBlks L' = smallBlks Lu := by
          simp [L', smallBlks]
        refine ⟨hsm, fun ss hlen => ?_⟩
        have hrep : ∀ (M : List (Bool × List ℕ)) (bl : List ℕ) (tt : List (List ℕ)),
            tt.length = (smallBlks M).length →
            replaceSmall (M ++ [(false, bl)]) tt = replaceSmall M tt ++ [(false, bl)] := by
          intro M bl
          induction M with
          | nil => intro tt ht; simp [smallBlks] at ht; subst ht; rfl
          | cons q r ih =>
            rcases q with ⟨qb, qblk⟩
            cases qb
            · intro tt ht
              have ht' : tt.length = (smallBlks r).length := by simpa [smallBlks] using ht
              simp [replaceSmall, ih tt ht']
            · intro tt ht
              cases tt with
              | nil => simp [smallBlks] at ht
              | cons s ts =>
                have ht' : ts.length = (smallBlks r).length := by simpa [smallBlks] using ht
                simp [replaceSmall, ih ts ht']
        change flatBlks (replaceSmall (Lu ++ [(false, a :: v')]) ss) =
          flatBlks (replaceSmall Lu ss) ++ a :: v'
        rw [hrep Lu (a :: v') ss hlen]
        simp [flatBlks]

lemma blockOp_append_right_ge {i : ℕ} {asc : Bool} {u v : List ℕ}
    (hiu : i ∈ u) (hv : ∀ x ∈ v, i ≤ x) :
    blockOp i asc (u ++ v) = blockOp i asc u ++ v := by
  unfold blockOp
  cases hsp : splitAtVal i u with
  | none => exact absurd hiu (splitAtVal_none.1 hsp)
  | some ps =>
    rcases ps with ⟨pre, suf⟩
    obtain ⟨hu, hni_pre⟩ := splitAtVal_some.1 hsp
    have hsp' : splitAtVal i (u ++ v) = some (pre, suf ++ v) :=
      splitAtVal_some.2 ⟨by rw [hu, append_assoc, cons_append], hni_pre⟩
    rw [hsp']
    dsimp only
    obtain ⟨hsm, hrep⟩ := splitBlocks_append_all_ge (i := i) (u := suf) hv
    rw [hsm, hrep _ (sortBlks_perm asc _).length_eq]
    simp [append_assoc]

lemma splitBlocks_append_false_head {i : ℕ} {u : List ℕ} {B : List ℕ} {rest : List (Bool × List ℕ)}
    (hv_rest : ValidBlks i ((false, B) :: rest)) (ha_rest : Alt ((false, B) :: rest)) :
    smallBlks (splitBlocks i (u ++ flatBlks ((false, B) :: rest))) =
      smallBlks (splitBlocks i u) ++ smallBlks rest ∧
    ∀ ss₁ ss₂,
      ss₁.length = (smallBlks (splitBlocks i u)).length →
      ss₂.length = (smallBlks rest).length →
      flatBlks (replaceSmall (splitBlocks i (u ++ flatBlks ((false, B) :: rest))) (ss₁ ++ ss₂)) =
        flatBlks (replaceSmall (splitBlocks i u) ss₁) ++ B ++ flatBlks (replaceSmall rest ss₂) := by
  have hBge : ∀ x ∈ B, i ≤ x := fun x hx => (valid_mem_lt hv_rest (mem_cons_self ..) hx).2 rfl
  have hBne : B ≠ [] := (hv_rest (false, B) (mem_cons_self ..)).1
  obtain ⟨hsm1, hrep1⟩ := splitBlocks_append_all_ge (i := i) (u := u) hBge
  obtain ⟨hv1, ha1, hf1⟩ := splitBlocks_spec i (u ++ B)
  -- Last block of splitBlocks i (u ++ B) is (false, _)!
  have hlast_false : ∀ (M : List (Bool × List ℕ)), ValidBlks i M → Alt M →
      (flatBlks M).getLast? ≠ none →
      (∀ x, (flatBlks M).getLast? = some x → i ≤ x) →
      ∃ init blk, M = init ++ [(false, blk)] := by
    intro M hvM _ hneM hlastM
    cases hrev : M.reverse with
    | nil =>
      have : M = [] := by simpa using congrArg List.reverse hrev
      subst this; simp [flatBlks] at hneM
    | cons p init_rev =>
      rcases p with ⟨b, blk⟩
      have hMeq : M = init_rev.reverse ++ [(b, blk)] := by
        simpa using congrArg List.reverse hrev
      have hblk_ne : blk ≠ [] := (hvM (b, blk) (by rw [hMeq]; simp)).1
      have hflatM : flatBlks M = flatBlks init_rev.reverse ++ blk := by
        rw [hMeq]; simp [flatBlks]
      have hgl : (flatBlks M).getLast? = some (blk.getLast hblk_ne) := by
        rw [hflatM, getLast?_append_of_ne_nil _ hblk_ne, getLast?_eq_some_getLast hblk_ne]
      have hge := hlastM _ hgl
      have hdec := (hvM (b, blk) (by rw [hMeq]; simp)).2 _ (getLast_mem hblk_ne)
      dsimp only at hdec
      have hb : b = false := by rw [← hdec]; exact decide_eq_false (by omega)
      subst hb
      exact ⟨init_rev.reverse, blk, hMeq⟩
  have hne_uB : u ++ B ≠ [] := by simp [hBne]
  obtain ⟨init, blk, hM_eq⟩ := hlast_false (splitBlocks i (u ++ B)) hv1 ha1
    (by rw [hf1, getLast?_eq_some_getLast hne_uB]; simp)
    (fun x hx => by
      rw [hf1, getLast?_append_of_ne_nil u hBne] at hx
      exact hBge x (getLast?_mem hx))
  -- Now rest is either [] or starts with (true, _)!
  have hsp_full : splitBlocks i (u ++ flatBlks ((false, B) :: rest)) =
      splitBlocks i (u ++ B) ++ rest := by
    have hv_all : ValidBlks i (splitBlocks i (u ++ B) ++ rest) := by
      intro p hp
      rcases mem_append.1 hp with hp | hp
      · exact hv1 p hp
      · exact hv_rest p (mem_cons_of_mem _ hp)
    have ha_all : Alt (splitBlocks i (u ++ B) ++ rest) := by
      cases rest with
      | nil => simpa using ha1
      | cons q rest' =>
        have hq1 : q.1 = true := by
          have : false ≠ q.1 := ha_rest.1
          cases h : q.1 <;> simp_all
        have haux : ∀ (M : List (Bool × List ℕ)), Alt (M ++ [(false, blk)]) →
            Alt ((M ++ [(false, blk)]) ++ q :: rest') := by
          intro M
          induction M with
          | nil => intro _; exact ⟨by simp [hq1], ha_rest.2⟩
          | cons a r ih =>
            intro h
            cases r with
            | nil => exact ⟨h.1, ⟨by simp [hq1], ha_rest.2⟩⟩
            | cons a2 r' => exact ⟨h.1, ih h.2⟩
        rw [hM_eq] at ha1 ⊢
        exact haux init ha1
    have hf_all : flatBlks (splitBlocks i (u ++ B) ++ rest) =
        u ++ flatBlks ((false, B) :: rest) := by
      have h1 : flatBlks (splitBlocks i (u ++ B) ++ rest) =
          flatBlks (splitBlocks i (u ++ B)) ++ flatBlks rest := by simp [flatBlks]
      have h2 : flatBlks ((false, B) :: rest) = B ++ flatBlks rest := by simp [flatBlks]
      rw [h1, h2, hf1, append_assoc]
    rw [← hf_all, splitBlocks_flatBlks i _ hv_all ha_all]
  rw [hsp_full]
  have hrep_append : ∀ (M N : List (Bool × List ℕ)) (s1 s2 : List (List ℕ)),
      s1.length = (smallBlks M).length →
      replaceSmall (M ++ N) (s1 ++ s2) = replaceSmall M s1 ++ replaceSmall N s2 := by
    intro M N
    induction M with
    | nil => intro s1 s2 h1; simp [smallBlks] at h1; subst h1; rfl
    | cons p r ih =>
      rcases p with ⟨pb, pblk⟩
      cases pb
      · intro s1 s2 h1
        have h1' : s1.length = (smallBlks r).length := by simpa [smallBlks] using h1
        simp [replaceSmall, ih s1 s2 h1']
      · intro s1 s2 h1
        cases s1 with
        | nil => simp [smallBlks] at h1
        | cons x xs =>
          have h1' : xs.length = (smallBlks r).length := by simpa [smallBlks] using h1
          simp [replaceSmall, ih xs s2 h1']
  refine ⟨by
    have h1 : smallBlks (splitBlocks i (u ++ B) ++ rest) =
        smallBlks (splitBlocks i (u ++ B)) ++ smallBlks rest := by simp [smallBlks]
    rw [h1, hsm1], fun ss₁ ss₂ h1 h2 => ?_⟩
  rw [hrep_append _ rest ss₁ ss₂ (by rw [hsm1]; exact h1)]
  simp only [flatBlks, map_append, flatten_append]
  have hr1 := hrep1 ss₁ h1
  simp only [flatBlks] at hr1
  rw [hr1, append_assoc]

lemma blockOp_preserves_noPatAt_gt {i j : ℕ} {asc : Bool} {w : List ℕ}
    (hnd : w.Nodup) (hc : BlkComp (smallBlksAt i w)) (hij : i < j) (hno : NoPatAt asc j w) :
    NoPatAt asc j (blockOp i asc w) := by
  have hnd' : (blockOp i asc w).Nodup := (blockOp_perm i asc w).nodup_iff.2 hnd
  cases hsp_i : splitAtVal i w with
  | none =>
    have : blockOp i asc w = w := by simp [blockOp, hsp_i]
    rwa [this]
  | some ps_i =>
    rcases ps_i with ⟨pre_i, suf_i⟩
    obtain ⟨hw_i, hni_pre_i⟩ := splitAtVal_some.1 hsp_i
    cases hsp_j : splitAtVal j w with
    | none =>
      have hnj : j ∉ w := splitAtVal_none.1 hsp_j
      have hnj' : j ∉ blockOp i asc w := fun h => hnj ((blockOp_perm i asc w).subset h)
      intro a c b hsub _ _ _
      exact absurd (hsub.subset (by simp)) hnj'
    | some ps_j =>
      rcases ps_j with ⟨pre_j, suf_j⟩
      obtain ⟨hw_j, hnj_pre_j⟩ := splitAtVal_some.1 hsp_j
      -- Split on whether i ∈ suf_j (j before i) or i ∈ pre_j (i before j)!
      have hi_mem : i ∈ w := by rw [hw_i]; simp
      rw [hw_j] at hi_mem
      rcases mem_append.1 hi_mem with hi_pre_j | hi_jsuf
      · -- Case 2: i ∈ pre_j, so j ∈ suf_i (i appears BEFORE j)!
        have hj_suf_i : j ∈ suf_i := by
          have hj_mem : j ∈ pre_i ++ i :: suf_i := by rw [← hw_i, hw_j]; simp
          rcases mem_append.1 hj_mem with hj_pre_i | hj_isuf
          · -- If j ∈ pre_i and i ∈ pre_j, that contradicts Nodup!
            have : [j, i] <+ w ∧ [i, j] <+ w := by
              constructor
              · rw [hw_i]
                exact ((singleton_sublist.2 hj_pre_i).append (Sublist.cons_cons i (nil_sublist suf_i)))
              · rw [hw_j]
                exact ((singleton_sublist.2 hi_pre_j).append (Sublist.cons_cons j (nil_sublist suf_j)))
            have h1 := this.1
            have h2 := this.2
            -- Even simpler - compare index of i and j using pre_i ++ i  - - suf_i = pre_j ++ j  - - suf_j!
            have heq := hw_i.symm.trans hw_j
            exfalso
            have : ∀ {A B C D : List ℕ} {x y : ℕ}, x ≠ y → (A ++ x :: B).Nodup →
                A ++ x :: B = C ++ y :: D → x ∈ C → y ∈ A → False := by
              intro A B C D x y hxy hndA hAB hxC hyA
              induction A generalizing C with
              | nil => simp at hyA
              | cons a A' ih =>
                cases C with
                | nil => simp at hxC
                | cons c C' =>
                  simp only [cons_append, cons.injEq] at hAB
                  rcases hAB with ⟨rfl, htail⟩
                  rcases mem_cons.1 hyA with rfl | hyA'
                  · have hny : y ∉ A' ++ x :: B := (nodup_cons.1 hndA).1
                    exact hny (by rw [htail]; simp)
                  · rcases mem_cons.1 hxC with rfl | hxC'
                    · have hnx : x ∉ A' ++ x :: B := (nodup_cons.1 hndA).1
                      exact hnx (by simp)
                    · exact ih (nodup_cons.1 hndA).2 htail hxC' hyA'
            exact this (by omega) (by rwa [← hw_i]) heq hi_pre_j hj_pre_i
          · rcases mem_cons.1 hj_isuf with rfl | hj_suf
            · omega
            · exact hj_suf
        -- Now w' = pre_i ++ i  - - flatBlks L', with j ∈ flatBlks L'
        set L := splitBlocks i suf_i
        set ss := sortBlks asc (smallBlks L)
        set L' := replaceSmall L ss
        obtain ⟨hv, ha, hf⟩ := splitBlocks_spec i suf_i
        have hperm_ss : ss.Perm (smallBlks L) := sortBlks_perm asc _
        have hv' := validBlks_replaceSmall hv hperm_ss
        have ha' := (alt_of_map_fst (replaceSmall_map_fst L ss)).2 ha
        have hni_suf_i : i ∉ suf_i := (nodup_cons.1 (nodup_append.1 (hw_i ▸ hnd)).2.1).1
        have hni_flat' : i ∉ flatBlks L' := fun h =>
          hni_suf_i (by rw [← hf]; exact (flatBlks_replaceSmall_perm hperm_ss).subset h)
        have hw'_eq : blockOp i asc w = pre_i ++ i :: flatBlks L' := by
          simp [blockOp, hsp_i, L, ss, L']
        have hnj_pre_i : j ∉ pre_i := fun hj => by
          have := (nodup_append.1 (hw_i ▸ hnd)).2.2 j hj j (mem_cons_of_mem i hj_suf_i)
          exact this rfl
        have hss_pw : ss.Pairwise (BlkOrd asc) := by
          have hsm_eq : smallBlks L = smallBlksAt i w := by simp [smallBlksAt, hsp_i, L]
          have hc' : BlkComp (smallBlks L) := by rwa [hsm_eq]
          refine sortBlks_pairwise_blkOrd hc' ?_
          intro U hU
          simp only [smallBlks, mem_map, mem_filter] at hU
          obtain ⟨p, ⟨hp, _⟩, rfl⟩ := hU
          exact (hv p hp).1
        have hss_v : ∀ s ∈ ss, s ≠ [] ∧ ∀ x ∈ s, x < i := by
          intro s hs
          have hs' := hperm_ss.subset hs
          simp only [smallBlks, mem_map, mem_filter] at hs'
          obtain ⟨⟨b, blk⟩, ⟨hm, hb⟩, rfl⟩ := hs'
          exact ⟨(hv (b, blk) hm).1, fun x hx => of_decide_eq_true (by rw [← hb]; exact (hv _ hm).2 x hx)⟩
        -- Prove NoPatAt asc j (blockOp i asc w) directly!
        intro a c b hsub4 haj hjc hbj
        rw [hw'_eq] at hsub4
        -- Since j ∉ pre_i and j ≠ i, [j, a, c, b] <+ flatBlks L'
        have hsub4_flat : [j, a, c, b] <+ flatBlks L' := by
          rw [sublist_append_iff] at hsub4
          obtain ⟨l1, l2, heq, h1, h2⟩ := hsub4
          cases l1 with
          | nil =>
            simp only [nil_append] at heq
            subst heq
            cases h2 with
            | cons _ h' => exact h'
            | cons_cons _ _ => omega
          | cons x l1' =>
            simp only [cons_append, cons.injEq] at heq
            rcases heq with ⟨rfl, _⟩
            exact absurd (h1.subset (mem_cons_self ..)) hnj_pre_i
        have hsub4_to_w : ∀ a' b', [j, a', c, b'] <+ flatBlks L → [j, a', c, b'] <+ w := by
          intro a' b' h
          rw [hw_i, ← hf]
          exact (h.cons i).trans (sublist_append_right pre_i _)
        cases asc
        · -- asc = false (3142): want ¬ (a < b)
          simp only [Bool.false_eq_true, ↓reduceIte]
          intro hab
          by_cases ha_lt : a < i
          · by_cases hb_lt : b < i
            · -- Both a < i and b < i, separated by c > j > i!
              have hacb : [a, c, b] <+ flatBlks L' := (sublist_cons_self j _).trans hsub4_flat
              obtain ⟨U, V, hUV, haU, hbV⟩ := sub3_flatBlks_to_small ha_lt (lt_trans hij hjc) hb_lt hv' hacb
              rw [smallBlks_replaceSmall L ss hperm_ss.length_eq] at hUV
              have hord := pairwise_iff_forall_sublist.1 hss_pw hUV
              simp only [BlkOrd, Bool.false_eq_true, ↓reduceIte, BlkLt] at hord
              have := hord b hbV a haU
              omega
            · -- a < i and i ≤ b: use replaceSmall_exists_small_sub with s₁ = [j], s₂ = [c, b]!
              obtain ⟨a', ha'lt, hsub'⟩ := replaceSmall_exists_small_sub hv hss_v hperm_ss.length_eq
                (s₁ := [j]) (s₂ := [c, b]) (b := a)
                (by intro x hx; simp at hx; omega)
                (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> omega)
                ha_lt hsub4_flat
              have hno' := hno a' c b (hsub4_to_w a' b hsub') (lt_trans ha'lt hij) hjc hbj
              simp only [Bool.false_eq_true, ↓reduceIte] at hno'
              exact hno' (by omega)
          · -- i ≤ a, so i ≤ b (since a < b): all four are ≥ i!
            have hsub_L : [j, a, c, b] <+ flatBlks L :=
              sublist_ge_replaceSmall hv hperm_ss
                (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> omega)
                hsub4_flat
            have hno' := hno a c b (hsub4_to_w a b hsub_L) haj hjc hbj
            simp only [Bool.false_eq_true, ↓reduceIte] at hno'
            exact hno' hab
        · -- asc = true (3241): want ¬ (b < a)
          simp only [↓reduceIte]
          intro hba
          by_cases hb_lt : b < i
          · by_cases ha_lt : a < i
            · -- Both a < i and b < i, separated by c > j > i!
              have hacb : [a, c, b] <+ flatBlks L' := (sublist_cons_self j _).trans hsub4_flat
              obtain ⟨U, V, hUV, haU, hbV⟩ := sub3_flatBlks_to_small ha_lt (lt_trans hij hjc) hb_lt hv' hacb
              rw [smallBlks_replaceSmall L ss hperm_ss.length_eq] at hUV
              have hord := pairwise_iff_forall_sublist.1 hss_pw hUV
              simp only [BlkOrd, ↓reduceIte, BlkLt] at hord
              have := hord a haU b hbV
              omega
            · -- i ≤ a and b < i: use replaceSmall_exists_small_sub with s₁ = [j, a, c], s₂ = []!
              obtain ⟨b', hb'lt, hsub'⟩ := replaceSmall_exists_small_sub hv hss_v hperm_ss.length_eq
                (s₁ := [j, a, c]) (s₂ := []) (b := b)
                (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> omega)
                (by simp)
                hb_lt (by simpa using hsub4_flat)
              have hno' := hno a c b' (hsub4_to_w a b' (by simpa using hsub')) haj hjc (lt_trans hb'lt hij)
              simp only [↓reduceIte] at hno'
              exact hno' (by omega)
          · -- i ≤ b, so i ≤ a (since b < a): all four are ≥ i!
            have hsub_L : [j, a, c, b] <+ flatBlks L :=
              sublist_ge_replaceSmall hv hperm_ss
                (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> omega)
                hsub4_flat
            have hno' := hno a c b (hsub4_to_w a b hsub_L) haj hjc hbj
            simp only [↓reduceIte] at hno'
            exact hno' hba
      · -- Case 1: i ∈ j :: suf_j, so i ∈ suf_j (j appears BEFORE i)!
        rcases mem_cons.1 hi_jsuf with rfl | hi_suf_j
        · omega
        -- Split Lj = splitBlocks j suf_j at the unique (true, U) containing i!
        obtain ⟨hvj, haj_alt, hfj⟩ := splitBlocks_spec j suf_j
        set Lj := splitBlocks j suf_j
        have hi_flat_j : i ∈ flatBlks Lj := by rwa [hfj]
        obtain ⟨pU, hpU_mem, hi_pU⟩ := mem_flatBlks_iff.1 hi_flat_j
        have hpU_true : pU.1 = true := by
          have := (hvj pU hpU_mem).2 i hi_pU
          rw [decide_eq_true hij] at this; exact this.symm
        obtain ⟨L1, L2, hLj_eq⟩ := append_of_mem hpU_mem
        set U := pU.2
        have hpU_eq : pU = (true, U) := by rcases pU with ⟨b, blk⟩; simp_all [U]
        rw [hpU_eq] at hLj_eq
        have hw_split : w = (pre_j ++ j :: flatBlks L1) ++ U ++ flatBlks L2 := by
          rw [hw_j, ← hfj, hLj_eq]
          simp [flatBlks, append_assoc]
        have hni_left : i ∉ pre_j ++ j :: flatBlks L1 := by
          intro h
          have hnd_sp : ((pre_j ++ j :: flatBlks L1) ++ U ++ flatBlks L2).Nodup := by
            rwa [← hw_split]
          rw [append_assoc] at hnd_sp
          exact (nodup_append.1 hnd_sp).2.2 i h i (mem_append_left _ hi_pU) rfl
        have hpw_j : (smallBlks Lj).Pairwise (BlkOrd asc) := by
          have h1 := (noPatAt_iff_pairwise hnd).1 hno
          simpa [smallBlksAt, hsp_j, Lj] using h1
        rw [hLj_eq] at hpw_j
        have hsm_Lj : smallBlks (L1 ++ (true, U) :: L2) = smallBlks L1 ++ U :: smallBlks L2 := by
          simp [smallBlks]
        rw [hsm_Lj] at hpw_j
        have hU_rel_L2 : ∀ V ∈ smallBlks L2, BlkOrd asc U V := by
          have hpw_tail := (pairwise_append.1 hpw_j).2.1
          exact (pairwise_cons.1 hpw_tail).1
        -- Key claim - in BOTH asc = true and asc = false,
        -- blockOp i asc w = (pre_j ++ j  - - flatBlks L1) ++ blockOp i asc U ++ flatBlks L2!
        have hblockOp_local :
            blockOp i asc w = (pre_j ++ j :: flatBlks L1) ++ blockOp i asc U ++ flatBlks L2 := by
          rw [hw_split, append_assoc, blockOp_append_left hni_left]
          have hmid : blockOp i asc (U ++ flatBlks L2) = blockOp i asc U ++ flatBlks L2 := by
            cases asc
            · -- asc = false
              cases hL2 : L2 with
              | nil => simp [flatBlks]
              | cons q rest =>
                have hq1 : q.1 = false := by
                  have hinf : [(true, U), q] <:+: Lj := ⟨L1, rest, by simp [hLj_eq, hL2]⟩
                  have hne := alt_infix_ne haj_alt hinf
                  cases h : q.1 <;> simp_all
                rcases q with ⟨qb, B⟩
                subst hq1
                have hrest_v_i : ValidBlks i ((false, B) :: rest) := by
                  intro p hp
                  have hp_Lj : p ∈ Lj := by rw [hLj_eq, hL2]; exact mem_append_right _ (mem_cons_of_mem _ hp)
                  refine ⟨(hvj p hp_Lj).1, fun x hx => ?_⟩
                  cases hp1 : p.1
                  · have hxge : j ≤ x := (valid_mem_lt hvj hp_Lj hx).2 hp1
                    exact decide_eq_false (by omega)
                  · have hp_sm : p.2 ∈ smallBlks L2 := by
                      rw [hL2]
                      simp only [smallBlks, mem_map, mem_filter]
                      exact ⟨p, ⟨hp, hp1⟩, rfl⟩
                    have hord := hU_rel_L2 p.2 hp_sm
                    simp only [BlkOrd, Bool.false_eq_true, ↓reduceIte, BlkLt] at hord
                    exact decide_eq_true (hord x hx i hi_pU)
                have hrest_alt : Alt ((false, B) :: rest) := by
                  have : ∀ (M N : List (Bool × List ℕ)), Alt (M ++ N) → Alt N := by
                    intro M N
                    induction M with
                    | nil => exact id
                    | cons a r ih =>
                      intro h
                      cases r with
                      | nil => cases N with | nil => trivial | cons b N' => exact h.2
                      | cons a2 r' => exact ih h.2
                  exact this (L1 ++ [(true, U)]) ((false, B) :: rest) (by simpa [hLj_eq, hL2] using haj_alt)
                cases hspU : splitAtVal i U with
                | none => exact absurd hi_pU (splitAtVal_none.1 hspU)
                | some psU =>
                  rcases psU with ⟨U_pre, U_suf⟩
                  obtain ⟨hUeq, hni_Upre⟩ := splitAtVal_some.1 hspU
                  have hspU' : splitAtVal i (U ++ flatBlks ((false, B) :: rest)) =
                      some (U_pre, U_suf ++ flatBlks ((false, B) :: rest)) :=
                    splitAtVal_some.2 ⟨by rw [hUeq, append_assoc, cons_append], hni_Upre⟩
                  unfold blockOp
                  rw [hspU', hspU]
                  dsimp only
                  obtain ⟨hsm_ap, hrep_ap⟩ := splitBlocks_append_false_head (u := U_suf) hrest_v_i hrest_alt
                  rw [hsm_ap]
                  set A := smallBlks (splitBlocks i U_suf)
                  set C := smallBlks rest
                  have hA_ne : ∀ X ∈ A, X ≠ [] := fun X hX => by
                    simp only [A, smallBlks, mem_map, mem_filter] at hX
                    obtain ⟨p, ⟨hp, _⟩, rfl⟩ := hX
                    exact ((splitBlocks_spec i U_suf).1 p hp).1
                  have hC_ne : ∀ Y ∈ C, Y ≠ [] := fun Y hY => by
                    simp only [C, smallBlks, mem_map, mem_filter] at hY
                    obtain ⟨p, ⟨hp, _⟩, rfl⟩ := hY
                    exact (hrest_v_i p (mem_cons_of_mem _ hp)).1
                  have hAC_comp : BlkComp (A ++ C) := by
                    have hsm_i_eq : smallBlksAt i w = A ++ C := by
                      have hsp_i_w : splitAtVal i w =
                          some ((pre_j ++ j :: flatBlks L1) ++ U_pre, U_suf ++ flatBlks ((false, B) :: rest)) :=
                        splitAtVal_some.2 ⟨by rw [hw_split, hL2, hUeq]; simp [append_assoc],
                          fun hm => (mem_append.1 hm).elim hni_left hni_Upre⟩
                      simp [smallBlksAt, hsp_i_w, hsm_ap, A, C]
                    rwa [← hsm_i_eq]
                  have hA_comp : BlkComp A := (pairwise_append.1 hAC_comp).1
                  have hA_pw : (sortBlks false A).Pairwise (BlkOrd false) :=
                    sortBlks_pairwise_blkOrd hA_comp hA_ne
                  have hC_pw : C.Pairwise (BlkOrd false) := by
                    have hpw_L2 := (pairwise_cons.1 (pairwise_append.1 hpw_j).2.1).2
                    simpa [C, hL2, smallBlks] using hpw_L2
                  have hAC_pw_rhs : (sortBlks false A ++ C).Pairwise (BlkOrd false) := by
                    rw [pairwise_append]
                    refine ⟨hA_pw, hC_pw, fun X hX Y hY => ?_⟩
                    have hXA : X ∈ A := (sortBlks_perm false A).subset hX
                    have hX_sub_U : ∀ x ∈ X, x ∈ U := fun x hx => by
                      have : x ∈ U_suf := by
                        rw [← (splitBlocks_spec i U_suf).2.2]
                        simp only [A, smallBlks, mem_map, mem_filter] at hXA
                        obtain ⟨p, ⟨hp, _⟩, rfl⟩ := hXA
                        exact mem_flatBlks_iff.2 ⟨p, hp, hx⟩
                      rw [hUeq]; exact mem_append_right _ (mem_cons_of_mem _ this)
                    have hYL2 : Y ∈ smallBlks L2 := by simpa [C, hL2, smallBlks] using hY
                    have hord := hU_rel_L2 Y hYL2
                    simp only [BlkOrd, Bool.false_eq_true, ↓reduceIte, BlkLt] at hord ⊢
                    intro y hy x hx
                    exact hord y hy x (hX_sub_U x hx)
                  have hAC_pw_lhs : (sortBlks false (A ++ C)).Pairwise (BlkOrd false) :=
                    sortBlks_pairwise_blkOrd hAC_comp (fun X hX => (mem_append.1 hX).elim (hA_ne X) (hC_ne X))
                  have hperm_both : (sortBlks false (A ++ C)).Perm (sortBlks false A ++ C) :=
                    (sortBlks_perm false (A ++ C)).trans ((sortBlks_perm false A).symm.append_right C)
                  have hne_both : ∀ X ∈ sortBlks false (A ++ C), X ≠ [] := fun X hX =>
                    (mem_append.1 ((sortBlks_perm false (A ++ C)).subset hX)).elim (hA_ne X) (hC_ne X)
                  have hsort_eq : sortBlks false (A ++ C) = sortBlks false A ++ C := by
                    refine eq_of_perm_pairwise' (r := fun X Y => X ≠ [] ∧ Y ≠ [] ∧ BlkOrd false X Y) ?_
                      hperm_both ?_ ?_
                    · intro X Y h1 h2; exact blkOrd_asym h1.1 h1.2.1 h1.2.2 h2.2.2
                    · exact hAC_pw_lhs.imp_of_mem (fun hX hY h => ⟨hne_both _ hX, hne_both _ hY, h⟩)
                    · exact hAC_pw_rhs.imp_of_mem (fun hX hY h =>
                        ⟨hne_both _ (hperm_both.symm.subset hX), hne_both _ (hperm_both.symm.subset hY), h⟩)
                  rw [hsort_eq, hrep_ap _ _ (sortBlks_perm false A).length_eq rfl]
                  have hrep_id : ∀ M : List (Bool × List ℕ), replaceSmall M (smallBlks M) = M := by
                    intro M
                    induction M with
                    | nil => rfl
                    | cons p r ih =>
                      rcases p with ⟨pb, pblk⟩
                      cases pb
                      · change (false, pblk) :: replaceSmall r (smallBlks r) = (false, pblk) :: r
                        rw [ih]
                      · change (true, pblk) :: replaceSmall r (smallBlks r) = (true, pblk) :: r
                        rw [ih]
                  rw [hrep_id rest]
                  simp [flatBlks, append_assoc]
            · -- asc = true
              apply blockOp_append_right_ge hi_pU
              intro x hx
              obtain ⟨p, hp, hxp⟩ := mem_flatBlks_iff.1 hx
              have hp_Lj : p ∈ Lj := by rw [hLj_eq]; exact mem_append_right _ (mem_cons_of_mem _ hp)
              cases hp1 : p.1
              · have := (valid_mem_lt hvj hp_Lj hxp).2 hp1; omega
              · have hp_sm : p.2 ∈ smallBlks L2 := by
                  simp only [smallBlks, mem_map, mem_filter]
                  exact ⟨p, ⟨hp, hp1⟩, rfl⟩
                have hord := hU_rel_L2 p.2 hp_sm
                simp only [BlkOrd, ↓reduceIte, BlkLt] at hord
                exact le_of_lt (hord i hi_pU x hxp)
          rw [hmid]
          simp [append_assoc]
        -- Now conclude NoPatAt asc j (blockOp i asc w) from hblockOp_local!
        rw [noPatAt_iff_pairwise hnd']
        set U' := blockOp i asc U
        have hU'perm : U'.Perm U := blockOp_perm i asc U
        have hLj'_v : ValidBlks j (L1 ++ (true, U') :: L2) := by
          intro p hp
          rcases mem_append.1 hp with hp | hp
          · exact hvj p (by rw [hLj_eq]; exact mem_append_left _ hp)
          · rcases mem_cons.1 hp with rfl | hp
            · obtain ⟨hUne, hUlt⟩ := hvj (true, U) (by rw [hLj_eq]; simp)
              exact ⟨fun h => hUne (nil_perm.1 (h ▸ hU'perm)),
                fun x hx => hUlt x (hU'perm.subset hx)⟩
            · exact hvj p (by rw [hLj_eq]; exact mem_append_right _ (mem_cons_of_mem _ hp))
        have hLj'_alt : Alt (L1 ++ (true, U') :: L2) := by
          have hfst : (L1 ++ (true, U') :: L2).map Prod.fst = Lj.map Prod.fst := by
            simp [hLj_eq]
          exact (alt_of_map_fst hfst).2 haj_alt
        have hsp_j' : splitAtVal j (blockOp i asc w) =
            some (pre_j, flatBlks (L1 ++ (true, U') :: L2)) :=
          splitAtVal_some.2 ⟨by rw [hblockOp_local]; simp [flatBlks, append_assoc, U'], hnj_pre_j⟩
        have hsm_j' : smallBlksAt j (blockOp i asc w) = smallBlks L1 ++ U' :: smallBlks L2 := by
          simp only [smallBlksAt, hsp_j', splitBlocks_flatBlks j _ hLj'_v hLj'_alt]
          simp [smallBlks]
        rw [hsm_j']
        -- Transfer Pairwise (BlkOrd asc) from smallBlks L1 ++ U  - - smallBlks L2 to U'!
        have hpw_1 := pairwise_append.1 hpw_j
        rw [pairwise_append]
        refine ⟨hpw_1.1, ?_, ?_⟩
        · rw [pairwise_cons] at hpw_1 ⊢
          refine ⟨fun V hV => ?_, hpw_1.2.1.2⟩
          have hord := hpw_1.2.1.1 V hV
          cases asc <;> simp only [BlkOrd, Bool.false_eq_true, ↓reduceIte, BlkLt] at hord ⊢
          · intro v hv u hu; exact hord v hv u (hU'perm.subset hu)
          · intro u hu v hv; exact hord u (hU'perm.subset hu) v hv
        · intro X hX Y hY
          rcases mem_cons.1 hY with rfl | hY
          · have hord := hpw_1.2.2 X hX U (mem_cons_self ..)
            cases asc <;> simp only [BlkOrd, Bool.false_eq_true, ↓reduceIte, BlkLt] at hord ⊢
            · intro u hu x hx; exact hord u (hU'perm.subset hu) x hx
            · intro x hx u hu; exact hord x hx u (hU'perm.subset hu)
          · exact hpw_1.2.2 X hX Y (mem_cons_of_mem _ hY)

/-! ### Lemma B2: blockOp preserves comparability for j < i -/

lemma smallBlks_splitBlocks_prepend_ge {j : ℕ} :
    ∀ {B v : List ℕ}, (∀ x ∈ B, j ≤ x) →
      smallBlks (splitBlocks j (B ++ v)) = smallBlks (splitBlocks j v)
  | [], v, _ => rfl
  | a :: B', v, hB => by
    have ha : decide (a < j) = false := decide_eq_false (by have := hB a (mem_cons_self ..); omega)
    have ih := smallBlks_splitBlocks_prepend_ge (B := B') (v := v)
      (fun x hx => hB x (mem_cons_of_mem _ hx))
    rw [cons_append, splitBlocks]
    generalize splitBlocks j (B' ++ v) = L at ih ⊢
    cases L with
    | nil => simp [stepBlk, ha, smallBlks] at ih ⊢; exact ih
    | cons p rest =>
      rcases p with ⟨b, blk⟩
      cases b <;> simp [stepBlk, ha, smallBlks] at ih ⊢ <;> exact ih

lemma smallBlks_splitBlocks_append_ge_sep {j : ℕ} {u B v : List ℕ}
    (hBne : B ≠ []) (hB : ∀ x ∈ B, j ≤ x) :
    smallBlks (splitBlocks j (u ++ B ++ v)) =
      smallBlks (splitBlocks j u) ++ smallBlks (splitBlocks j v) := by
  obtain ⟨hv_v, ha_v, hf_v⟩ := splitBlocks_spec j v
  cases hsp_v : splitBlocks j v with
  | nil =>
    have hv0 : v = [] := by rw [← hf_v, hsp_v]; rfl
    subst hv0
    rw [append_nil]
    simpa [smallBlks] using (splitBlocks_append_all_ge (i := j) (u := u) hB).1
  | cons p rest =>
    rcases p with ⟨b, blk⟩
    have hv_p := hv_v (b, blk) (by rw [hsp_v]; simp)
    cases b
    · -- v starts with (false, blk): merge B ++ blk!
      have hBblk : ∀ x ∈ B ++ blk, j ≤ x := fun x hx => by
        rcases mem_append.1 hx with hx | hx
        · exact hB x hx
        · have := of_decide_eq_false (hv_p.2 x hx); omega
      have hv_rest : ValidBlks j ((false, B ++ blk) :: rest) := by
        intro q hq
        rcases mem_cons.1 hq with rfl | hq
        · exact ⟨by simp [hBne], fun x hx => decide_eq_false (by have := hBblk x hx; omega)⟩
        · exact hv_v q (by rw [hsp_v]; exact mem_cons_of_mem _ hq)
      have ha_rest : Alt ((false, B ++ blk) :: rest) := by
        rw [hsp_v] at ha_v
        have hfst : ((false, B ++ blk) :: rest).map Prod.fst = ((false, blk) :: rest).map Prod.fst := rfl
        exact (alt_of_map_fst hfst).2 ha_v
      have hv_eq : u ++ B ++ v = u ++ flatBlks ((false, B ++ blk) :: rest) := by
        rw [← hf_v, hsp_v]; simp [flatBlks, append_assoc]
      rw [hv_eq, (splitBlocks_append_false_head (u := u) hv_rest ha_rest).1]
      simp [smallBlks]
    · -- v starts with (true, blk): (false, B) :: (true, blk) :: rest is ValidBlks & Alt!
      have hv_rest : ValidBlks j ((false, B) :: (true, blk) :: rest) := by
        intro q hq
        rcases mem_cons.1 hq with rfl | hq
        · exact ⟨hBne, fun x hx => decide_eq_false (by have := hB x hx; omega)⟩
        · exact hv_v q (by rw [hsp_v]; exact hq)
      have ha_rest : Alt ((false, B) :: (true, blk) :: rest) := by
        rw [hsp_v] at ha_v
        exact ⟨by simp, ha_v⟩
      have hv_eq : u ++ B ++ v = u ++ flatBlks ((false, B) :: (true, blk) :: rest) := by
        rw [← hf_v, hsp_v]; simp [flatBlks, append_assoc]
      rw [hv_eq, (splitBlocks_append_false_head (u := u) hv_rest ha_rest).1]

lemma smallBlks_splitBlocks_flatBlks_lt {j i : ℕ} (hji : j < i) :
    ∀ {L : List (Bool × List ℕ)}, ValidBlks i L → Alt L →
      smallBlks (splitBlocks j (flatBlks L)) =
        (smallBlks L).flatMap (fun U => smallBlks (splitBlocks j U))
  | [], _, _ => by simp [flatBlks, splitBlocks, smallBlks]
  | (false, B) :: rest, hv, ha => by
    have hB : ∀ x ∈ B, j ≤ x := fun x hx => by
      have := (valid_mem_lt hv (mem_cons_self ..) hx).2 rfl; omega
    have hrest_v : ValidBlks i rest := fun q hq => hv q (mem_cons_of_mem _ hq)
    have hrest_a : Alt rest := by cases rest with | nil => trivial | cons _ _ => exact ha.2
    change smallBlks (splitBlocks j (B ++ flatBlks rest)) = _
    rw [smallBlks_splitBlocks_prepend_ge hB, smallBlks_splitBlocks_flatBlks_lt hji hrest_v hrest_a]
    simp [smallBlks]
  | (true, U) :: rest, hv, ha => by
    cases rest with
    | nil => simp [flatBlks, smallBlks]
    | cons q rest' =>
      have hq1 : q.1 = false := by
        have hne : true ≠ q.1 := ha.1
        cases h : q.1 <;> simp_all
      rcases q with ⟨qb, B⟩
      subst hq1
      have hBne : B ≠ [] := (hv (false, B) (mem_cons_of_mem _ (mem_cons_self ..))).1
      have hB : ∀ x ∈ B, j ≤ x := fun x hx => by
        have := (valid_mem_lt hv (mem_cons_of_mem _ (mem_cons_self ..)) hx).2 rfl; omega
      have hrest'_v : ValidBlks i rest' := fun r hr =>
        hv r (mem_cons_of_mem _ (mem_cons_of_mem _ hr))
      have hrest'_a : Alt rest' := by cases rest' with | nil => trivial | cons _ _ => exact ha.2.2
      have hflat : flatBlks ((true, U) :: (false, B) :: rest') = U ++ B ++ flatBlks rest' := by
        simp [flatBlks, append_assoc]
      rw [hflat, smallBlks_splitBlocks_append_ge_sep hBne hB,
          smallBlks_splitBlocks_flatBlks_lt hji hrest'_v hrest'_a]
      simp [smallBlks]

lemma split_before_after_nodup {w pre_a suf_a pre_b suf_b : List ℕ} {a b : ℕ}
    (hnd : w.Nodup) (hab : a ≠ b)
    (ha : w = pre_a ++ a :: suf_a) (hb : w = pre_b ++ b :: suf_b) (hb_suf : b ∈ suf_a) :
    ∃ mid, suf_a = mid ++ b :: suf_b ∧ pre_b = pre_a ++ a :: mid := by
  have heq : pre_a ++ a :: suf_a = pre_b ++ b :: suf_b := ha.symm.trans hb
  have hnb_pre_a : b ∉ pre_a := fun h =>
    (nodup_append.1 (ha ▸ hnd)).2.2 b h b (mem_cons_of_mem a hb_suf) rfl
  have hnd_a : (pre_a ++ a :: suf_a).Nodup := ha ▸ hnd
  clear ha hb hnd
  induction pre_a generalizing pre_b with
  | nil =>
    cases pre_b with
    | nil => simp at heq; exact absurd heq.1 hab
    | cons x pre_b' =>
      simp only [nil_append, cons_append, cons.injEq] at heq
      rcases heq with ⟨rfl, htail⟩
      exact ⟨pre_b', htail, rfl⟩
  | cons x pre_a' ih =>
    cases pre_b with
    | nil =>
      simp only [cons_append, nil_append, cons.injEq] at heq
      rcases heq with ⟨rfl, _⟩
      exact absurd (mem_cons_self ..) hnb_pre_a
    | cons y pre_b' =>
      simp only [cons_append, cons.injEq] at heq
      rcases heq with ⟨rfl, htail⟩
      obtain ⟨mid, hs, hp⟩ := ih htail (fun h => hnb_pre_a (mem_cons_of_mem _ h)) (nodup_cons.1 hnd_a).2
      exact ⟨mid, hs, by simp [hp]⟩

lemma blockOp_preserves_comp_lt {i j : ℕ} {asc : Bool} {w : List ℕ}
    (hnd : w.Nodup) (hci : BlkComp (smallBlksAt i w)) (hji : j < i)
    (hcj : BlkComp (smallBlksAt j w)) :
    BlkComp (smallBlksAt j (blockOp i asc w)) := by
  cases hsp_i : splitAtVal i w with
  | none =>
    have : blockOp i asc w = w := by simp [blockOp, hsp_i]
    rwa [this]
  | some ps_i =>
    rcases ps_i with ⟨pre_i, suf_i⟩
    obtain ⟨hw_i, hni_pre_i⟩ := splitAtVal_some.1 hsp_i
    cases hsp_j : splitAtVal j w with
    | none =>
      have hnj : j ∉ w := splitAtVal_none.1 hsp_j
      have hnj' : j ∉ blockOp i asc w := fun h => hnj ((blockOp_perm i asc w).subset h)
      simp [smallBlksAt, splitAtVal_none.2 hnj', BlkComp]
    | some ps_j =>
      rcases ps_j with ⟨pre_j, suf_j⟩
      obtain ⟨hw_j, hnj_pre_j⟩ := splitAtVal_some.1 hsp_j
      set L := splitBlocks i suf_i
      set ss := sortBlks asc (smallBlks L)
      set L' := replaceSmall L ss
      obtain ⟨hvi, hai, hfi⟩ := splitBlocks_spec i suf_i
      have hperm_ss : ss.Perm (smallBlks L) := sortBlks_perm asc _
      have hvi' := validBlks_replaceSmall hvi hperm_ss
      have hai' := (alt_of_map_fst (replaceSmall_map_fst L ss)).2 hai
      have hw'_eq : blockOp i asc w = pre_i ++ i :: flatBlks L' := by
        simp [blockOp, hsp_i, L, ss, L']
      -- Split on whether i ∈ suf_j (j before i) or j ∈ suf_i (i before j)!
      have hi_mem : i ∈ w := by rw [hw_i]; simp
      rw [hw_j] at hi_mem
      rcases mem_append.1 hi_mem with hi_pre_j | hi_jsuf
      · -- Case 2: i ∈ pre_j, so j ∈ suf_i (i appears BEFORE j)!
        have hj_suf_i : j ∈ suf_i := by
          have hj_mem : j ∈ pre_i ++ i :: suf_i := by rw [← hw_i, hw_j]; simp
          rcases mem_append.1 hj_mem with hj_pre_i | hj_isuf
          · exfalso
            have hnot : ∀ {A B C D : List ℕ} {x y : ℕ}, x ≠ y → (A ++ x :: B).Nodup →
                A ++ x :: B = C ++ y :: D → x ∈ C → y ∈ A → False := by
              intro A B C D x y hxy hndA hAB hxC hyA
              induction A generalizing C with
              | nil => simp at hyA
              | cons a A' ih =>
                cases C with
                | nil => simp at hxC
                | cons c C' =>
                  simp only [cons_append, cons.injEq] at hAB
                  rcases hAB with ⟨rfl, htail⟩
                  rcases mem_cons.1 hyA with rfl | hyA'
                  · have hny : y ∉ A' ++ x :: B := (nodup_cons.1 hndA).1
                    exact hny (by rw [htail]; simp)
                  · rcases mem_cons.1 hxC with rfl | hxC'
                    · have hnx : x ∉ A' ++ x :: B := (nodup_cons.1 hndA).1
                      exact hnx (by simp)
                    · exact ih (nodup_cons.1 hndA).2 htail hxC' hyA'
            exact hnot (by omega) (hw_i ▸ hnd) (hw_i.symm.trans hw_j) hi_pre_j hj_pre_i
          · rcases mem_cons.1 hj_isuf with rfl | hj_suf
            · omega
            · exact hj_suf
        -- j ∈ flatBlks L, so j lies in some (true, U) ∈ L (since j < i)!
        have hj_flat : j ∈ flatBlks L := by rwa [hfi]
        obtain ⟨pU, hpU_L, hj_pU⟩ := mem_flatBlks_iff.1 hj_flat
        have hpU_true : pU.1 = true := by
          have := (hvi pU hpU_L).2 j hj_pU
          rw [decide_eq_true hji] at this; exact this.symm
        set U := pU.2
        have hpU_eq : pU = (true, U) := by rcases pU with ⟨b, blk⟩; simp_all [U]
        rw [hpU_eq] at hpU_L
        -- Split U at j - U = U_pre ++ j  - - U_suf!
        cases hspU : splitAtVal j U with
        | none => exact absurd hj_pU (splitAtVal_none.1 hspU)
        | some psU =>
          rcases psU with ⟨U_pre, U_suf⟩
          obtain ⟨hUeq, hnj_Upre⟩ := splitAtVal_some.1 hspU
          -- First show smallBlks (splitBlocks j U_suf) is a sublist of smallBlksAt j w!
          have hUsuf_comp : BlkComp (smallBlks (splitBlocks j U_suf)) := by
            obtain ⟨L1, L2, hL_eq⟩ := append_of_mem hpU_L
            have hw_eqU : w = (pre_i ++ i :: flatBlks L1 ++ U_pre) ++ j :: (U_suf ++ flatBlks L2) := by
              have hfi' : suf_i = flatBlks L := hfi.symm
              rw [hw_i, hfi', hL_eq, hUeq]; simp [flatBlks, append_assoc]
            have hnj_preU : j ∉ pre_i ++ i :: flatBlks L1 ++ U_pre := by
              intro h
              have hndU : ((pre_i ++ i :: flatBlks L1 ++ U_pre) ++ j :: (U_suf ++ flatBlks L2)).Nodup := by
                rwa [← hw_eqU]
              exact (nodup_append.1 hndU).2.2 j h j (mem_cons_self ..) rfl
            have hsp_j_U : splitAtVal j w = some (pre_i ++ i :: flatBlks L1 ++ U_pre, U_suf ++ flatBlks L2) :=
              splitAtVal_some.2 ⟨hw_eqU, hnj_preU⟩
            have hsm_j_eq : smallBlksAt j w = smallBlks (splitBlocks j (U_suf ++ flatBlks L2)) := by
              simp [smallBlksAt, hsp_j_U]
            rw [hsm_j_eq] at hcj
            cases hL2 : L2 with
            | nil =>
              rw [hL2] at hcj
              simpa [flatBlks] using hcj
            | cons q rest =>
              have hq1 : q.1 = false := by
                have hinf : [(true, U), q] <:+: L := ⟨L1, rest, by simp [hL_eq, hL2]⟩
                have hne := alt_infix_ne hai hinf
                cases h : q.1 <;> simp_all
              rcases q with ⟨qb, B⟩
              subst hq1
              have hB_L : (false, B) ∈ L := by rw [hL_eq, hL2]; simp
              have hBne : B ≠ [] := (hvi (false, B) hB_L).1
              have hBge : ∀ x ∈ B, j ≤ x := fun x hx => by
                have := (valid_mem_lt hvi hB_L hx).2 rfl; omega
              have hflat_L2 : U_suf ++ flatBlks ((false, B) :: rest) = U_suf ++ B ++ flatBlks rest := by
                simp [flatBlks, append_assoc]
              rw [hL2, hflat_L2, smallBlks_splitBlocks_append_ge_sep hBne hBge] at hcj
              exact (pairwise_append.1 hcj).1
          -- Now in L', (true, U) ∈ L' (since L'.Perm L)!
          have hpU_L' : (true, U) ∈ L' := (replaceSmall_perm hperm_ss).symm.subset hpU_L
          obtain ⟨L'1, L'2, hL'_eq⟩ := append_of_mem hpU_L'
          have hw'_eqU : blockOp i asc w =
              (pre_i ++ i :: flatBlks L'1 ++ U_pre) ++ j :: (U_suf ++ flatBlks L'2) := by
            rw [hw'_eq, hL'_eq, hUeq]; simp [flatBlks, append_assoc]
          have hnd' : (blockOp i asc w).Nodup := (blockOp_perm i asc w).nodup_iff.2 hnd
          have hnj_preU' : j ∉ pre_i ++ i :: flatBlks L'1 ++ U_pre := by
            intro h
            have hndU' : ((pre_i ++ i :: flatBlks L'1 ++ U_pre) ++ j :: (U_suf ++ flatBlks L'2)).Nodup := by
              rwa [← hw'_eqU]
            exact (nodup_append.1 hndU').2.2 j h j (mem_cons_self ..) rfl
          have hsp_j' : splitAtVal j (blockOp i asc w) =
              some (pre_i ++ i :: flatBlks L'1 ++ U_pre, U_suf ++ flatBlks L'2) :=
            splitAtVal_some.2 ⟨hw'_eqU, hnj_preU'⟩
          have hsm_j'_eq : smallBlksAt j (blockOp i asc w) =
              smallBlks (splitBlocks j (U_suf ++ flatBlks L'2)) := by
            simp [smallBlksAt, hsp_j']
          rw [hsm_j'_eq]
          -- smallBlks L' = ss is Pairwise (BlkOrd asc)!
          have hpw_L' : (smallBlks L').Pairwise (BlkOrd asc) := by
            rw [smallBlks_replaceSmall L ss hperm_ss.length_eq]
            have hsm_eq : smallBlks L = smallBlksAt i w := by simp [smallBlksAt, hsp_i, L]
            have hci' : BlkComp (smallBlks L) := by rwa [hsm_eq]
            refine sortBlks_pairwise_blkOrd hci' ?_
            intro X hX
            simp only [smallBlks, mem_map, mem_filter] at hX
            obtain ⟨p, ⟨hp, _⟩, rfl⟩ := hX
            exact (hvi p hp).1
          rw [hL'_eq] at hpw_L'
          have hsm_L'_sp : smallBlks (L'1 ++ (true, U) :: L'2) =
              smallBlks L'1 ++ U :: smallBlks L'2 := by simp [smallBlks]
          rw [hsm_L'_sp] at hpw_L'
          have hU_rel_L'2 : ∀ V ∈ smallBlks L'2, BlkOrd asc U V :=
            (pairwise_cons.1 (pairwise_append.1 hpw_L').2.1).1
          have hpw_L'2 : (smallBlks L'2).Pairwise (BlkOrd asc) :=
            (pairwise_cons.1 (pairwise_append.1 hpw_L').2.1).2
          cases asc
          · -- asc = false: L'2 is either [] or starts with (false, B), and every V ∈ smallBlks L'2 has V ≺ U (< j)!
            cases hL'2 : L'2 with
            | nil => simpa [flatBlks] using hUsuf_comp
            | cons q rest =>
              have hq1 : q.1 = false := by
                have hinf : [(true, U), q] <:+: L' := ⟨L'1, rest, by simp [hL'_eq, hL'2]⟩
                have hne := alt_infix_ne hai' hinf
                cases h : q.1 <;> simp_all
              rcases q with ⟨qb, B⟩
              subst hq1
              have hrest_v_j : ValidBlks j ((false, B) :: rest) := by
                intro p hp
                have hp_L' : p ∈ L' := by rw [hL'_eq, hL'2]; exact mem_append_right _ (mem_cons_of_mem _ hp)
                refine ⟨(hvi' p hp_L').1, fun x hx => ?_⟩
                cases hp1 : p.1
                · have := (valid_mem_lt hvi' hp_L' hx).2 hp1
                  exact decide_eq_false (by omega)
                · have hp_sm : p.2 ∈ smallBlks L'2 := by
                    rw [hL'2]; simp only [smallBlks, mem_map, mem_filter]
                    exact ⟨p, ⟨hp, hp1⟩, rfl⟩
                  have hord := hU_rel_L'2 p.2 hp_sm
                  simp only [BlkOrd, Bool.false_eq_true, ↓reduceIte, BlkLt] at hord
                  exact decide_eq_true (hord x hx j hj_pU)
              have hrest_alt : Alt ((false, B) :: rest) := by
                have : ∀ (M N : List (Bool × List ℕ)), Alt (M ++ N) → Alt N := by
                  intro M N
                  induction M with
                  | nil => exact id
                  | cons a r ih =>
                    intro h
                    cases r with
                    | nil => cases N with | nil => trivial | cons b N' => exact h.2
                    | cons a2 r' => exact ih h.2
                exact this (L'1 ++ [(true, U)]) ((false, B) :: rest)
                  (by rw [← hL'2, append_assoc]; simpa [← hL'_eq] using hai')
              rw [(splitBlocks_append_false_head (u := U_suf) hrest_v_j hrest_alt).1]
              unfold BlkComp
              rw [pairwise_append]
              refine ⟨hUsuf_comp, ?_, ?_⟩
              · exact blkComp_of_pairwise_blkOrd (by simpa [hL'2, smallBlks] using hpw_L'2)
              · intro S hS V hV
                have hS_sub_U : ∀ s ∈ S, s ∈ U := fun s hs => by
                  have hs_suf : s ∈ U_suf := by
                    rw [← (splitBlocks_spec j U_suf).2.2]
                    simp only [smallBlks, mem_map, mem_filter] at hS
                    obtain ⟨p, ⟨hp, _⟩, rfl⟩ := hS
                    exact mem_flatBlks_iff.2 ⟨p, hp, hs⟩
                  rw [hUeq]; exact mem_append_right _ (mem_cons_of_mem _ hs_suf)
                have hV_L'2 : V ∈ smallBlks L'2 := by simpa [hL'2, smallBlks] using hV
                have hord := hU_rel_L'2 V hV_L'2
                simp only [BlkOrd, Bool.false_eq_true, ↓reduceIte, BlkLt] at hord
                exact Or.inr (fun v hv s hs => hord v hv s (hS_sub_U s hs))
          · -- asc = true: every element of flatBlks L'2 is ≥ j!
            have hge_L'2 : ∀ x ∈ flatBlks L'2, j ≤ x := by
              intro x hx
              obtain ⟨p, hp, hxp⟩ := mem_flatBlks_iff.1 hx
              have hp_L' : p ∈ L' := by rw [hL'_eq]; exact mem_append_right _ (mem_cons_of_mem _ hp)
              cases hp1 : p.1
              · have := (valid_mem_lt hvi' hp_L' hxp).2 hp1; omega
              · have hp_sm : p.2 ∈ smallBlks L'2 := by
                  simp only [smallBlks, mem_map, mem_filter]
                  exact ⟨p, ⟨hp, hp1⟩, rfl⟩
                have hord := hU_rel_L'2 p.2 hp_sm
                simp only [BlkOrd, ↓reduceIte, BlkLt] at hord
                exact le_of_lt (hord j hj_pU x hxp)
            rw [(splitBlocks_append_all_ge (i := j) (u := U_suf) hge_L'2).1]
            exact hUsuf_comp
      · -- Case 1: i ∈ j :: suf_j, so i ∈ suf_j (j appears BEFORE i)!
        rcases mem_cons.1 hi_jsuf with rfl | hi_suf_j
        · omega
        obtain ⟨mid, hsuf_j, hpre_i⟩ := split_before_after_nodup hnd (by omega) hw_j hw_i hi_suf_j
        have hsp_j' : splitAtVal j (blockOp i asc w) = some (pre_j, mid ++ i :: flatBlks L') :=
          splitAtVal_some.2 ⟨by rw [hw'_eq, hpre_i]; simp [append_assoc], hnj_pre_j⟩
        have hsm_j_w : smallBlksAt j w =
            smallBlks (splitBlocks j mid) ++
              (smallBlks L).flatMap (fun U => smallBlks (splitBlocks j U)) := by
          simp only [smallBlksAt, hsp_j, hsuf_j]
          have h1 : mid ++ i :: suf_i = mid ++ [i] ++ flatBlks L := by rw [hfi]; simp
          rw [h1, smallBlks_splitBlocks_append_ge_sep (cons_ne_nil i [])
            (by intro x hx; simp at hx; omega),
            smallBlks_splitBlocks_flatBlks_lt hji hvi hai]
        have hsm_j_w' : smallBlksAt j (blockOp i asc w) =
            smallBlks (splitBlocks j mid) ++
              (smallBlks L').flatMap (fun U => smallBlks (splitBlocks j U)) := by
          simp only [smallBlksAt, hsp_j']
          have h1 : mid ++ i :: flatBlks L' = mid ++ [i] ++ flatBlks L' := by simp
          rw [h1, smallBlks_splitBlocks_append_ge_sep (cons_ne_nil i [])
            (by intro x hx; simp at hx; omega),
            smallBlks_splitBlocks_flatBlks_lt hji hvi' hai']
        rw [hsm_j_w']
        rw [hsm_j_w] at hcj
        have hperm_sm : (smallBlks L').Perm (smallBlks L) := by
          rw [smallBlks_replaceSmall L ss hperm_ss.length_eq]; exact hperm_ss
        have hperm_flat : ((smallBlks L').flatMap (fun U => smallBlks (splitBlocks j U))).Perm
            ((smallBlks L).flatMap (fun U => smallBlks (splitBlocks j U))) :=
          hperm_sm.flatMap (fun _ _ => Perm.refl _)
        exact blkComp_perm (hperm_flat.append_left _) hcj

/-! ### Step-by-step invariant of runOp -/

/-- Run `blockOp` from `n` down to `m + 1`: `runRange asc n m w` applies `n, n-1, ..., m+1`. -/
def runRange (asc : Bool) : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, w => w
  | k + 1, m, w =>
      if m < k + 1 then runRange asc k m (blockOp (k + 1) asc w)
      else w

lemma runRange_zero (asc : Bool) (n : ℕ) (w : List ℕ) :
    runRange asc n 0 w = runOp asc n w := by
  induction n generalizing w with
  | zero => rfl
  | succ k ih =>
    simp only [runRange, Nat.zero_lt_succ, ↓reduceIte, runOp]
    exact ih _

lemma runRange_self (asc : Bool) (n : ℕ) (w : List ℕ) :
    runRange asc n n w = w := by
  cases n with
  | zero => rfl
  | succ k => simp [runRange]

lemma runRange_step_down (asc : Bool) {n m : ℕ} (hmn : m < n) (w : List ℕ) :
    runRange asc n m w = blockOp (m + 1) asc (runRange asc n (m + 1) w) := by
  induction n generalizing w with
  | zero => omega
  | succ k ih =>
    simp only [runRange, hmn, ↓reduceIte]
    by_cases h : m + 1 < k + 1
    · rw [if_pos h]
      exact ih (by omega) _
    · have hmk : m = k := by omega
      subst hmk
      rw [if_neg (by omega), runRange_self]

lemma runOp_eq_runOp_runRange (asc : Bool) {n m : ℕ} (hmn : m ≤ n) (w : List ℕ) :
    runOp asc n w = runOp asc m (runRange asc n m w) := by
  induction m with
  | zero => simp [runOp, runRange_zero]
  | succ m ih =>
    rw [ih (by omega), runRange_step_down asc hmn, runOp]

lemma runRange_perm (asc : Bool) (n m : ℕ) (w : List ℕ) :
    (runRange asc n m w).Perm w := by
  induction n generalizing w with
  | zero => exact Perm.refl w
  | succ k ih =>
    simp only [runRange]
    split_ifs
    · exact (ih _).trans (blockOp_perm (k + 1) asc w)
    · exact Perm.refl w

lemma runRange_stats {asc : Bool} {n m : ℕ} {w : List ℕ} (hnd : w.Nodup) :
    descentTops (runRange asc n m w) = descentTops w ∧
    descentBottoms (runRange asc n m w) = descentBottoms w ∧
    ascentTops (runRange asc n m w) = ascentTops w := by
  induction n generalizing w with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ k ih =>
    simp only [runRange]
    split_ifs
    · have h1 := blockOp_stats (i := k + 1) (asc := asc) hnd
      have hnd' := (blockOp_perm (k + 1) asc w).nodup_iff.2 hnd
      have h2 := ih hnd'
      exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩
    · exact ⟨rfl, rfl, rfl⟩

lemma runRange_inv {asc : Bool} {n : ℕ} {w : List ℕ}
    (hnd : w.Nodup) (hbd : ∀ x ∈ w, x ≤ n)
    (hcomp0 : ∀ j, BlkComp (smallBlksAt j w)) :
    ∀ m ≤ n,
      (∀ j, m < j → NoPatAt asc j (runRange asc n m w)) ∧
      (∀ j, j ≤ m → BlkComp (smallBlksAt j (runRange asc n m w))) := by
  intro m hmn
  -- Descending induction on d = n - m
  obtain ⟨d, hd⟩ : ∃ d, m + d = n := ⟨n - m, by omega⟩
  induction d generalizing m with
  | zero =>
    have hmn' : m = n := by omega
    subst hmn'
    rw [runRange_self]
    refine ⟨fun j hnj => ?_, fun j _ => hcomp0 j⟩
    intro a c b hsub _ _ _
    have := hbd j (hsub.subset (by simp))
    omega
  | succ d ih =>
    have hlt : m < n := by omega
    obtain ⟨hno_prev, hcomp_prev⟩ := ih (m + 1) (by omega) (by omega)
    rw [runRange_step_down asc hlt]
    set u := runRange asc n (m + 1) w
    have hnd_u : u.Nodup := (runRange_perm asc n (m + 1) w).nodup_iff.2 hnd
    have hc_m1 : BlkComp (smallBlksAt (m + 1) u) := hcomp_prev (m + 1) le_rfl
    refine ⟨fun j hmj => ?_, fun j hjm => ?_⟩
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hmj) with rfl | hgt
      · exact blockOp_noPatAt_self hnd_u hc_m1
      · exact blockOp_preserves_noPatAt_gt hnd_u hc_m1 hgt (hno_prev j hgt)
    · exact blockOp_preserves_comp_lt hnd_u hc_m1 (by omega) (hcomp_prev j (by omega))

lemma runOp_avoids_3241 {n : ℕ} {w : List ℕ}
    (hnd : w.Nodup) (hbd : ∀ x ∈ w, x ≤ n) (hav : ¬ Contains3142 w) :
    ¬ Contains3241 (runOp true n w) := by
  have hcomp0 : ∀ j, BlkComp (smallBlksAt j w) := fun j =>
    blkComp_of_pairwise_blkOrd ((noPatAt_iff_pairwise hnd).1 ((not_contains3142_iff w).1 hav j))
  have hinv := (runRange_inv (asc := true) hnd hbd hcomp0 0 (Nat.zero_le n)).1
  rw [runRange_zero] at hinv
  rw [not_contains3241_iff]
  intro j
  cases j with
  | zero =>
    intro a c b _ haj _ _
    omega
  | succ j' => exact hinv (j' + 1) (Nat.zero_lt_succ j')

lemma runOp_avoids_3142 {n : ℕ} {w : List ℕ}
    (hnd : w.Nodup) (hbd : ∀ x ∈ w, x ≤ n) (hav : ¬ Contains3241 w) :
    ¬ Contains3142 (runOp false n w) := by
  have hcomp0 : ∀ j, BlkComp (smallBlksAt j w) := fun j =>
    blkComp_of_pairwise_blkOrd ((noPatAt_iff_pairwise hnd).1 ((not_contains3241_iff w).1 hav j))
  have hinv := (runRange_inv (asc := false) hnd hbd hcomp0 0 (Nat.zero_le n)).1
  rw [runRange_zero] at hinv
  rw [not_contains3142_iff]
  intro j
  cases j with
  | zero =>
    intro a c b _ haj _ _
    omega
  | succ j' => exact hinv (j' + 1) (Nat.zero_lt_succ j')

/-! ### Part 3C: Two-sided inverse via skeleton induction -/

/-! #### Basic sublist helpers for `blockOp` -/

lemma filter_ge_blockOp (i : ℕ) (asc : Bool) (w : List ℕ) :
    (blockOp i asc w).filter (fun x => decide (i ≤ x)) = w.filter (fun x => decide (i ≤ x)) := by
  unfold blockOp
  cases hsp : splitAtVal i w with
  | none => rfl
  | some ps =>
    rcases ps with ⟨pre, suf⟩
    obtain ⟨hw, _⟩ := splitAtVal_some.1 hsp
    obtain ⟨hv, _, hf⟩ := splitBlocks_spec i suf
    set L := splitBlocks i suf
    set ss := sortBlks asc (smallBlks L)
    have hperm := sortBlks_perm asc (smallBlks L)
    have hv' := validBlks_replaceSmall hv hperm
    conv_rhs => rw [hw]
    simp only [filter_append, filter_cons, decide_eq_true (le_refl i), ↓reduceIte]
    rw [filter_ge_flatBlks hv', filter_false_replaceSmall, ← filter_ge_flatBlks hv, hf]

lemma sublist_ge_blockOp_iff {i : ℕ} {asc : Bool} {w s : List ℕ} (hs : ∀ x ∈ s, i ≤ x) :
    s <+ blockOp i asc w ↔ s <+ w := by
  have hf := filter_ge_blockOp i asc w
  constructor
  · intro h
    have h1 := h.filter (fun x => decide (i ≤ x))
    rw [filter_eq_self.2 (fun x hx => decide_eq_true (hs x hx)), hf] at h1
    exact h1.trans filter_sublist
  · intro h
    have h1 := h.filter (fun x => decide (i ≤ x))
    rw [filter_eq_self.2 (fun x hx => decide_eq_true (hs x hx)), ← hf] at h1
    exact h1.trans filter_sublist

lemma nodup_pair_order {w : List ℕ} (hnd : w.Nodup) {x y : ℕ}
    (hx : x ∈ w) (hy : y ∈ w) (hne : x ≠ y) :
    [x, y] <+ w ∨ [y, x] <+ w := by
  induction w with
  | nil => simp at hx
  | cons a t ih =>
    rcases mem_cons.1 hx with rfl | hx'
    · rcases mem_cons.1 hy with rfl | hy'
      · exact absurd rfl hne
      · exact Or.inl (pair_sub_of_mem hy')
    · rcases mem_cons.1 hy with rfl | hy'
      · exact Or.inr (pair_sub_of_mem hx')
      · rcases ih (nodup_cons.1 hnd).2 hx' hy' with h | h
        · exact Or.inl (h.cons a)
        · exact Or.inr (h.cons a)

lemma nodup_not_both_sub {w : List ℕ} (hnd : w.Nodup) {x y : ℕ} (hne : x ≠ y) :
    [x, y] <+ w → ¬ ([y, x] <+ w) := by
  induction w with
  | nil => intro h; simp at h
  | cons a t ih =>
    intro h1 h2
    have hnt : a ∉ t := (nodup_cons.1 hnd).1
    have hndt : t.Nodup := (nodup_cons.1 hnd).2
    cases h1 with
    | cons _ h1' =>
      cases h2 with
      | cons _ h2' => exact ih hndt h1' h2'
      | cons_cons _ h2' => exact hnt (h1'.subset (by simp))
    | cons_cons _ h1' =>
      cases h2 with
      | cons _ h2' => exact hnt (h2'.subset (by simp))
      | cons_cons _ _ => exact hne rfl

lemma sub2_append_cons_iff {a x y : ℕ} {pre suf : List ℕ} :
    ([x, y] <+ pre ++ a :: suf) ↔
      [x, y] <+ pre ∨ (x ∈ pre ∧ y = a) ∨ (x ∈ pre ∧ y ∈ suf) ∨ (x = a ∧ y ∈ suf) ∨ [x, y] <+ suf := by
  constructor
  · intro h
    rw [sublist_append_iff] at h
    obtain ⟨l1, l2, heq, h1, h2⟩ := h
    rcases split2_eq heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases h2 with
      | cons _ h2' => exact Or.inr (Or.inr (Or.inr (Or.inr h2')))
      | cons_cons _ h2' => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, singleton_sublist.1 h2'⟩)))
    · have hx : x ∈ pre := singleton_sublist.1 h1
      rcases mem_cons.1 (singleton_sublist.1 h2) with rfl | hy
      · exact Or.inr (Or.inl ⟨hx, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hx, hy⟩))
    · exact Or.inl h1
  · rintro (h | ⟨hx, rfl⟩ | ⟨hx, hy⟩ | ⟨rfl, hy⟩ | h)
    · exact h.trans (sublist_append_left pre _)
    · exact (singleton_sublist.2 hx).append (Sublist.cons_cons y (nil_sublist suf))
    · exact (singleton_sublist.2 hx).append ((singleton_sublist.2 hy).cons a)
    · exact (Sublist.cons_cons x (singleton_sublist.2 hy)).trans (sublist_append_right pre _)
    · exact (h.cons a).trans (sublist_append_right pre _)

lemma same_true_blk_of_no_ge_between {m x y : ℕ} {L : List (Bool × List ℕ)}
    (hv : ValidBlks m L) (ha : Alt L) (hxlt : x < m) (hylt : y < m)
    (hxy : [x, y] <+ flatBlks L)
    (hnog : ∀ z, m ≤ z → ¬ ([x, z, y] <+ flatBlks L)) :
    ∃ U, (true, U) ∈ L ∧ [x, y] <+ U := by
  induction L with
  | nil => simp [flatBlks] at hxy
  | cons p rest ih =>
    have hv_rest : ValidBlks m rest := fun q hq => hv q (mem_cons_of_mem _ hq)
    have ha_rest : Alt rest := by cases rest with | nil => trivial | cons _ _ => exact ha.2
    rcases sub2_cons_flat hxy with h1 | ⟨hx, hy⟩ | h2
    · obtain ⟨U, hU, hsub⟩ := ih hv_rest ha_rest h1 (fun z hz h3 =>
        hnog z hz (h3.trans (sublist_append_right p.2 (flatBlks rest))))
      exact ⟨U, mem_cons_of_mem _ hU, hsub⟩
    · exfalso
      have hp1 : p.1 = true := by
        have := (hv p (mem_cons_self ..)).2 x hx
        rw [decide_eq_true hxlt] at this; exact this.symm
      obtain ⟨q, hq, hyq⟩ := mem_flatBlks_iff.1 hy
      have hq1 : q.1 = true := by
        have := (hv_rest q hq).2 y hyq
        rw [decide_eq_true hylt] at this; exact this.symm
      have hpair : [(true, p.2), (true, q.2)] <+ p :: rest := by
        rcases p with ⟨pb, pblk⟩; rcases q with ⟨qb, qblk⟩
        subst hp1; subst hq1
        exact pair_sub_of_mem hq
      obtain ⟨B, hB⟩ := alt_pair_true_exists_false ha hpair
      have hBmem : (false, B) ∈ p :: rest := hB.subset (by simp)
      obtain ⟨z, zt, hBeq⟩ := exists_cons_of_ne_nil (hv (false, B) hBmem).1
      dsimp only at hBeq
      have hzB : z ∈ B := by simp [hBeq]
      have hzm : m ≤ z := (valid_mem_lt hv hBmem hzB).2 rfl
      exact hnog z hzm (flatBlks_sub_of_sub3 hB hx hzB hyq)
    · have hp1 : p.1 = true := by
        have := (hv p (mem_cons_self ..)).2 x (h2.subset (by simp))
        rw [decide_eq_true hxlt] at this; exact this.symm
      refine ⟨p.2, ?_, h2⟩
      cases p; simp only at hp1 ⊢; subst hp1; exact mem_cons_self ..

lemma blk_mem_unique_of_between {L : List (Bool × List ℕ)}
    (hc : BlkComp (smallBlks L)) {U V : List ℕ}
    (hU : (true, U) ∈ L) (hV : (true, V) ∈ L)
    {a x b : ℕ} (ha : a ∈ U) (hb : b ∈ U) (hx : x ∈ V) (hax : a < x) (hxb : x ≤ b) :
    V = U := by
  by_contra hne
  have hUsm : U ∈ smallBlks L := by
    simp only [smallBlks, mem_map, mem_filter]; exact ⟨(true, U), ⟨hU, rfl⟩, rfl⟩
  have hVsm : V ∈ smallBlks L := by
    simp only [smallBlks, mem_map, mem_filter]; exact ⟨(true, V), ⟨hV, rfl⟩, rfl⟩
  have hpor : [U, V] <+ smallBlks L ∨ [V, U] <+ smallBlks L := by
    have : ∀ {M : List (List ℕ)}, U ∈ M → V ∈ M → U ≠ V → [U, V] <+ M ∨ [V, U] <+ M := by
      intro M
      induction M with
      | nil => intro h; simp at h
      | cons A t ih =>
        intro hUM hVM hne'
        rcases mem_cons.1 hUM with rfl | hUM' <;> rcases mem_cons.1 hVM with rfl | hVM'
        · exact absurd rfl hne'
        · exact Or.inl (pair_sub_of_mem hVM')
        · exact Or.inr (pair_sub_of_mem hUM')
        · rcases ih hUM' hVM' hne' with h | h
          · exact Or.inl (h.cons A)
          · exact Or.inr (h.cons A)
    exact this hUsm hVsm (Ne.symm hne)
  have hcomp : BlkLt U V ∨ BlkLt V U := by
    rcases hpor with h | h
    · exact pairwise_iff_forall_sublist.1 hc h
    · exact (pairwise_iff_forall_sublist.1 hc h).symm
  rcases hcomp with hlt | hgt
  · have := hlt b hb x hx; omega
  · have := hgt x hx a ha; omega

/-! #### Invariant P1 (Branch 1) -/

def P1 (k M : ℕ) (w : List ℕ) : Prop :=
  [k, M] <+ w ∧
  (∀ y, M < y → ¬ ([k, y, M] <+ w)) ∧
  (∀ x, k < x → x < M → ¬ ([x, k] <+ w))

lemma P1_blockOp {k M m : ℕ} {asc : Bool} {w : List ℕ}
    (hnd : w.Nodup) (hkM : k < M) (hc : BlkComp (smallBlksAt m w)) (hP : P1 k M w) :
    P1 k M (blockOp m asc w) := by
  obtain ⟨hkM_sub, hno_mid, hno_before⟩ := hP
  have hnd' : (blockOp m asc w).Nodup := (blockOp_perm m asc w).nodup_iff.2 hnd
  by_cases hmk : m ≤ k
  · -- All elements k, M, y > M, x ∈ (k, M) are ≥ m!
    refine ⟨(sublist_ge_blockOp_iff (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> omega)).2 hkM_sub,
      fun y hy h => hno_mid y hy ((sublist_ge_blockOp_iff
        (by intro z hz; simp at hz; rcases hz with rfl | rfl | rfl <;> omega)).1 h),
      fun x hkx hxM h => hno_before x hkx hxM ((sublist_ge_blockOp_iff
        (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> omega)).1 h)⟩
  cases hsp : splitAtVal m w with
  | none =>
    have : blockOp m asc w = w := by simp [blockOp, hsp]
    rw [this]; exact ⟨hkM_sub, hno_mid, hno_before⟩
  | some ps =>
    rcases ps with ⟨pre, suf⟩
    obtain ⟨hw, hnm_pre⟩ := splitAtVal_some.1 hsp
    set L := splitBlocks m suf
    set ss := sortBlks asc (smallBlks L)
    set L' := replaceSmall L ss
    obtain ⟨hv, ha, hf⟩ := splitBlocks_spec m suf
    have hperm_ss : ss.Perm (smallBlks L) := sortBlks_perm asc _
    have hperm_L : L'.Perm L := replaceSmall_perm hperm_ss
    have hv' := validBlks_replaceSmall hv hperm_ss
    have ha' := (alt_of_map_fst (replaceSmall_map_fst L ss)).2 ha
    have hw'_eq : blockOp m asc w = pre ++ m :: flatBlks L' := by
      simp [blockOp, hsp, L, ss, L']
    have hnd_w : (pre ++ m :: suf).Nodup := hw ▸ hnd
    have hnd_w' : (pre ++ m :: flatBlks L').Nodup := hw'_eq ▸ hnd'
    have hflat_perm : (flatBlks L').Perm suf := by
      rw [← hf]; exact flatBlks_replaceSmall_perm hperm_ss
    by_cases hmM : m < M
    · -- k < m < M: by hno_before, ¬ [m, k] <+ w, so k ∈ pre!
      have hk_pre : k ∈ pre := by
        have hk_mem : k ∈ pre ++ m :: suf := by rw [← hw]; exact hkM_sub.subset (by simp)
        rcases mem_append.1 hk_mem with hk | hk
        · exact hk
        · rcases mem_cons.1 hk with rfl | hk_suf
          · omega
          · exfalso
            have hmk_sub : [m, k] <+ w := by
              rw [hw]
              exact (Sublist.cons_cons m (singleton_sublist.2 hk_suf)).trans
                (sublist_append_right pre _)
            exact hno_before m (by omega) hmM hmk_sub
      have hM_not_pre_or : ∀ y, M ≤ y → ([k, y] <+ pre ++ m :: flatBlks L' ↔ [k, y] <+ pre ++ m :: suf) := by
        intro y hy
        rw [sub2_append_cons_iff, sub2_append_cons_iff]
        have h1 : y ∈ flatBlks L' ↔ y ∈ suf := hflat_perm.mem_iff
        have hne_k : k ≠ m := by omega
        have hnk_suf : k ∉ suf := fun h => (nodup_append.1 hnd_w).2.2 k hk_pre k (mem_cons_of_mem m h) rfl
        have hnk_flat : k ∉ flatBlks L' := fun h => hnk_suf (hflat_perm.subset h)
        constructor
        · rintro (h | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨rfl, _⟩ | h)
          · exact Or.inl h
          · exact Or.inr (Or.inl ⟨h1', h2'⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨h1', h1.1 h2'⟩))
          · omega
          · exact absurd (h.subset (by simp)) hnk_flat
        · rintro (h | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨rfl, _⟩ | h)
          · exact Or.inl h
          · exact Or.inr (Or.inl ⟨h1', h2'⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨h1', h1.2 h2'⟩))
          · omega
          · exact absurd (h.subset (by simp)) hnk_suf
      rw [hw'_eq]
      refine ⟨(hM_not_pre_or M le_rfl).2 (hw ▸ hkM_sub), ?_, ?_⟩
      · intro y hy hsub3
        -- [k, y, M] <+ pre ++ m  - - flatBlks L' with m < M < y!
        -- Split at pre vs m  - - flatBlks L' - since k ∈ pre and k ∉ m  - - flatBlks L', k is in pre!
        rw [sublist_append_iff] at hsub3
        obtain ⟨l1, l2, heq, h1, h2⟩ := hsub3
        have hnk_suf' : k ∉ m :: flatBlks L' := fun h =>
          (nodup_append.1 hnd_w').2.2 k hk_pre k h rfl
        rcases split3_eq heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd (h2.subset (by simp)) hnk_suf'
        · -- k ∈ pre and [y, M] <+ m :: flatBlks L' → [y, M] <+ flatBlks L' (both > m) → [y, M] <+ suf!
          have hyM_flat : [y, M] <+ flatBlks L' := by
            cases h2 with
            | cons _ h' => exact h'
            | cons_cons _ _ => omega
          have hyM_suf : [y, M] <+ suf := by
            rw [← hf]
            exact sublist_ge_replaceSmall hv hperm_ss
              (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> omega) hyM_flat
          exact hno_mid y hy (by
            rw [hw]; exact (singleton_sublist.2 hk_pre).append (hyM_suf.cons m))
        · -- [k, y] <+ pre and M ∈ m :: flatBlks L' → M ∈ suf!
          have hM_suf : M ∈ suf := by
            rcases mem_cons.1 (singleton_sublist.1 h2) with rfl | hm'
            · omega
            · exact hflat_perm.subset hm'
          exact hno_mid y hy (by
            rw [hw]; exact h1.append ((singleton_sublist.2 hM_suf).cons m))
        · exact hno_mid y hy (by rw [hw]; exact h1.trans (sublist_append_left pre _))
      · intro x hkx hxM hxk
        have hnk_suf' : k ∉ m :: flatBlks L' := fun h =>
          (nodup_append.1 hnd_w').2.2 k hk_pre k h rfl
        rcases sub2_append_cons_iff.1 hxk with
          h | ⟨_, rfl⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | h
        · exact hno_before x hkx hxM (by rw [hw]; exact h.trans (sublist_append_left pre _))
        · omega
        · exact absurd (mem_cons_of_mem m h2) hnk_suf'
        · exact absurd (mem_cons_of_mem m h2) hnk_suf'
        · exact absurd (mem_cons_of_mem m (h.subset (by simp))) hnk_suf'
    · by_cases hm_eq : m = M
      · -- m = M: since [k, M] <+ w, k ∈ pre!
        subst hm_eq
        have hk_pre : k ∈ pre := by
          have hk_mem : k ∈ pre ++ m :: suf := by rw [← hw]; exact hkM_sub.subset (by simp)
          rcases mem_append.1 hk_mem with hk | hk
          · exact hk
          · rcases mem_cons.1 hk with rfl | hk_suf
            · omega
            · exfalso
              have hmk_sub : [m, k] <+ w := by
                rw [hw]
                exact (Sublist.cons_cons m (singleton_sublist.2 hk_suf)).trans (sublist_append_right pre _)
              exact nodup_not_both_sub hnd (by omega) hkM_sub hmk_sub
        have hnm_flat : m ∉ flatBlks L' := (nodup_cons.1 (nodup_append.1 hnd_w').2.1).1
        rw [hw'_eq]
        refine ⟨(singleton_sublist.2 hk_pre).append (Sublist.cons_cons m (nil_sublist _)), ?_, ?_⟩
        · intro y hy hsub3
          rw [sublist_append_iff] at hsub3
          obtain ⟨l1, l2, heq, h1, h2⟩ := hsub3
          rcases split3_eq heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact absurd (h2.subset (by simp))
              (fun h => (nodup_append.1 hnd_w').2.2 k hk_pre k h rfl)
          · cases h2 with
            | cons _ h' => exact absurd (h'.subset (by simp)) hnm_flat
            | cons_cons _ _ => omega
          · exact hno_mid y hy (by
              rw [hw]; exact h1.append (Sublist.cons_cons m (nil_sublist suf)))
          · exact absurd (h1.subset (by simp)) hnm_pre
        · intro x hkx hxm hxk
          have hnk_suf' : k ∉ m :: flatBlks L' := fun h =>
            (nodup_append.1 hnd_w').2.2 k hk_pre k h rfl
          rcases sub2_append_cons_iff.1 hxk with
            h | ⟨_, rfl⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | h
          · exact hno_before x hkx hxm (by rw [hw]; exact h.trans (sublist_append_left pre _))
          · omega
          · exact absurd (mem_cons_of_mem m h2) hnk_suf'
          · exact absurd (mem_cons_of_mem m h2) hnk_suf'
          · exact absurd (mem_cons_of_mem m (h.subset (by simp))) hnk_suf'
      · -- m > M!
        have hm_gt : M < m := by omega
        -- Either M ∈ pre (so k ∈ pre too!) or k, M ∈ suf (in the same true block U of L!)
        have hM_mem : M ∈ pre ++ m :: suf := by rw [← hw]; exact hkM_sub.subset (by simp)
        rcases mem_append.1 hM_mem with hM_pre | hM_msuf
        · -- M ∈ pre, so [k, M] <+ pre (since M ∉ m :: suf)!
          have hkM_pre : [k, M] <+ pre := by
            have h1 : [k, M] <+ pre ++ m :: suf := hw ▸ hkM_sub
            have hM_nsuf : M ∉ m :: suf := fun h => (nodup_append.1 hnd_w).2.2 M hM_pre M h rfl
            rcases sub2_append_cons_iff.1 h1 with
              h | ⟨_, rfl⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | h
            · exact h
            · omega
            · exact absurd (mem_cons_of_mem m h2) hM_nsuf
            · exact absurd (mem_cons_of_mem m h2) hM_nsuf
            · exact absurd (mem_cons_of_mem m (h.subset (by simp))) hM_nsuf
          have hk_pre : k ∈ pre := hkM_pre.subset (by simp)
          have hM_nsuf' : M ∉ m :: flatBlks L' := fun h => (nodup_append.1 hnd_w').2.2 M hM_pre M h rfl
          have hk_nsuf' : k ∉ m :: flatBlks L' := fun h => (nodup_append.1 hnd_w').2.2 k hk_pre k h rfl
          rw [hw'_eq]
          refine ⟨hkM_pre.trans (sublist_append_left pre _), ?_, ?_⟩
          · intro y hy hsub3
            rw [sublist_append_iff] at hsub3
            obtain ⟨l1, l2, heq, h1, h2⟩ := hsub3
            rcases split3_eq heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact absurd (h2.subset (by simp)) hM_nsuf'
            · exact absurd (h2.subset (by simp)) hM_nsuf'
            · exact absurd (singleton_sublist.1 h2) hM_nsuf'
            · exact hno_mid y hy (by rw [hw]; exact h1.trans (sublist_append_left pre _))
          · intro x hkx hxM hxk
            rcases sub2_append_cons_iff.1 hxk with
              h | ⟨_, rfl⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | h
            · exact hno_before x hkx hxM (by rw [hw]; exact h.trans (sublist_append_left pre _))
            · omega
            · exact absurd (mem_cons_of_mem m h2) hk_nsuf'
            · exact absurd (mem_cons_of_mem m h2) hk_nsuf'
            · exact absurd (mem_cons_of_mem m (h.subset (by simp))) hk_nsuf'
        · -- M ∈ suf! Could k ∈ pre? No, then [k, m, M] <+ w, contradicting hno_mid!
          rcases mem_cons.1 hM_msuf with rfl | hM_suf
          · omega
          have hk_suf : k ∈ suf := by
            have hk_mem : k ∈ pre ++ m :: suf := by rw [← hw]; exact hkM_sub.subset (by simp)
            rcases mem_append.1 hk_mem with hk_pre | hk_msuf
            · exfalso
              exact hno_mid m hm_gt (by
                rw [hw]
                exact (singleton_sublist.2 hk_pre).append (Sublist.cons_cons m (singleton_sublist.2 hM_suf)))
            · rcases mem_cons.1 hk_msuf with rfl | hk_s
              · omega
              · exact hk_s
          have hk_npre : k ∉ pre := fun h => (nodup_append.1 hnd_w).2.2 k h k (mem_cons_of_mem m hk_suf) rfl
          have hkM_suf : [k, M] <+ flatBlks L := by
            rw [hf]
            have h1 : [k, M] <+ pre ++ m :: suf := hw ▸ hkM_sub
            rcases sub2_append_cons_iff.1 h1 with
              h | ⟨h1', _⟩ | ⟨h1', _⟩ | ⟨rfl, _⟩ | h
            · exact absurd (h.subset (by simp)) hk_npre
            · exact absurd h1' hk_npre
            · exact absurd h1' hk_npre
            · omega
            · exact h
          obtain ⟨U, hU_L, hkM_U⟩ := same_true_blk_of_no_ge_between hv ha (by omega) hm_gt hkM_suf
            (fun z hz h3 => hno_mid z (by omega) (by
              rw [hw, ← hf]; exact (h3.cons m).trans (sublist_append_right pre _)))
          have hU_L' : (true, U) ∈ L' := hperm_L.symm.subset hU_L
          have hkM_flat' : [k, M] <+ flatBlks L' := by
            obtain ⟨A, B, hL'eq⟩ := append_of_mem hU_L'
            rw [hL'eq]; simp only [flatBlks, map_append, map_cons, flatten_append, flatten_cons]
            exact (hkM_U.trans (sublist_append_left U _)).trans (sublist_append_right _ _)
          have hnd_flat' : (flatBlks L').Nodup := (nodup_cons.1 (nodup_append.1 hnd_w').2.1).2
          have hU_sub_w : U <+ w := by
            obtain ⟨A, B, hLeq⟩ := append_of_mem hU_L
            rw [hw, ← hf, hLeq]
            simp only [flatBlks, map_append, map_cons, flatten_append, flatten_cons]
            exact (((sublist_append_left U _).trans (sublist_append_right _ _)).cons m).trans
              (sublist_append_right pre _)
          have hU_k : k ∈ U := hkM_U.subset (by simp)
          have hU_M : M ∈ U := hkM_U.subset (by simp)
          have hc_L' : BlkComp (smallBlks L') := by
            have hsm_L : smallBlks L = smallBlksAt m w := by simp [smallBlksAt, hsp, L]
            rw [smallBlks_replaceSmall L ss hperm_ss.length_eq]
            exact blkComp_perm hperm_ss (by rwa [hsm_L])
          rw [hw'_eq]
          refine ⟨(hkM_flat'.cons m).trans (sublist_append_right pre _), ?_, ?_⟩
          · intro y hy hsub3
            -- [k, y, M] <+ pre ++ m  - - flatBlks L', k ∉ pre, k ≠ m → [k, y, M] <+ flatBlks L'
            have h3_flat : [k, y, M] <+ flatBlks L' := by
              rw [sublist_append_iff] at hsub3
              obtain ⟨l1, l2, heq, h1, h2⟩ := hsub3
              rcases split3_eq heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · cases h2 with
                | cons _ h' => exact h'
                | cons_cons _ _ => omega
              · exact absurd (singleton_sublist.1 h1) hk_npre
              · exact absurd (h1.subset (by simp)) hk_npre
              · exact absurd (h1.subset (by simp)) hk_npre
            -- Since k ∈ U, M ∈ U, and (flatBlks L').Nodup, [k, y, M] <+ U!
            obtain ⟨A, B, hL'eq⟩ := append_of_mem hU_L'
            rw [hL'eq] at h3_flat hnd_flat'
            have hfAB : flatBlks (A ++ (true, U) :: B) = flatBlks A ++ U ++ flatBlks B := by
              simp [flatBlks, append_assoc]
            rw [hfAB] at h3_flat hnd_flat'
            have hk_nA : k ∉ flatBlks A := fun h =>
              (nodup_append.1 (nodup_append.1 hnd_flat').1).2.2 k h k hU_k rfl
            have hM_nB : M ∉ flatBlks B := fun h =>
              (nodup_append.1 hnd_flat').2.2 M (mem_append_right _ hU_M) M h rfl
            have h3_U : [k, y, M] <+ U := by
              rw [append_assoc, sublist_append_iff] at h3_flat
              obtain ⟨l1, l2, heq, h1, h2⟩ := h3_flat
              rcases split3_eq heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rw [sublist_append_iff] at h2
                obtain ⟨r1, r2, heq2, hr1, hr2⟩ := h2
                rcases split3_eq heq2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact absurd (hr2.subset (by simp)) hM_nB
                · exact absurd (hr2.subset (by simp)) hM_nB
                · exact absurd (singleton_sublist.1 hr2) hM_nB
                · exact hr1
              · exact absurd (singleton_sublist.1 h1) hk_nA
              · exact absurd (h1.subset (by simp)) hk_nA
              · exact absurd (h1.subset (by simp)) hk_nA
            exact hno_mid y hy (h3_U.trans hU_sub_w)
          · intro x hkx hxM hxk
            rcases sub2_append_cons_iff.1 hxk with
              h | ⟨_, rfl⟩ | ⟨hx_pre, _⟩ | ⟨rfl, _⟩ | hxk_flat
            · exact absurd (h.subset (by simp)) hk_npre
            · omega
            · exact hno_before x hkx hxM (by
                rw [hw]; exact (singleton_sublist.2 hx_pre).append ((singleton_sublist.2 hk_suf).cons m))
            · omega
            · obtain ⟨pV, hpV_L', hx_pV⟩ := mem_flatBlks_iff.1 (hxk_flat.subset (mem_cons_self ..))
              have hpV_true : pV.1 = true := by
                have := (hv' pV hpV_L').2 x hx_pV
                rw [decide_eq_true (by omega)] at this; exact this.symm
              rcases pV with ⟨vb, V⟩
              subst hpV_true
              have hVU : V = U := blk_mem_unique_of_between hc_L' hU_L' hpV_L'
                hU_k hU_M hx_pV hkx (le_of_lt hxM)
              rw [hVU] at hx_pV
              obtain ⟨A, B, hL'eq⟩ := append_of_mem hU_L'
              rw [hL'eq] at hxk_flat hnd_flat'
              have hfAB : flatBlks (A ++ (true, U) :: B) = flatBlks A ++ U ++ flatBlks B := by
                simp [flatBlks, append_assoc]
              rw [hfAB] at hxk_flat hnd_flat'
              have hx_nA : x ∉ flatBlks A := fun h =>
                (nodup_append.1 (nodup_append.1 hnd_flat').1).2.2 x h x hx_pV rfl
              have hk_nB : k ∉ flatBlks B := fun h =>
                (nodup_append.1 hnd_flat').2.2 k (mem_append_right _ hU_k) k h rfl
              have hxk_U : [x, k] <+ U := by
                rw [append_assoc, sublist_append_iff] at hxk_flat
                obtain ⟨l1, l2, heq, h1, h2⟩ := hxk_flat
                rcases split2_eq heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · rw [sublist_append_iff] at h2
                  obtain ⟨r1, r2, heq2, hr1, hr2⟩ := h2
                  rcases split2_eq heq2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact absurd (hr2.subset (by simp)) hk_nB
                  · exact absurd (singleton_sublist.1 hr2) hk_nB
                  · exact hr1
                · exact absurd (singleton_sublist.1 h1) hx_nA
                · exact absurd (h1.subset (by simp)) hx_nA
              exact hno_before x hkx hxM (hxk_U.trans hU_sub_w)

lemma P1_runRange {k M : ℕ} {asc : Bool} {n m : ℕ} {w : List ℕ}
    (hnd : w.Nodup) (hbd : ∀ x ∈ w, x ≤ n) (hcomp0 : ∀ j, BlkComp (smallBlksAt j w))
    (hkM : k < M) (hmn : m ≤ n) (hP : P1 k M w) :
    P1 k M (runRange asc n m w) := by
  obtain ⟨d, hd⟩ : ∃ d, m + d = n := ⟨n - m, by omega⟩
  induction d generalizing m with
  | zero =>
    have : m = n := by omega
    subst this; rw [runRange_self]; exact hP
  | succ d ih =>
    have hlt : m < n := by omega
    have hP_prev := ih (m := m + 1) (by omega) (by omega)
    rw [runRange_step_down asc hlt]
    have hnd_u := (runRange_perm asc n (m + 1) w).nodup_iff.2 hnd
    have hc_u := (runRange_inv (asc := asc) hnd hbd hcomp0 (m + 1) (by omega)).2 (m + 1) le_rfl
    exact P1_blockOp hnd_u hkM hc_u hP_prev

/-! #### Invariant Q (Branch 2: Q_high, Q_low, Q_rev) -/

def Q_high (k r M : ℕ) (w : List ℕ) : Prop :=
  [r, k] <+ w ∧
  (r = M ∨ ([r, M] <+ w ∧ ∀ y, M < y → ¬ ([r, y, M] <+ w))) ∧
  (∀ y, M < y → ¬ ([r, y, k] <+ w)) ∧
  (∀ x, k < x → x ≤ M → ¬ ([x, r] <+ w))

def Q_low (k r M : ℕ) (w : List ℕ) : Prop :=
  [r, k] <+ w ∧
  (r = M ∨ ([r, M] <+ w ∧ ∀ y, M < y → ¬ ([r, y, M] <+ w))) ∧
  (∀ x, k < x → x ≤ M → ¬ ([x, r] <+ w)) ∧
  (∀ j y, M < j → j < y → ¬ ([j, r, y, k] <+ w))

def Q_rev (k r M m : ℕ) (w : List ℕ) : Prop :=
  [r, k] <+ w ∧
  (r = M ∨ ([r, M] <+ w ∧ ∀ y, M < y → ¬ ([r, y, M] <+ w))) ∧
  (∀ x, k < x → x ≤ M → ¬ ([x, r] <+ w)) ∧
  (∀ j y, M < j → j ≤ m → j < y → ¬ ([j, r, y, k] <+ w))

lemma sub_inside_blk2 {L : List (Bool × List ℕ)} {U : List ℕ} {x y : ℕ}
    (hU : (true, U) ∈ L) (hndL : (flatBlks L).Nodup) (hx : x ∈ U) (hy : y ∈ U)
    (hsub : [x, y] <+ flatBlks L) : [x, y] <+ U := by
  obtain ⟨A, B, hLeq⟩ := append_of_mem hU
  rw [hLeq] at hsub hndL
  have hfAB : flatBlks (A ++ (true, U) :: B) = flatBlks A ++ U ++ flatBlks B := by
    simp [flatBlks, append_assoc]
  rw [hfAB] at hsub hndL
  have hx_nA : x ∉ flatBlks A := fun h =>
    (nodup_append.1 (nodup_append.1 hndL).1).2.2 x h x hx rfl
  have hy_nB : y ∉ flatBlks B := fun h =>
    (nodup_append.1 hndL).2.2 y (mem_append_right _ hy) y h rfl
  rw [append_assoc, sublist_append_iff] at hsub
  obtain ⟨l1, l2, heq, h1, h2⟩ := hsub
  rcases split2_eq heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [sublist_append_iff] at h2
    obtain ⟨r1, r2, heq2, hr1, hr2⟩ := h2
    rcases split2_eq heq2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd (hr2.subset (by simp)) hy_nB
    · exact absurd (singleton_sublist.1 hr2) hy_nB
    · exact hr1
  · exact absurd (singleton_sublist.1 h1) hx_nA
  · exact absurd (h1.subset (by simp)) hx_nA

lemma sub_inside_blk3 {L : List (Bool × List ℕ)} {U : List ℕ} {x y z : ℕ}
    (hU : (true, U) ∈ L) (hndL : (flatBlks L).Nodup) (hx : x ∈ U) (hz : z ∈ U)
    (hsub : [x, y, z] <+ flatBlks L) : [x, y, z] <+ U := by
  obtain ⟨A, B, hLeq⟩ := append_of_mem hU
  rw [hLeq] at hsub hndL
  have hfAB : flatBlks (A ++ (true, U) :: B) = flatBlks A ++ U ++ flatBlks B := by
    simp [flatBlks, append_assoc]
  rw [hfAB] at hsub hndL
  have hx_nA : x ∉ flatBlks A := fun h =>
    (nodup_append.1 (nodup_append.1 hndL).1).2.2 x h x hx rfl
  have hz_nB : z ∉ flatBlks B := fun h =>
    (nodup_append.1 hndL).2.2 z (mem_append_right _ hz) z h rfl
  rw [append_assoc, sublist_append_iff] at hsub
  obtain ⟨l1, l2, heq, h1, h2⟩ := hsub
  rcases split3_eq heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [sublist_append_iff] at h2
    obtain ⟨r1, r2, heq2, hr1, hr2⟩ := h2
    rcases split3_eq heq2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd (hr2.subset (by simp)) hz_nB
    · exact absurd (hr2.subset (by simp)) hz_nB
    · exact absurd (singleton_sublist.1 hr2) hz_nB
    · exact hr1
  · exact absurd (singleton_sublist.1 h1) hx_nA
  · exact absurd (h1.subset (by simp)) hx_nA
  · exact absurd (h1.subset (by simp)) hx_nA

lemma flatBlks_sub_of_mem_L {L : List (Bool × List ℕ)} {U : List ℕ} (hU : (true, U) ∈ L) :
    U <+ flatBlks L := by
  obtain ⟨A, B, rfl⟩ := append_of_mem hU
  simp only [flatBlks, map_append, map_cons, flatten_append, flatten_cons]
  exact (sublist_append_left U _).trans (sublist_append_right _ _)

lemma sortBlks_not_in_right_part {asc : Bool} {L1 L2 : List (Bool × List ℕ)} {B U : List ℕ}
    (hnd_sm : (smallBlks (L1 ++ (false, B) :: L2)).Nodup)
    (hc : BlkComp (smallBlks (L1 ++ (false, B) :: L2)))
    (hne : ∀ X ∈ smallBlks (L1 ++ (false, B) :: L2), X ≠ [])
    (hU : U ∈ smallBlks L1)
    (hrel : ∀ V ∈ smallBlks L2, BlkOrd asc U V) :
    U ∉ (sortBlks asc (smallBlks (L1 ++ (false, B) :: L2))).drop (smallBlks L1).length := by
  set S := smallBlks (L1 ++ (false, B) :: L2)
  set S' := sortBlks asc S
  have hS_eq : S = smallBlks L1 ++ smallBlks L2 := by simp [S, smallBlks]
  have hperm : S'.Perm S := sortBlks_perm asc S
  have hpw : S'.Pairwise (BlkOrd asc) := sortBlks_pairwise_blkOrd hc hne
  have hnd' : S'.Nodup := hperm.nodup_iff.2 hnd_sm
  have hU_S' : U ∈ S' := hperm.symm.subset (by rw [hS_eq]; exact mem_append_left _ hU)
  obtain ⟨preS, sufS, hS'_eq⟩ := append_of_mem hU_S'
  have hsub_suf : ∀ V ∈ smallBlks L2, V ∈ sufS := by
    intro V hV
    have hV_S' : V ∈ S' := hperm.symm.subset (by rw [hS_eq]; exact mem_append_right _ hV)
    rw [hS'_eq] at hV_S' hpw
    rcases mem_append.1 hV_S' with hV_pre | hV_tail
    · exfalso
      have hord_VU : BlkOrd asc V U :=
        (pairwise_append.1 hpw).2.2 V hV_pre U (mem_cons_self ..)
      have hord_UV : BlkOrd asc U V := hrel V hV
      exact blkOrd_asym (hne U (by rw [hS_eq]; exact mem_append_left _ hU))
        (hne V (by rw [hS_eq]; exact mem_append_right _ hV)) hord_UV hord_VU
    · rcases mem_cons.1 hV_tail with rfl | hV_suf
      · exfalso
        exact blkOrd_asym (hne V (by rw [hS_eq]; exact mem_append_left _ hU))
          (hne V (by rw [hS_eq]; exact mem_append_left _ hU)) (hrel V hV) (hrel V hV)
      · exact hV_suf
  have hnd_L2 : (smallBlks L2).Nodup := (nodup_append.1 (hS_eq ▸ hnd_sm)).2.1
  have hlen_le : (smallBlks L2).length ≤ sufS.length := by
    have h1 : (smallBlks L2).toFinset ⊆ sufS.toFinset := by
      intro V hV; simp only [mem_toFinset] at hV ⊢; exact hsub_suf V hV
    have h2 := Finset.card_le_card h1
    rw [toFinset_card_of_nodup hnd_L2] at h2
    exact le_trans h2 (toFinset_card_le sufS)
  have hlen_tot : preS.length + 1 + sufS.length = (smallBlks L1).length + (smallBlks L2).length := by
    have h1 := hperm.length_eq
    rw [hS'_eq, hS_eq] at h1
    simp only [length_append, length_cons] at h1
    omega
  have hpre_lt : preS.length < (smallBlks L1).length := by omega
  intro hU_drop
  have hdrop_eq : S'.drop (smallBlks L1).length = sufS.drop ((smallBlks L1).length - preS.length - 1) := by
    rw [hS'_eq, drop_append, drop_eq_nil_of_le (le_of_lt hpre_lt), nil_append]
    have hpos : ∃ d, (smallBlks L1).length - preS.length = d + 1 := ⟨(smallBlks L1).length - preS.length - 1, by omega⟩
    obtain ⟨d, hd⟩ := hpos
    rw [hd, drop_succ_cons]; simp
  rw [hdrop_eq] at hU_drop
  have hU_suf : U ∈ sufS := drop_subset _ _ hU_drop
  rw [hS'_eq] at hnd'
  exact (nodup_cons.1 (nodup_append.1 hnd').2.1).1 hU_suf

lemma replaceSmall_append_split {L1 L2 : List (Bool × List ℕ)} {ss : List (List ℕ)}
    (hlen : ss.length = (smallBlks (L1 ++ L2)).length) :
    replaceSmall (L1 ++ L2) ss =
      replaceSmall L1 (ss.take (smallBlks L1).length) ++
      replaceSmall L2 (ss.drop (smallBlks L1).length) := by
  induction L1 generalizing ss with
  | nil => simp [smallBlks, replaceSmall]
  | cons p rest ih =>
    rcases p with ⟨pb, pblk⟩
    cases pb
    · have hlen' : ss.length = (smallBlks (rest ++ L2)).length := by simpa [smallBlks] using hlen
      simpa [smallBlks, replaceSmall] using ih hlen'
    · cases ss with
      | nil => simp [smallBlks] at hlen
      | cons s ts =>
        have hlen' : ts.length = (smallBlks (rest ++ L2)).length := by simpa [smallBlks] using hlen
        simpa [smallBlks, replaceSmall] using ih hlen'

lemma Q_high_blockOp {k r M m : ℕ} {asc : Bool} {w : List ℕ}
    (hnd : w.Nodup) (hkr : k < r) (hrM : r ≤ M) (hMm : M < m)
    (hc : BlkComp (smallBlksAt m w)) (hQ : Q_high k r M w) :
    Q_high k r M (blockOp m asc w) := by
  obtain ⟨hrk_sub, hrM_prop, hno_ry_k, hno_x_r⟩ := hQ
  have hnd' : (blockOp m asc w).Nodup := (blockOp_perm m asc w).nodup_iff.2 hnd
  cases hsp : splitAtVal m w with
  | none =>
    have : blockOp m asc w = w := by simp [blockOp, hsp]
    rw [this]; exact ⟨hrk_sub, hrM_prop, hno_ry_k, hno_x_r⟩
  | some ps =>
    rcases ps with ⟨pre, suf⟩
    obtain ⟨hw, hnm_pre⟩ := splitAtVal_some.1 hsp
    set L := splitBlocks m suf
    set ss := sortBlks asc (smallBlks L)
    set L' := replaceSmall L ss
    obtain ⟨hv, ha, hf⟩ := splitBlocks_spec m suf
    have hperm_ss : ss.Perm (smallBlks L) := sortBlks_perm asc _
    have hperm_L : L'.Perm L := replaceSmall_perm hperm_ss
    have hv' := validBlks_replaceSmall hv hperm_ss
    have hw'_eq : blockOp m asc w = pre ++ m :: flatBlks L' := by simp [blockOp, hsp, L, ss, L']
    have hnd_w : (pre ++ m :: suf).Nodup := hw ▸ hnd
    have hnd_w' : (pre ++ m :: flatBlks L').Nodup := hw'_eq ▸ hnd'
    have hnd_flat' : (flatBlks L').Nodup := (nodup_cons.1 (nodup_append.1 hnd_w').2.1).2
    have hk_mem : k ∈ pre ++ m :: suf := by rw [← hw]; exact hrk_sub.subset (by simp)
    rcases mem_append.1 hk_mem with hk_pre | hk_msuf
    · have hk_nsuf : k ∉ m :: suf := fun h => (nodup_append.1 hnd_w).2.2 k hk_pre k h rfl
      have hk_nsuf' : k ∉ m :: flatBlks L' := fun h => (nodup_append.1 hnd_w').2.2 k hk_pre k h rfl
      have hrk_pre : [r, k] <+ pre := by
        rcases sub2_append_cons_iff.1 (hw ▸ hrk_sub) with h | ⟨_, rfl⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | h
        · exact h
        · omega
        · exact absurd (mem_cons_of_mem m h2) hk_nsuf
        · exact absurd (mem_cons_of_mem m h2) hk_nsuf
        · exact absurd (mem_cons_of_mem m (h.subset (by simp))) hk_nsuf
      have hr_pre : r ∈ pre := hrk_pre.subset (by simp)
      have hr_nsuf' : r ∉ m :: flatBlks L' := fun h => (nodup_append.1 hnd_w').2.2 r hr_pre r h rfl
      rw [hw'_eq]
      refine ⟨hrk_pre.trans (sublist_append_left pre _), ?_, ?_, ?_⟩
      · rcases hrM_prop with rfl | ⟨hrM_sub, hno_ryM⟩
        · exact Or.inl rfl
        · right
          have hM_pre : M ∈ pre := by
            have hM_mem : M ∈ pre ++ m :: suf := by rw [← hw]; exact hrM_sub.subset (by simp)
            rcases mem_append.1 hM_mem with h | h
            · exact h
            · rcases mem_cons.1 h with rfl | hM_s
              · omega
              · exfalso; exact hno_ryM m hMm (by
                  rw [hw]; exact (singleton_sublist.2 hr_pre).append (Sublist.cons_cons m (singleton_sublist.2 hM_s)))
          have hM_nsuf : M ∉ m :: suf := fun h => (nodup_append.1 hnd_w).2.2 M hM_pre M h rfl
          have hM_nsuf' : M ∉ m :: flatBlks L' := fun h => (nodup_append.1 hnd_w').2.2 M hM_pre M h rfl
          have hrM_pre : [r, M] <+ pre := by
            rcases sub2_append_cons_iff.1 (hw ▸ hrM_sub) with h | ⟨_, rfl⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | h
            · exact h
            · omega
            · exact absurd (mem_cons_of_mem m h2) hM_nsuf
            · exact absurd (mem_cons_of_mem m h2) hM_nsuf
            · exact absurd (mem_cons_of_mem m (h.subset (by simp))) hM_nsuf
          refine ⟨hrM_pre.trans (sublist_append_left pre _), fun y hy hsub3 => ?_⟩
          rw [sublist_append_iff] at hsub3
          obtain ⟨l1, l2, heq, h1, h2⟩ := hsub3
          rcases split3_eq heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact absurd (h2.subset (by simp)) hM_nsuf'
          · exact absurd (h2.subset (by simp)) hM_nsuf'
          · exact absurd (singleton_sublist.1 h2) hM_nsuf'
          · exact hno_ryM y hy (by rw [hw]; exact h1.trans (sublist_append_left pre _))
      · intro y hy hsub3
        rw [sublist_append_iff] at hsub3
        obtain ⟨l1, l2, heq, h1, h2⟩ := hsub3
        rcases split3_eq heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd (h2.subset (by simp)) hk_nsuf'
        · exact absurd (h2.subset (by simp)) hk_nsuf'
        · exact absurd (singleton_sublist.1 h2) hk_nsuf'
        · exact hno_ry_k y hy (by rw [hw]; exact h1.trans (sublist_append_left pre _))
      · intro x hkx hxM hxr
        rcases sub2_append_cons_iff.1 hxr with h | ⟨_, rfl⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | h
        · exact hno_x_r x hkx hxM (by rw [hw]; exact h.trans (sublist_append_left pre _))
        · omega
        · exact absurd (mem_cons_of_mem m h2) hr_nsuf'
        · exact absurd (mem_cons_of_mem m h2) hr_nsuf'
        · exact absurd (mem_cons_of_mem m (h.subset (by simp))) hr_nsuf'
    · rcases mem_cons.1 hk_msuf with rfl | hk_suf
      · omega
      have hr_suf : r ∈ suf := by
        have hr_mem : r ∈ pre ++ m :: suf := by rw [← hw]; exact hrk_sub.subset (by simp)
        rcases mem_append.1 hr_mem with hr_pre | hr_msuf
        · exfalso; exact hno_ry_k m hMm (by
            rw [hw]; exact (singleton_sublist.2 hr_pre).append (Sublist.cons_cons m (singleton_sublist.2 hk_suf)))
        · rcases mem_cons.1 hr_msuf with rfl | hr_s
          · omega
          · exact hr_s
      have hr_npre : r ∉ pre := fun h => (nodup_append.1 hnd_w).2.2 r h r (mem_cons_of_mem m hr_suf) rfl
      have hrk_flat : [r, k] <+ flatBlks L := by
        rw [hf]
        rcases sub2_append_cons_iff.1 (hw ▸ hrk_sub) with h | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨rfl, _⟩ | h
        · exact absurd (h.subset (by simp)) hr_npre
        · exact absurd h1 hr_npre
        · exact absurd h1 hr_npre
        · omega
        · exact h
      obtain ⟨U, hU_L, hrk_U⟩ := same_true_blk_of_no_ge_between hv ha (by omega) (by omega) hrk_flat
        (fun z hz h3 => hno_ry_k z (by omega) (by
          rw [hw, ← hf]; exact (h3.cons m).trans (sublist_append_right pre _)))
      have hU_r : r ∈ U := hrk_U.subset (by simp)
      have hU_k : k ∈ U := hrk_U.subset (by simp)
      have hU_L' : (true, U) ∈ L' := hperm_L.symm.subset hU_L
      have hU_sub_w : U <+ w := by
        rw [hw, ← hf]; exact ((flatBlks_sub_of_mem_L hU_L).cons m).trans (sublist_append_right pre _)
      have hU_sub_w' : U <+ pre ++ m :: flatBlks L' :=
        ((flatBlks_sub_of_mem_L hU_L').cons m).trans (sublist_append_right pre _)
      have hU_M_prop : M ∈ U ∧ (r = M ∨ ([r, M] <+ U ∧ ∀ y, M < y → ¬ ([r, y, M] <+ w))) := by
        rcases hrM_prop with rfl | ⟨hrM_sub, hno_ryM⟩
        · exact ⟨hU_r, Or.inl rfl⟩
        · have hrM_flat : [r, M] <+ flatBlks L := by
            rw [hf]
            rcases sub2_append_cons_iff.1 (hw ▸ hrM_sub) with h | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨rfl, _⟩ | h
            · exact absurd (h.subset (by simp)) hr_npre
            · exact absurd h1 hr_npre
            · exact absurd h1 hr_npre
            · omega
            · exact h
          obtain ⟨U2, hU2_L, hrM_U2⟩ := same_true_blk_of_no_ge_between hv ha (by omega) hMm hrM_flat
            (fun z hz h3 => hno_ryM z (by omega) (by
              rw [hw, ← hf]; exact (h3.cons m).trans (sublist_append_right pre _)))
          have hU2_eq : U2 = U := by
            by_contra hne
            have hnd_f : (flatBlks L).Nodup := by rw [hf]; exact (nodup_cons.1 (nodup_append.1 hnd_w).2.1).2
            obtain ⟨A, B, hLeq⟩ := append_of_mem hU_L
            dsimp only [L] at hnd_f
            rw [hLeq] at hU2_L hnd_f
            have hU2_in : (true, U2) ∈ A ∨ (true, U2) ∈ B := by
              rcases mem_append.1 hU2_L with h | h
              · exact Or.inl h
              · rcases mem_cons.1 h with h' | h'
                · simp at h'; exact absurd h' hne
                · exact Or.inr h'
            have hfAB : flatBlks (A ++ (true, U) :: B) = flatBlks A ++ U ++ flatBlks B := by
              simp [flatBlks, append_assoc]
            rw [hfAB] at hnd_f
            rcases hU2_in with hA | hB
            · exact (nodup_append.1 (nodup_append.1 hnd_f).1).2.2 r
                (mem_flatBlks_iff.2 ⟨(true, U2), hA, hrM_U2.subset (by simp)⟩) r hU_r rfl
            · exact (nodup_append.1 hnd_f).2.2 r (mem_append_right _ hU_r) r
                (mem_flatBlks_iff.2 ⟨(true, U2), hB, hrM_U2.subset (by simp)⟩) rfl
          subst hU2_eq
          exact ⟨hrM_U2.subset (by simp), Or.inr ⟨hrM_U2, hno_ryM⟩⟩
      have hU_M : M ∈ U := hU_M_prop.1
      have hc_L' : BlkComp (smallBlks L') := by
        have hsm_L : smallBlks L = smallBlksAt m w := by simp [smallBlksAt, hsp, L]
        rw [smallBlks_replaceSmall L ss hperm_ss.length_eq]
        exact blkComp_perm hperm_ss (by rwa [hsm_L])
      rw [hw'_eq]
      refine ⟨hrk_U.trans hU_sub_w', ?_, ?_, ?_⟩
      · rcases hU_M_prop.2 with rfl | ⟨hrM_U, hno_ryM⟩
        · exact Or.inl rfl
        · right
          refine ⟨hrM_U.trans hU_sub_w', fun y hy hsub3 => ?_⟩
          have h3_flat : [r, y, M] <+ flatBlks L' := by
            rw [sublist_append_iff] at hsub3
            obtain ⟨l1, l2, heq, h1, h2⟩ := hsub3
            rcases split3_eq heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · cases h2 with | cons _ h' => exact h' | cons_cons _ _ => omega
            · exact absurd (singleton_sublist.1 h1) hr_npre
            · exact absurd (h1.subset (by simp)) hr_npre
            · exact absurd (h1.subset (by simp)) hr_npre
          have h3_U := sub_inside_blk3 hU_L' hnd_flat' hU_r hU_M h3_flat
          exact hno_ryM y hy (h3_U.trans hU_sub_w)
      · intro y hy hsub3
        have h3_flat : [r, y, k] <+ flatBlks L' := by
          rw [sublist_append_iff] at hsub3
          obtain ⟨l1, l2, heq, h1, h2⟩ := hsub3
          rcases split3_eq heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · cases h2 with | cons _ h' => exact h' | cons_cons _ _ => omega
          · exact absurd (singleton_sublist.1 h1) hr_npre
          · exact absurd (h1.subset (by simp)) hr_npre
          · exact absurd (h1.subset (by simp)) hr_npre
        exact hno_ry_k y hy ((sub_inside_blk3 hU_L' hnd_flat' hU_r hU_k h3_flat).trans hU_sub_w)
      · intro x hkx hxM hxr
        rcases sub2_append_cons_iff.1 hxr with h | ⟨_, rfl⟩ | ⟨hx_pre, _⟩ | ⟨rfl, _⟩ | hxr_flat
        · exact absurd (h.subset (by simp)) hr_npre
        · omega
        · exact hno_x_r x hkx hxM (by
            rw [hw]; exact (singleton_sublist.2 hx_pre).append ((singleton_sublist.2 hr_suf).cons m))
        · omega
        · obtain ⟨pV, hpV_L', hx_pV⟩ := mem_flatBlks_iff.1 (hxr_flat.subset (mem_cons_self ..))
          have hpV_true : pV.1 = true := by
            have := (hv' pV hpV_L').2 x hx_pV
            rw [decide_eq_true (by omega)] at this; exact this.symm
          rcases pV with ⟨vb, V⟩
          subst hpV_true
          have hVU : V = U := blk_mem_unique_of_between hc_L' hU_L' hpV_L' hU_k hU_M hx_pV hkx hxM
          subst hVU
          exact hno_x_r x hkx hxM ((sub_inside_blk2 hU_L' hnd_flat' hx_pV hU_r hxr_flat).trans hU_sub_w)

lemma Q_low_blockOp {k r M m : ℕ} {asc : Bool} {w : List ℕ}
    (hnd : w.Nodup) (hkr : k < r) (hrM : r ≤ M) (hmM : m ≤ M)
    (hc : BlkComp (smallBlksAt m w)) (hno_gt : ∀ j, M < j → NoPatAt asc j w)
    (hQ : Q_low k r M w) :
    Q_low k r M (blockOp m asc w) := by
  obtain ⟨hrk_sub, hrM_prop, hno_x_r, hno_jryk⟩ := hQ
  have hnd' : (blockOp m asc w).Nodup := (blockOp_perm m asc w).nodup_iff.2 hnd
  by_cases hmk : m ≤ k
  · refine ⟨(sublist_ge_blockOp_iff (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> omega)).2 hrk_sub,
      ?_,
      fun x hkx hxM h => hno_x_r x hkx hxM ((sublist_ge_blockOp_iff
        (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> omega)).1 h),
      fun j y hMj hjy h => hno_jryk j y hMj hjy ((sublist_ge_blockOp_iff
        (by intro z hz; simp at hz; rcases hz with rfl | rfl | rfl | rfl <;> omega)).1 h)⟩
    rcases hrM_prop with rfl | ⟨h1, h2⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨(sublist_ge_blockOp_iff (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> omega)).2 h1,
        fun y hy h => h2 y hy ((sublist_ge_blockOp_iff
          (by intro z hz; simp at hz; rcases hz with rfl | rfl | rfl <;> omega)).1 h)⟩
  cases hsp : splitAtVal m w with
  | none =>
    have : blockOp m asc w = w := by simp [blockOp, hsp]
    rw [this]; exact ⟨hrk_sub, hrM_prop, hno_x_r, hno_jryk⟩
  | some ps =>
    rcases ps with ⟨pre, suf⟩
    obtain ⟨hw, hnm_pre⟩ := splitAtVal_some.1 hsp
    set L := splitBlocks m suf
    set ss := sortBlks asc (smallBlks L)
    set L' := replaceSmall L ss
    obtain ⟨hv, ha, hf⟩ := splitBlocks_spec m suf
    have hperm_ss : ss.Perm (smallBlks L) := sortBlks_perm asc _
    have hperm_L : L'.Perm L := replaceSmall_perm hperm_ss
    have hv' := validBlks_replaceSmall hv hperm_ss
    have hw'_eq : blockOp m asc w = pre ++ m :: flatBlks L' := by simp [blockOp, hsp, L, ss, L']
    have hnd_w : (pre ++ m :: suf).Nodup := hw ▸ hnd
    have hnd_w' : (pre ++ m :: flatBlks L').Nodup := hw'_eq ▸ hnd'
    have hflat_perm : (flatBlks L').Perm suf := by rw [← hf]; exact flatBlks_replaceSmall_perm hperm_ss
    have hr_not_suf : r ∉ suf := fun hr_s =>
      hno_x_r m (by omega) hmM (by
        rw [hw]; exact (Sublist.cons_cons m (singleton_sublist.2 hr_s)).trans (sublist_append_right pre _))
    have hr_pre_or_eq : r ∈ pre ∨ r = m := by
      have hr_mem : r ∈ pre ++ m :: suf := by rw [← hw]; exact hrk_sub.subset (by simp)
      rcases mem_append.1 hr_mem with h | h
      · exact Or.inl h
      · rcases mem_cons.1 h with rfl | hr_s
        · exact Or.inr rfl
        · exact absurd hr_s hr_not_suf
    have hrk_w' : [r, k] <+ blockOp m asc w := by
      rw [hw'_eq]
      rcases sub2_append_cons_iff.1 (hw ▸ hrk_sub) with h | ⟨_, rfl⟩ | ⟨hrp, hks⟩ | ⟨rfl, hks⟩ | h
      · exact h.trans (sublist_append_left pre _)
      · omega
      · exact (singleton_sublist.2 hrp).append ((singleton_sublist.2 (hflat_perm.symm.subset hks)).cons m)
      · exact (Sublist.cons_cons r (singleton_sublist.2 (hflat_perm.symm.subset hks))).trans
          (sublist_append_right pre _)
      · exact absurd (h.subset (by simp)) hr_not_suf
    have hrM_w' : r = M ∨ ([r, M] <+ blockOp m asc w ∧ ∀ y, M < y → ¬ ([r, y, M] <+ blockOp m asc w)) := by
      rcases hrM_prop with rfl | ⟨hrM_sub, hno_ryM⟩
      · exact Or.inl rfl
      · right
        rcases hr_pre_or_eq with hr_pre | hrm
        · have hr_nsuf : r ∉ m :: suf := fun h => (nodup_append.1 hnd_w).2.2 r hr_pre r h rfl
          have hr_nsuf' : r ∉ m :: flatBlks L' := fun h => (nodup_append.1 hnd_w').2.2 r hr_pre r h rfl
          refine ⟨?_, ?_⟩
          · rw [hw'_eq]
            rcases sub2_append_cons_iff.1 (hw ▸ hrM_sub) with h | ⟨hrp, rfl⟩ | ⟨hrp, hMs⟩ | ⟨rfl, _⟩ | h
            · exact h.trans (sublist_append_left pre _)
            · exact (singleton_sublist.2 hrp).append (Sublist.cons_cons M (nil_sublist _))
            · exact (singleton_sublist.2 hrp).append ((singleton_sublist.2 (hflat_perm.symm.subset hMs)).cons m)
            · exact absurd (mem_cons_self ..) hr_nsuf
            · exact absurd (h.subset (by simp)) hr_not_suf
          · intro y hy hsub3
            rw [hw'_eq, sublist_append_iff] at hsub3
            obtain ⟨l1, l2, heq, h1, h2⟩ := hsub3
            rcases split3_eq heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact absurd (h2.subset (by simp)) hr_nsuf'
            · have hyM : [y, M] <+ m :: suf := by
                cases h2 with
                | cons _ h' =>
                  have hsub := sublist_ge_replaceSmall hv hperm_ss
                    (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> omega) h'
                  rw [hf] at hsub
                  exact hsub.cons m
                | cons_cons _ _ => omega
              exact hno_ryM y hy (by rw [hw]; exact (singleton_sublist.2 hr_pre).append hyM)
            · have hM_msuf : M ∈ m :: suf := by
                rcases mem_cons.1 (singleton_sublist.1 h2) with rfl | h'
                · exact mem_cons_self ..
                · exact mem_cons_of_mem m (hflat_perm.subset h')
              exact hno_ryM y hy (by rw [hw]; exact h1.append (singleton_sublist.2 hM_msuf))
            · exact hno_ryM y hy (by rw [hw]; exact h1.trans (sublist_append_left pre _))
        · exact ⟨(sublist_ge_blockOp_iff (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> omega)).2 hrM_sub,
            fun y hy h => hno_ryM y hy ((sublist_ge_blockOp_iff
              (by intro z hz; simp at hz; rcases hz with rfl | rfl | rfl <;> omega)).1 h)⟩
    have hno_xr_w' : ∀ x, k < x → x ≤ M → ¬ ([x, r] <+ blockOp m asc w) := by
      intro x hkx hxM hxr
      rw [hw'_eq] at hxr
      rcases hr_pre_or_eq with hr_pre | hrm
      · have hr_nsuf' : r ∉ m :: flatBlks L' := fun h => (nodup_append.1 hnd_w').2.2 r hr_pre r h rfl
        rcases sub2_append_cons_iff.1 hxr with h | ⟨_, rfl⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | h
        · exact hno_x_r x hkx hxM (by rw [hw]; exact h.trans (sublist_append_left pre _))
        · exact absurd (mem_cons_self ..) hr_nsuf'
        · exact absurd (mem_cons_of_mem m h2) hr_nsuf'
        · exact absurd (mem_cons_of_mem m h2) hr_nsuf'
        · exact absurd (mem_cons_of_mem m (h.subset (by simp))) hr_nsuf'
      · have hnm_flat' : m ∉ flatBlks L' := (nodup_cons.1 (nodup_append.1 hnd_w').2.1).1
        rw [hrm] at hxr
        rcases sub2_append_cons_iff.1 hxr with h | ⟨hx_pre, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | h
        · exact absurd (h.subset (by simp)) hnm_pre
        · exact hno_x_r x hkx hxM (by rw [hw, hrm]; exact (singleton_sublist.2 hx_pre).append (Sublist.cons_cons m (nil_sublist _)))
        · exact absurd h2 hnm_flat'
        · exact absurd h2 hnm_flat'
        · exact absurd (h.subset (by simp)) hnm_flat'
    refine ⟨hrk_w', hrM_w', hno_xr_w', ?_⟩
    intro j y hMj hjy hsub4
    have hk_mem : k ∈ pre ++ m :: suf := by rw [← hw]; exact hrk_sub.subset (by simp)
    rcases mem_append.1 hk_mem with hk_pre | hk_msuf
    · have hk_nsuf' : k ∉ m :: flatBlks L' := fun h => (nodup_append.1 hnd_w').2.2 k hk_pre k h rfl
      rw [hw'_eq, sublist_append_iff] at hsub4
      obtain ⟨l1, l2, heq, h1, h2⟩ := hsub4
      cases l2 with
      | nil =>
        simp only [append_nil] at heq; subst heq
        exact hno_jryk j y hMj hjy (by rw [hw]; exact h1.trans (sublist_append_left pre _))
      | cons a l2' =>
        have hgl : (l1 ++ a :: l2').getLast? = some k := by rw [← heq]; rfl
        rw [getLast?_append_of_ne_nil l1 (cons_ne_nil a l2')] at hgl
        exact hk_nsuf' (h2.subset (getLast?_mem hgl))
    · rcases mem_cons.1 hk_msuf with rfl | hk_suf
      · omega
      have hjry_sub : [j, r, y] <+ pre ++ m :: flatBlks L' := by
        rw [← hw'_eq]; exact (Sublist.cons_cons j (Sublist.cons_cons r (Sublist.cons_cons y (nil_sublist [k])))).trans hsub4
      have hy_mem : y ∈ pre ++ m :: suf := by
        rw [← hw]; exact (blockOp_perm m asc w).subset (hsub4.subset (by simp))
      rcases mem_append.1 hy_mem with hy_pre | hy_msuf
      · have hy_nsuf' : y ∉ m :: flatBlks L' := fun h => (nodup_append.1 hnd_w').2.2 y hy_pre y h rfl
        have hjry_pre : [j, r, y] <+ pre := by
          rw [sublist_append_iff] at hjry_sub
          obtain ⟨l1, l2, heq, h1, h2⟩ := hjry_sub
          rcases split3_eq heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact absurd (h2.subset (by simp)) hy_nsuf'
          · exact absurd (h2.subset (by simp)) hy_nsuf'
          · exact absurd (singleton_sublist.1 h2) hy_nsuf'
          · exact h1
        exact hno_jryk j y hMj hjy (by
          rw [hw]; exact hjry_pre.append ((singleton_sublist.2 hk_suf).cons m))
      · rcases mem_cons.1 hy_msuf with rfl | hy_suf
        · omega
        have hjr_w : [j, r] <+ pre ++ [m] := by
          have hjr_sub : [j, r] <+ pre ++ m :: flatBlks L' := by
            rw [← hw'_eq]
            exact (Sublist.cons_cons j (Sublist.cons_cons r (nil_sublist [y, k]))).trans hsub4
          rcases hr_pre_or_eq with hr_pre | hrm
          · have hr_nsuf' : r ∉ m :: flatBlks L' := fun h => (nodup_append.1 hnd_w').2.2 r hr_pre r h rfl
            rcases sub2_append_cons_iff.1 hjr_sub with h | ⟨_, rfl⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | h
            · exact h.trans (sublist_append_left pre [m])
            · exact absurd (mem_cons_self ..) hr_nsuf'
            · exact absurd (mem_cons_of_mem m h2) hr_nsuf'
            · exact absurd (mem_cons_of_mem m h2) hr_nsuf'
            · exact absurd (mem_cons_of_mem m (h.subset (by simp))) hr_nsuf'
          · have hnm_flat' : m ∉ flatBlks L' := (nodup_cons.1 (nodup_append.1 hnd_w').2.1).1
            rw [hrm] at hjr_sub ⊢
            rcases sub2_append_cons_iff.1 hjr_sub with h | ⟨hj_pre, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | h
            · exact absurd (h.subset (by simp)) hnm_pre
            · exact (singleton_sublist.2 hj_pre).append (Sublist.refl [m])
            · exact absurd h2 hnm_flat'
            · exact absurd h2 hnm_flat'
            · exact absurd (h.subset (by simp)) hnm_flat'
        have hy_flat : y ∈ flatBlks L := by rwa [hf]
        obtain ⟨pB, hpB_L, hy_pB⟩ := mem_flatBlks_iff.1 hy_flat
        have hpB_false : pB.1 = false := by
          have := (hv pB hpB_L).2 y hy_pB
          rw [decide_eq_false (by omega)] at this; exact this.symm
        rcases pB with ⟨bb, B⟩
        subst hpB_false
        obtain ⟨L1, L2, hL_eq⟩ := append_of_mem hpB_L
        have hL'_split : L' = replaceSmall L1 (ss.take (smallBlks L1).length) ++
            (false, B) :: replaceSmall L2 (ss.drop (smallBlks L1).length) := by
          have h1 : L' = replaceSmall (L1 ++ (false, B) :: L2) ss := by simp [L', hL_eq]
          rw [h1, replaceSmall_append_split (by rw [← hL_eq]; exact hperm_ss.length_eq)]
          simp [replaceSmall]
        have hk_flat : k ∈ flatBlks L := by rwa [hf]
        rw [hL_eq] at hk_flat
        have hfL : flatBlks (L1 ++ (false, B) :: L2) = flatBlks L1 ++ B ++ flatBlks L2 := by
          simp [flatBlks, append_assoc]
        rw [hfL] at hk_flat
        have hk_L1 : k ∈ flatBlks L1 := by
          rcases mem_append.1 hk_flat with hk12 | hk2
          · rcases mem_append.1 hk12 with hk1 | hkB
            · exact hk1
            · have := (valid_mem_lt hv hpB_L hkB).2 rfl; omega
          · exfalso
            have hyk_suf : [y, k] <+ suf := by
              have hf' : suf = flatBlks L := hf.symm
              rw [hf', hL_eq, hfL, append_assoc]
              exact ((singleton_sublist.2 hy_pB).append (singleton_sublist.2 hk2)).trans
                (sublist_append_right _ _)
            exact hno_jryk j y hMj hjy (by
              rw [hw]
              have : pre ++ m :: suf = (pre ++ [m]) ++ suf := by simp [append_assoc]
              rw [this]; exact hjr_w.append hyk_suf)
        obtain ⟨pU, hpU_L1, hk_pU⟩ := mem_flatBlks_iff.1 hk_L1
        have hpU_L : pU ∈ L := by rw [hL_eq]; exact mem_append_left _ hpU_L1
        have hpU_true : pU.1 = true := by
          have := (hv pU hpU_L).2 k hk_pU
          rw [decide_eq_true (by omega)] at this; exact this.symm
        rcases pU with ⟨ub, U⟩
        subst hpU_true
        have hU_sm1 : U ∈ smallBlks L1 := by
          simp only [smallBlks, mem_map, mem_filter]; exact ⟨(true, U), ⟨hpU_L1, rfl⟩, rfl⟩
        have hU_rel_L2 : ∀ V ∈ smallBlks L2, BlkOrd asc U V := by
          intro V hV
          simp only [smallBlks, mem_map, mem_filter] at hV
          obtain ⟨pV, ⟨hpV_L2, hpV_true⟩, rfl⟩ := hV
          rcases pV with ⟨vb, V⟩
          subst hpV_true
          have hUV_sub : [U, V] <+ smallBlks L := by
            rw [hL_eq]; simp only [smallBlks, filter_append, filter_cons, Bool.false_eq_true, ↓reduceIte, map_append]
            have hV_sm2 : V ∈ smallBlks L2 := by
              simp only [smallBlks, mem_map, mem_filter]; exact ⟨(true, V), ⟨hpV_L2, rfl⟩, rfl⟩
            exact (singleton_sublist.2 hU_sm1).append (singleton_sublist.2 hV_sm2)
          have hsm_eq : smallBlks L = smallBlksAt m w := by simp [smallBlksAt, hsp, L]
          have hc_L : (smallBlks L).Pairwise (fun X Y => BlkLt X Y ∨ BlkLt Y X) := by rwa [hsm_eq]
          have hcomp_UV : BlkLt U V ∨ BlkLt V U :=
            pairwise_iff_forall_sublist.1 hc_L hUV_sub
          have hV_L : (true, V) ∈ L := by
            rw [hL_eq]; exact mem_append_right _ (mem_cons_of_mem _ hpV_L2)
          have hVne : V ≠ [] := (hv (true, V) hV_L).1
          obtain ⟨a, at', hVeq⟩ := exists_cons_of_ne_nil hVne
          have haV : a ∈ V := by simp [hVeq]
          have ham : a < m := (valid_mem_lt hv hV_L haV).1 rfl
          have hjkya : [j, k, y, a] <+ w := by
            have hj_pre : j ∈ pre ++ [m] := hjr_w.subset (by simp)
            have hkya_suf : [k, y, a] <+ suf := by
              have hf' : suf = flatBlks L := hf.symm
              rw [hf', hL_eq, hfL]
              have hk1 : [k] <+ flatBlks L1 := singleton_sublist.2 hk_L1
              have hyB : [y] <+ B := singleton_sublist.2 hy_pB
              have ha2 : [a] <+ flatBlks L2 := singleton_sublist.2 (mem_flatBlks_iff.2 ⟨(true, V), hpV_L2, haV⟩)
              exact (hk1.append hyB).append ha2
            rw [hw]
            have : pre ++ m :: suf = (pre ++ [m]) ++ suf := by simp [append_assoc]
            rw [this]
            exact (singleton_sublist.2 hj_pre).append hkya_suf
          have hno_j := hno_gt j hMj k y a hjkya (by omega) hjy (by omega)
          cases asc
          · simp only [Bool.false_eq_true, ↓reduceIte] at hno_j
            simp only [BlkOrd, Bool.false_eq_true, ↓reduceIte]
            rcases hcomp_UV with hlt | hgt
            · exact absurd (hlt k hk_pU a haV) hno_j
            · exact hgt
          · simp only [↓reduceIte] at hno_j
            simp only [BlkOrd, ↓reduceIte]
            rcases hcomp_UV with hlt | hgt
            · exact hlt
            · exact absurd (hgt a haV k hk_pU) hno_j
        have hnd_flatL : (flatBlks L).Nodup := by rw [hf]; exact (nodup_cons.1 (nodup_append.1 hnd_w).2.1).2
        have hnd_smL : (smallBlks L).Nodup := by
          have : ∀ (M : List (Bool × List ℕ)), (∀ p ∈ M, p.2 ≠ []) → (flatBlks M).Nodup → (smallBlks M).Nodup := by
            intro M
            induction M with
            | nil => intro _ _; simp [smallBlks]
            | cons p rest ih =>
              intro hneM hndM
              rcases p with ⟨pb, pblk⟩
              have hnd_app := nodup_append.1 (show (pblk ++ flatBlks rest).Nodup from hndM)
              have ih' := ih (fun q hq => hneM q (mem_cons_of_mem _ hq)) hnd_app.2.1
              cases pb
              · simpa [smallBlks] using ih'
              · simp only [smallBlks, filter_cons, ↓reduceIte, map_cons, nodup_cons]
                refine ⟨fun hmem => ?_, ih'⟩
                simp only [mem_map, mem_filter] at hmem
                obtain ⟨q, ⟨hq, _⟩, hqeq⟩ := hmem
                obtain ⟨x, xt, hx⟩ := exists_cons_of_ne_nil (hneM (true, pblk) (mem_cons_self ..))
                dsimp only at hx
                have hx1 : x ∈ pblk := by simp [hx]
                have hx2 : x ∈ flatBlks rest := mem_flatBlks_iff.2 ⟨q, hq, by rw [hqeq]; exact hx1⟩
                exact hnd_app.2.2 x hx1 x hx2 rfl
          exact this L (fun p hp => (hv p hp).1) hnd_flatL
        have hsm_eq : smallBlks L = smallBlksAt m w := by simp [smallBlksAt, hsp, L]
        have hne_sm : ∀ X ∈ smallBlks (L1 ++ (false, B) :: L2), X ≠ [] := fun X hX => by
          rw [← hL_eq] at hX
          simp only [smallBlks, mem_map, mem_filter] at hX
          obtain ⟨p, ⟨hp, _⟩, rfl⟩ := hX
          exact (hv p hp).1
        have hU_not_right := sortBlks_not_in_right_part (asc := asc) (L1 := L1) (L2 := L2) (B := B)
          (hL_eq ▸ hnd_smL) (hL_eq ▸ (hsm_eq ▸ hc)) hne_sm hU_sm1 hU_rel_L2
        have hyk_flat' : [y, k] <+ flatBlks L' := by
          have hy_npre : y ∉ pre := fun h => (nodup_append.1 hnd_w).2.2 y h y (mem_cons_of_mem m hy_suf) rfl
          have hyk_w' : [y, k] <+ pre ++ m :: flatBlks L' := by
            rw [← hw'_eq]
            exact ((sublist_cons_self r [y, k]).trans (sublist_cons_self j [r, y, k])).trans hsub4
          rcases sub2_append_cons_iff.1 hyk_w' with h | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨rfl, _⟩ | h
          · exact absurd (h.subset (by simp)) hy_npre
          · exact absurd h1 hy_npre
          · exact absurd h1 hy_npre
          · omega
          · exact h
        rw [hL'_split] at hyk_flat'
        have hfL' : flatBlks (replaceSmall L1 (ss.take (smallBlks L1).length) ++
            (false, B) :: replaceSmall L2 (ss.drop (smallBlks L1).length)) =
            flatBlks (replaceSmall L1 (ss.take (smallBlks L1).length)) ++ B ++
            flatBlks (replaceSmall L2 (ss.drop (smallBlks L1).length)) := by
          simp [flatBlks, append_assoc]
        rw [hfL'] at hyk_flat'
        have hnd_flat' : (flatBlks L').Nodup := (nodup_cons.1 (nodup_append.1 hnd_w').2.1).2
        rw [hL'_split, hfL'] at hnd_flat'
        have hy_nL1' : y ∉ flatBlks (replaceSmall L1 (ss.take (smallBlks L1).length)) := fun h =>
          (nodup_append.1 (nodup_append.1 hnd_flat').1).2.2 y h y hy_pB rfl
        have hk_L2' : k ∈ flatBlks (replaceSmall L2 (ss.drop (smallBlks L1).length)) := by
          rw [append_assoc, sublist_append_iff] at hyk_flat'
          obtain ⟨l1, l2, heq, h1, h2⟩ := hyk_flat'
          rcases split2_eq heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [sublist_append_iff] at h2
            obtain ⟨r1, r2, heq2, hr1, hr2⟩ := h2
            rcases split2_eq heq2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hr2.subset (by simp)
            · exact singleton_sublist.1 hr2
            · have hkB : k ∈ B := hr1.subset (by simp)
              have := (valid_mem_lt hv hpB_L hkB).2 rfl; omega
          · exact absurd (singleton_sublist.1 h1) hy_nL1'
          · exact absurd (h1.subset (by simp)) hy_nL1'
        obtain ⟨pV', hpV'_L2', hk_pV'⟩ := mem_flatBlks_iff.1 hk_L2'
        have hpV'_L' : pV' ∈ L' := by rw [hL'_split]; exact mem_append_right _ (mem_cons_of_mem _ hpV'_L2')
        have hpV'_true : pV'.1 = true := by
          have := (hv' pV' hpV'_L').2 k hk_pV'
          rw [decide_eq_true (by omega)] at this; exact this.symm
        rcases pV' with ⟨vb', V'⟩
        subst hpV'_true
        have hV'_drop : V' ∈ ss.drop (smallBlks L1).length := by
          have hlen_L2 : (ss.drop (smallBlks L1).length).length = (smallBlks L2).length := by
            have htot : ss.length = (smallBlks L1).length + (smallBlks L2).length := by
              have := hperm_ss.length_eq
              rw [hL_eq] at this; simpa [smallBlks] using this
            simp [htot]
          rw [← smallBlks_replaceSmall L2 (ss.drop (smallBlks L1).length) hlen_L2]
          simp only [smallBlks, mem_map, mem_filter]
          exact ⟨(true, V'), ⟨hpV'_L2', rfl⟩, rfl⟩
        have hU_L' : (true, U) ∈ L' := hperm_L.symm.subset hpU_L
        have hV'_eq_U : V' = U := by
          by_contra hne
          have hU_L1' : (true, U) ∈ replaceSmall L1 (ss.take (smallBlks L1).length) := by
            rw [hL'_split] at hU_L'
            rcases mem_append.1 hU_L' with h | h
            · exact h
            · rcases mem_cons.1 h with h' | h'
              · cases h'
              · exfalso
                have hU_in_drop : U ∈ ss.drop (smallBlks L1).length := by
                  have hlen_L2 : (ss.drop (smallBlks L1).length).length = (smallBlks L2).length := by
                    have htot : ss.length = (smallBlks L1).length + (smallBlks L2).length := by
                      have := hperm_ss.length_eq
                      rw [hL_eq] at this; simpa [smallBlks] using this
                    simp [htot]
                  rw [← smallBlks_replaceSmall L2 (ss.drop (smallBlks L1).length) hlen_L2]
                  simp only [smallBlks, mem_map, mem_filter]
                  exact ⟨(true, U), ⟨h', rfl⟩, rfl⟩
                exact hU_not_right (by simpa [ss, hL_eq] using hU_in_drop)
          have hk_L1' : k ∈ flatBlks (replaceSmall L1 (ss.take (smallBlks L1).length)) :=
            mem_flatBlks_iff.2 ⟨(true, U), hU_L1', hk_pU⟩
          exact (nodup_append.1 hnd_flat').2.2 k (mem_append_left B hk_L1') k hk_L2' rfl
        subst hV'_eq_U
        exact hU_not_right (by simpa [ss, hL_eq] using hV'_drop)

lemma Q_rev_blockOp {k r M m : ℕ} {asc : Bool} {w : List ℕ}
    (hnd : w.Nodup) (hkr : k < r) (hrM : r ≤ M) (hkm : k < m)
    (hc : BlkComp (smallBlksAt m w)) (hQ : Q_rev k r M m w) :
    Q_rev k r M (m - 1) (blockOp m asc w) := by
  obtain ⟨hrk_sub, hrM_prop, hno_x_r, hno_jryk⟩ := hQ
  have hnd' : (blockOp m asc w).Nodup := (blockOp_perm m asc w).nodup_iff.2 hnd
  cases hsp : splitAtVal m w with
  | none =>
    have : blockOp m asc w = w := by simp [blockOp, hsp]
    rw [this]
    exact ⟨hrk_sub, hrM_prop, hno_x_r, fun j y hMj hjm hjy => hno_jryk j y hMj (by omega) hjy⟩
  | some ps =>
    rcases ps with ⟨pre, suf⟩
    obtain ⟨hw, hnm_pre⟩ := splitAtVal_some.1 hsp
    set L := splitBlocks m suf
    set ss := sortBlks asc (smallBlks L)
    set L' := replaceSmall L ss
    obtain ⟨hv, ha, hf⟩ := splitBlocks_spec m suf
    have hperm_ss : ss.Perm (smallBlks L) := sortBlks_perm asc _
    have hperm_L : L'.Perm L := replaceSmall_perm hperm_ss
    have hv' := validBlks_replaceSmall hv hperm_ss
    have hw'_eq : blockOp m asc w = pre ++ m :: flatBlks L' := by simp [blockOp, hsp, L, ss, L']
    have hnd_w : (pre ++ m :: suf).Nodup := hw ▸ hnd
    have hnd_w' : (pre ++ m :: flatBlks L').Nodup := hw'_eq ▸ hnd'
    have hnd_flat' : (flatBlks L').Nodup := (nodup_cons.1 (nodup_append.1 hnd_w').2.1).2
    have hflat_perm : (flatBlks L').Perm suf := by rw [← hf]; exact flatBlks_replaceSmall_perm hperm_ss
    by_cases hmM : m ≤ M
    · -- k < m ≤ M: identical to first 3 clauses of Q_low_blockOp, and 4th clause is vacuous!
      have hr_not_suf : r ∉ suf := fun hr_s =>
        hno_x_r m hkm hmM (by
          rw [hw]; exact (Sublist.cons_cons m (singleton_sublist.2 hr_s)).trans (sublist_append_right pre _))
      have hr_pre_or_eq : r ∈ pre ∨ r = m := by
        have hr_mem : r ∈ pre ++ m :: suf := by rw [← hw]; exact hrk_sub.subset (by simp)
        rcases mem_append.1 hr_mem with h | h
        · exact Or.inl h
        · rcases mem_cons.1 h with rfl | hr_s
          · exact Or.inr rfl
          · exact absurd hr_s hr_not_suf
      refine ⟨?_, ?_, ?_, fun j _ hMj hjm _ => by omega⟩
      · rw [hw'_eq]
        rcases sub2_append_cons_iff.1 (hw ▸ hrk_sub) with h | ⟨_, rfl⟩ | ⟨hrp, hks⟩ | ⟨rfl, hks⟩ | h
        · exact h.trans (sublist_append_left pre _)
        · omega
        · exact (singleton_sublist.2 hrp).append ((singleton_sublist.2 (hflat_perm.symm.subset hks)).cons m)
        · exact (Sublist.cons_cons r (singleton_sublist.2 (hflat_perm.symm.subset hks))).trans
            (sublist_append_right pre _)
        · exact absurd (h.subset (by simp)) hr_not_suf
      · rcases hrM_prop with rfl | ⟨hrM_sub, hno_ryM⟩
        · exact Or.inl rfl
        · right
          rcases hr_pre_or_eq with hr_pre | hrm
          · have hr_nsuf : r ∉ m :: suf := fun h => (nodup_append.1 hnd_w).2.2 r hr_pre r h rfl
            have hr_nsuf' : r ∉ m :: flatBlks L' := fun h => (nodup_append.1 hnd_w').2.2 r hr_pre r h rfl
            refine ⟨?_, ?_⟩
            · rw [hw'_eq]
              rcases sub2_append_cons_iff.1 (hw ▸ hrM_sub) with h | ⟨hrp, rfl⟩ | ⟨hrp, hMs⟩ | ⟨rfl, _⟩ | h
              · exact h.trans (sublist_append_left pre _)
              · exact (singleton_sublist.2 hrp).append (Sublist.cons_cons M (nil_sublist _))
              · exact (singleton_sublist.2 hrp).append ((singleton_sublist.2 (hflat_perm.symm.subset hMs)).cons m)
              · exact absurd (mem_cons_self ..) hr_nsuf
              · exact absurd (h.subset (by simp)) hr_not_suf
            · intro y hy hsub3
              rw [hw'_eq, sublist_append_iff] at hsub3
              obtain ⟨l1, l2, heq, h1, h2⟩ := hsub3
              rcases split3_eq heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact absurd (h2.subset (by simp)) hr_nsuf'
              · have hyM : [y, M] <+ m :: suf := by
                  cases h2 with
                  | cons _ h' =>
                    have hsub := sublist_ge_replaceSmall hv hperm_ss
                      (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> omega) h'
                    rw [hf] at hsub
                    exact hsub.cons m
                  | cons_cons _ _ => omega
                exact hno_ryM y hy (by rw [hw]; exact (singleton_sublist.2 hr_pre).append hyM)
              · have hM_msuf : M ∈ m :: suf := by
                  rcases mem_cons.1 (singleton_sublist.1 h2) with rfl | h'
                  · exact mem_cons_self ..
                  · exact mem_cons_of_mem m (hflat_perm.subset h')
                exact hno_ryM y hy (by rw [hw]; exact h1.append (singleton_sublist.2 hM_msuf))
              · exact hno_ryM y hy (by rw [hw]; exact h1.trans (sublist_append_left pre _))
          · exact ⟨(sublist_ge_blockOp_iff (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> omega)).2 hrM_sub,
              fun y hy h => hno_ryM y hy ((sublist_ge_blockOp_iff
                (by intro z hz; simp at hz; rcases hz with rfl | rfl | rfl <;> omega)).1 h)⟩
      · intro x hkx hxM hxr
        rw [hw'_eq] at hxr
        rcases hr_pre_or_eq with hr_pre | hrm
        · have hr_nsuf' : r ∉ m :: flatBlks L' := fun h => (nodup_append.1 hnd_w').2.2 r hr_pre r h rfl
          rcases sub2_append_cons_iff.1 hxr with h | ⟨_, rfl⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | h
          · exact hno_x_r x hkx hxM (by rw [hw]; exact h.trans (sublist_append_left pre _))
          · exact absurd (mem_cons_self ..) hr_nsuf'
          · exact absurd (mem_cons_of_mem m h2) hr_nsuf'
          · exact absurd (mem_cons_of_mem m h2) hr_nsuf'
          · exact absurd (mem_cons_of_mem m (h.subset (by simp))) hr_nsuf'
        · have hnm_flat' : m ∉ flatBlks L' := (nodup_cons.1 (nodup_append.1 hnd_w').2.1).1
          rw [hrm] at hxr
          rcases sub2_append_cons_iff.1 hxr with h | ⟨hx_pre, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | h
          · exact absurd (h.subset (by simp)) hnm_pre
          · exact hno_x_r x hkx hxM (by rw [hw, hrm]; exact (singleton_sublist.2 hx_pre).append (Sublist.cons_cons m (nil_sublist _)))
          · exact absurd h2 hnm_flat'
          · exact absurd h2 hnm_flat'
          · exact absurd (h.subset (by simp)) hnm_flat'
    · -- M < m! Split on whether r ∈ pre or r ∈ suf!
      have hMm : M < m := by omega
      have hr_mem : r ∈ pre ++ m :: suf := by rw [← hw]; exact hrk_sub.subset (by simp)
      rcases mem_append.1 hr_mem with hr_pre | hr_msuf
      · -- Subcase B: r ∈ pre!
        have hr_nsuf : r ∉ m :: suf := fun h => (nodup_append.1 hnd_w).2.2 r hr_pre r h rfl
        have hr_nsuf' : r ∉ m :: flatBlks L' := fun h => (nodup_append.1 hnd_w').2.2 r hr_pre r h rfl
        rw [hw'_eq]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rcases sub2_append_cons_iff.1 (hw ▸ hrk_sub) with h | ⟨_, rfl⟩ | ⟨hrp, hks⟩ | ⟨rfl, _⟩ | h
          · exact h.trans (sublist_append_left pre _)
          · omega
          · exact (singleton_sublist.2 hrp).append ((singleton_sublist.2 (hflat_perm.symm.subset hks)).cons m)
          · omega
          · exact absurd (mem_cons_of_mem m (h.subset (by simp))) hr_nsuf
        · rcases hrM_prop with rfl | ⟨hrM_sub, hno_ryM⟩
          · exact Or.inl rfl
          · right
            have hM_pre : M ∈ pre := by
              have hM_mem : M ∈ pre ++ m :: suf := by rw [← hw]; exact hrM_sub.subset (by simp)
              rcases mem_append.1 hM_mem with h | h
              · exact h
              · rcases mem_cons.1 h with rfl | hM_s
                · omega
                · exfalso; exact hno_ryM m hMm (by
                    rw [hw]; exact (singleton_sublist.2 hr_pre).append (Sublist.cons_cons m (singleton_sublist.2 hM_s)))
            have hM_nsuf : M ∉ m :: suf := fun h => (nodup_append.1 hnd_w).2.2 M hM_pre M h rfl
            have hM_nsuf' : M ∉ m :: flatBlks L' := fun h => (nodup_append.1 hnd_w').2.2 M hM_pre M h rfl
            have hrM_pre : [r, M] <+ pre := by
              rcases sub2_append_cons_iff.1 (hw ▸ hrM_sub) with h | ⟨_, rfl⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | h
              · exact h
              · omega
              · exact absurd (mem_cons_of_mem m h2) hM_nsuf
              · exact absurd (mem_cons_of_mem m h2) hM_nsuf
              · exact absurd (mem_cons_of_mem m (h.subset (by simp))) hM_nsuf
            refine ⟨hrM_pre.trans (sublist_append_left pre _), fun y hy hsub3 => ?_⟩
            rw [sublist_append_iff] at hsub3
            obtain ⟨l1, l2, heq, h1, h2⟩ := hsub3
            rcases split3_eq heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact absurd (h2.subset (by simp)) hM_nsuf'
            · exact absurd (h2.subset (by simp)) hM_nsuf'
            · exact absurd (singleton_sublist.1 h2) hM_nsuf'
            · exact hno_ryM y hy (by rw [hw]; exact h1.trans (sublist_append_left pre _))
        · intro x hkx hxM hxr
          rcases sub2_append_cons_iff.1 hxr with h | ⟨_, rfl⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | h
          · exact hno_x_r x hkx hxM (by rw [hw]; exact h.trans (sublist_append_left pre _))
          · omega
          · exact absurd (mem_cons_of_mem m h2) hr_nsuf'
          · exact absurd (mem_cons_of_mem m h2) hr_nsuf'
          · exact absurd (mem_cons_of_mem m (h.subset (by simp))) hr_nsuf'
        · intro j y hMj hjm hjy hsub4
          -- Since r ∈ pre and [j, r] <+ pre ++ m  - - flatBlks L', [j, r] <+ pre!
          have hjr_pre : [j, r] <+ pre := by
            have hjr_sub : [j, r] <+ pre ++ m :: flatBlks L' :=
              (Sublist.cons_cons j (Sublist.cons_cons r (nil_sublist [y, k]))).trans hsub4
            rcases sub2_append_cons_iff.1 hjr_sub with h | ⟨_, rfl⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | h
            · exact h
            · omega
            · exact absurd (mem_cons_of_mem m h2) hr_nsuf'
            · exact absurd (mem_cons_of_mem m h2) hr_nsuf'
            · exact absurd (mem_cons_of_mem m (h.subset (by simp))) hr_nsuf'
          -- Check where k is in w -
          have hk_mem : k ∈ pre ++ m :: suf := by rw [← hw]; exact hrk_sub.subset (by simp)
          rcases mem_append.1 hk_mem with hk_pre | hk_msuf
          · -- k ∈ pre → j, r, y, k all in pre!
            have hk_nsuf' : k ∉ m :: flatBlks L' := fun h => (nodup_append.1 hnd_w').2.2 k hk_pre k h rfl
            rw [sublist_append_iff] at hsub4
            obtain ⟨l1, l2, heq, h1, h2⟩ := hsub4
            cases l2 with
            | nil =>
              simp only [append_nil] at heq; subst heq
              exact hno_jryk j y hMj (by omega) hjy (by rw [hw]; exact h1.trans (sublist_append_left pre _))
            | cons a l2' =>
              have hgl : (l1 ++ a :: l2').getLast? = some k := by rw [← heq]; rfl
              rw [getLast?_append_of_ne_nil l1 (cons_ne_nil a l2')] at hgl
              exact hk_nsuf' (h2.subset (getLast?_mem hgl))
          · -- k ∈ suf → [j, r, m, k] <+ w with M < j ≤ m and j < m!
            rcases mem_cons.1 hk_msuf with rfl | hk_suf
            · omega
            exact hno_jryk j m hMj (by omega) (by omega) (by
              rw [hw]; exact hjr_pre.append (Sublist.cons_cons m (singleton_sublist.2 hk_suf)))
      · -- Subcase A: r ∈ suf! (m is BEFORE r!)
        rcases mem_cons.1 hr_msuf with rfl | hr_suf
        · omega
        have hr_npre : r ∉ pre := fun h => (nodup_append.1 hnd_w).2.2 r h r (mem_cons_of_mem m hr_suf) rfl
        have hrk_flat : [r, k] <+ flatBlks L := by
          rw [hf]
          rcases sub2_append_cons_iff.1 (hw ▸ hrk_sub) with h | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨rfl, _⟩ | h
          · exact absurd (h.subset (by simp)) hr_npre
          · exact absurd h1 hr_npre
          · exact absurd h1 hr_npre
          · omega
          · exact h
        -- By hno_jryk with j = m - ∀ z > m, ¬ [m, r, z, k] <+ w, so no z ≥ m between r and k in flatBlks L!
        have hnm_flat : m ∉ flatBlks L := by rw [hf]; exact (nodup_cons.1 (nodup_append.1 hnd_w).2.1).1
        obtain ⟨U, hU_L, hrk_U⟩ := same_true_blk_of_no_ge_between hv ha (by omega) (by omega) hrk_flat
          (fun z hz h3 => by
            have hzm : m < z := by
              have hne : z ≠ m := fun h => hnm_flat (h ▸ h3.subset (by simp))
              omega
            exact hno_jryk m z hMm le_rfl hzm (by
              rw [hw, ← hf]; exact (Sublist.cons_cons m h3).trans (sublist_append_right pre _)))
        have hU_r : r ∈ U := hrk_U.subset (by simp)
        have hU_k : k ∈ U := hrk_U.subset (by simp)
        have hU_L' : (true, U) ∈ L' := hperm_L.symm.subset hU_L
        have hU_sub_w : U <+ w := by
          rw [hw, ← hf]; exact ((flatBlks_sub_of_mem_L hU_L).cons m).trans (sublist_append_right pre _)
        have hU_sub_w' : U <+ pre ++ m :: flatBlks L' :=
          ((flatBlks_sub_of_mem_L hU_L').cons m).trans (sublist_append_right pre _)
        -- Also M ∈ U (same argument as Q_high_blockOp)!
        have hU_M_prop : M ∈ U ∧ (r = M ∨ ([r, M] <+ U ∧ ∀ y, M < y → ¬ ([r, y, M] <+ w))) := by
          rcases hrM_prop with rfl | ⟨hrM_sub, hno_ryM⟩
          · exact ⟨hU_r, Or.inl rfl⟩
          · have hrM_flat : [r, M] <+ flatBlks L := by
              rw [hf]
              rcases sub2_append_cons_iff.1 (hw ▸ hrM_sub) with h | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨rfl, _⟩ | h
              · exact absurd (h.subset (by simp)) hr_npre
              · exact absurd h1 hr_npre
              · exact absurd h1 hr_npre
              · omega
              · exact h
            obtain ⟨U2, hU2_L, hrM_U2⟩ := same_true_blk_of_no_ge_between hv ha (by omega) hMm hrM_flat
              (fun z hz h3 => hno_ryM z (by omega) (by
                rw [hw, ← hf]; exact (h3.cons m).trans (sublist_append_right pre _)))
            have hU2_eq : U2 = U := by
              by_contra hne
              have hnd_f : (flatBlks L).Nodup := by rw [hf]; exact (nodup_cons.1 (nodup_append.1 hnd_w).2.1).2
              obtain ⟨A, B, hLeq⟩ := append_of_mem hU_L
              dsimp only [L] at hnd_f
              rw [hLeq] at hU2_L hnd_f
              have hU2_in : (true, U2) ∈ A ∨ (true, U2) ∈ B := by
                rcases mem_append.1 hU2_L with h | h
                · exact Or.inl h
                · rcases mem_cons.1 h with h' | h'
                  · simp at h'; exact absurd h' hne
                  · exact Or.inr h'
              have hfAB : flatBlks (A ++ (true, U) :: B) = flatBlks A ++ U ++ flatBlks B := by
                simp [flatBlks, append_assoc]
              rw [hfAB] at hnd_f
              rcases hU2_in with hA | hB
              · exact (nodup_append.1 (nodup_append.1 hnd_f).1).2.2 r
                  (mem_flatBlks_iff.2 ⟨(true, U2), hA, hrM_U2.subset (by simp)⟩) r hU_r rfl
              · exact (nodup_append.1 hnd_f).2.2 r (mem_append_right _ hU_r) r
                  (mem_flatBlks_iff.2 ⟨(true, U2), hB, hrM_U2.subset (by simp)⟩) rfl
            subst hU2_eq
            exact ⟨hrM_U2.subset (by simp), Or.inr ⟨hrM_U2, hno_ryM⟩⟩
        have hU_M : M ∈ U := hU_M_prop.1
        have hc_L' : BlkComp (smallBlks L') := by
          have hsm_L : smallBlks L = smallBlksAt m w := by simp [smallBlksAt, hsp, L]
          rw [smallBlks_replaceSmall L ss hperm_ss.length_eq]
          exact blkComp_perm hperm_ss (by rwa [hsm_L])
        rw [hw'_eq]
        refine ⟨hrk_U.trans hU_sub_w', ?_, ?_, ?_⟩
        · rcases hU_M_prop.2 with rfl | ⟨hrM_U, hno_ryM⟩
          · exact Or.inl rfl
          · right
            refine ⟨hrM_U.trans hU_sub_w', fun y hy hsub3 => ?_⟩
            have h3_flat : [r, y, M] <+ flatBlks L' := by
              rw [sublist_append_iff] at hsub3
              obtain ⟨l1, l2, heq, h1, h2⟩ := hsub3
              rcases split3_eq heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · cases h2 with | cons _ h' => exact h' | cons_cons _ _ => omega
              · exact absurd (singleton_sublist.1 h1) hr_npre
              · exact absurd (h1.subset (by simp)) hr_npre
              · exact absurd (h1.subset (by simp)) hr_npre
            exact hno_ryM y hy ((sub_inside_blk3 hU_L' hnd_flat' hU_r hU_M h3_flat).trans hU_sub_w)
        · intro x hkx hxM hxr
          rcases sub2_append_cons_iff.1 hxr with h | ⟨_, rfl⟩ | ⟨hx_pre, _⟩ | ⟨rfl, _⟩ | hxr_flat
          · exact absurd (h.subset (by simp)) hr_npre
          · omega
          · exact hno_x_r x hkx hxM (by
              rw [hw]; exact (singleton_sublist.2 hx_pre).append ((singleton_sublist.2 hr_suf).cons m))
          · omega
          · obtain ⟨pV, hpV_L', hx_pV⟩ := mem_flatBlks_iff.1 (hxr_flat.subset (mem_cons_self ..))
            have hpV_true : pV.1 = true := by
              have := (hv' pV hpV_L').2 x hx_pV
              rw [decide_eq_true (by omega)] at this; exact this.symm
            rcases pV with ⟨vb, V⟩
            subst hpV_true
            have hVU : V = U := blk_mem_unique_of_between hc_L' hU_L' hpV_L' hU_k hU_M hx_pV hkx hxM
            rw [hVU] at hx_pV
            exact hno_x_r x hkx hxM ((sub_inside_blk2 hU_L' hnd_flat' hx_pV hU_r hxr_flat).trans hU_sub_w)
        · intro j y hMj hjm hjy hsub4
          -- First extract [r, y, k] <+ flatBlks L', hence [r, y, k] <+ U (so y ∈ U)!
          have hryk_flat' : [r, y, k] <+ flatBlks L' := by
            have hryk_w' : [r, y, k] <+ pre ++ m :: flatBlks L' := (sublist_cons_self j _).trans hsub4
            rw [sublist_append_iff] at hryk_w'
            obtain ⟨l1, l2, heq, h1, h2⟩ := hryk_w'
            rcases split3_eq heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · cases h2 with | cons _ h' => exact h' | cons_cons _ _ => omega
            · exact absurd (singleton_sublist.1 h1) hr_npre
            · exact absurd (h1.subset (by simp)) hr_npre
            · exact absurd (h1.subset (by simp)) hr_npre
          have hryk_U : [r, y, k] <+ U := sub_inside_blk3 hU_L' hnd_flat' hU_r hU_k hryk_flat'
          have hU_y : y ∈ U := hryk_U.subset (by simp)
          -- Now check where j is - [j, r] <+ pre ++ m  - - flatBlks L'!
          have hjr_w' : [j, r] <+ pre ++ m :: flatBlks L' :=
            (Sublist.cons_cons j (Sublist.cons_cons r (nil_sublist [y, k]))).trans hsub4
          rcases sub2_append_cons_iff.1 hjr_w' with h | ⟨_, rfl⟩ | ⟨hj_pre, _⟩ | ⟨rfl, _⟩ | hjr_flat'
          · exact absurd (h.subset (by simp)) hr_npre
          · omega
          · exact hno_jryk j y hMj (by omega) hjy (by
              rw [hw, ← hf]
              exact (singleton_sublist.2 hj_pre).append ((hryk_U.trans (flatBlks_sub_of_mem_L hU_L)).cons m))
          · omega
          · -- j ∈ V for some (true, V) ∈ L' (since j ≤ m - 1 < m)!
            obtain ⟨pV, hpV_L', hj_pV⟩ := mem_flatBlks_iff.1 (hjr_flat'.subset (mem_cons_self ..))
            have hpV_true : pV.1 = true := by
              have := (hv' pV hpV_L').2 j hj_pV
              rw [decide_eq_true (by omega)] at this; exact this.symm
            rcases pV with ⟨vb, V⟩
            subst hpV_true
            -- k ∈ U, y ∈ U, k < j < y → V = U by blk_mem_unique_of_between!
            have hVU : V = U := blk_mem_unique_of_between hc_L' hU_L' hpV_L' hU_k hU_y hj_pV (by omega) (le_of_lt hjy)
            rw [hVU] at hj_pV
            -- Since j ∈ U and k ∈ U and [j, r, y, k] <+ flatBlks L', [j, r, y, k] <+ U!
            have hjryk_flat' : [j, r, y, k] <+ flatBlks L' := by
              have hj_npre : j ∉ pre := fun h =>
                (nodup_append.1 hnd_w').2.2 j h j (mem_cons_of_mem m (mem_flatBlks_iff.2 ⟨(true, U), hU_L', hj_pV⟩)) rfl
              rw [sublist_append_iff] at hsub4
              obtain ⟨l1, l2, heq, h1, h2⟩ := hsub4
              cases l1 with
              | nil =>
                simp only [nil_append] at heq; subst heq
                cases h2 with | cons _ h' => exact h' | cons_cons _ _ => omega
              | cons a l1' =>
                simp only [cons_append, cons.injEq] at heq
                rcases heq with ⟨rfl, _⟩
                exact absurd (h1.subset (mem_cons_self ..)) hj_npre
            obtain ⟨A, B, hL'eq⟩ := append_of_mem hU_L'
            rw [hL'eq] at hjryk_flat' hnd_flat'
            have hfAB : flatBlks (A ++ (true, U) :: B) = flatBlks A ++ U ++ flatBlks B := by
              simp [flatBlks, append_assoc]
            rw [hfAB] at hjryk_flat' hnd_flat'
            have hj_nA : j ∉ flatBlks A := fun h =>
              (nodup_append.1 (nodup_append.1 hnd_flat').1).2.2 j h j hj_pV rfl
            have hk_nB : k ∉ flatBlks B := fun h =>
              (nodup_append.1 hnd_flat').2.2 k (mem_append_right _ hU_k) k h rfl
            have hjryk_U : [j, r, y, k] <+ U := by
              rw [append_assoc, sublist_append_iff] at hjryk_flat'
              obtain ⟨l1, l2, heq, h1, h2⟩ := hjryk_flat'
              cases l1 with
              | cons a l1' =>
                simp only [cons_append, cons.injEq] at heq; rcases heq with ⟨rfl, _⟩
                exact absurd (h1.subset (mem_cons_self ..)) hj_nA
              | nil =>
                simp only [nil_append] at heq; subst heq
                rw [sublist_append_iff] at h2
                obtain ⟨r1, r2, heq2, hr1, hr2⟩ := h2
                cases r2 with
                | nil => simp only [append_nil] at heq2; subst heq2; exact hr1
                | cons a r2' =>
                  have hgl : (r1 ++ a :: r2').getLast? = some k := by rw [← heq2]; rfl
                  rw [getLast?_append_of_ne_nil r1 (cons_ne_nil a r2')] at hgl
                  exact absurd (hr2.subset (getLast?_mem hgl)) hk_nB
            exact hno_jryk j y hMj (by omega) hjy (hjryk_U.trans hU_sub_w)

lemma Q_transfer {k r M n : ℕ} {asc : Bool} {w : List ℕ}
    (hnd : w.Nodup) (hbd : ∀ x ∈ w, x ≤ n) (hcomp0 : ∀ j, BlkComp (smallBlksAt j w))
    (hkr : k < r) (hrM : r ≤ M) (hMn : M ≤ n) (hQ0 : Q_high k r M w) :
    [r, k] <+ runRange (!asc) n k (runOp asc n w) := by
  -- Phase 1 - Q_high holds at u_M = runRange asc n M w
  have hQ_M : Q_high k r M (runRange asc n M w) := by
    have : ∀ m, M ≤ m → m ≤ n → Q_high k r M (runRange asc n m w) := by
      intro m hMm hmn
      obtain ⟨d, hd⟩ : ∃ d, m + d = n := ⟨n - m, by omega⟩
      induction d generalizing m with
      | zero =>
        have : m = n := by omega
        subst this; rw [runRange_self]; exact hQ0
      | succ d ih =>
        have hlt : m < n := by omega
        have hprev := ih (m + 1) (by omega) (by omega) (by omega)
        rw [runRange_step_down asc hlt]
        have hnd_u := (runRange_perm asc n (m + 1) w).nodup_iff.2 hnd
        have hc_u := (runRange_inv (asc := asc) hnd hbd hcomp0 (m + 1) (by omega)).2 (m + 1) le_rfl
        exact Q_high_blockOp hnd_u hkr hrM (by omega) hc_u hprev
    exact this M le_rfl hMn
  -- Phase 2 - Q_low holds at q = runOp asc n w = runRange asc n 0 w
  have hQ_q : Q_low k r M (runOp asc n w) := by
    have hlow_M : Q_low k r M (runRange asc n M w) :=
      ⟨hQ_M.1, hQ_M.2.1, hQ_M.2.2.2, fun j y hMj hjy h4 =>
        hQ_M.2.2.1 y (lt_trans hMj hjy) ((sublist_cons_self j _).trans h4)⟩
    have : ∀ m, m ≤ M → Q_low k r M (runRange asc n m w) := by
      intro m hmM
      obtain ⟨d, hd⟩ : ∃ d, m + d = M := ⟨M - m, by omega⟩
      induction d generalizing m with
      | zero =>
        have : m = M := by omega
        subst this; exact hlow_M
      | succ d ih =>
        have hlt : m < n := by omega
        have hprev := ih (m + 1) (by omega) (by omega)
        rw [runRange_step_down asc hlt]
        have hnd_u := (runRange_perm asc n (m + 1) w).nodup_iff.2 hnd
        have hinv_u := runRange_inv (asc := asc) hnd hbd hcomp0 (m + 1) (by omega)
        exact Q_low_blockOp hnd_u hkr hrM (by omega) (hinv_u.2 (m + 1) le_rfl)
          (fun j hMj => hinv_u.1 j (by omega)) hprev
    rw [← runRange_zero]
    exact this 0 (Nat.zero_le M)
  -- Phase 3 - Q_rev holds at σ_k = runRange (!asc) n k q
  set q := runOp asc n w
  have hnd_q : q.Nodup := (runOp_perm asc n w).nodup_iff.2 hnd
  have hbd_q : ∀ x ∈ q, x ≤ n := fun x hx => hbd x ((runOp_perm asc n w).subset hx)
  have hcomp_q : ∀ j, BlkComp (smallBlksAt j q) := fun j => by
    have hinv0 := (runRange_inv (asc := asc) hnd hbd hcomp0 0 (Nat.zero_le n)).1
    rw [runRange_zero] at hinv0
    cases j with
    | zero =>
      simp only [smallBlksAt]
      cases hsp : splitAtVal 0 q with
      | none => simp [BlkComp]
      | some ps =>
        have h0 : smallBlks (splitBlocks 0 ps.2) = [] := by
          obtain ⟨hv0, _, _⟩ := splitBlocks_spec 0 ps.2
          rw [eq_nil_iff_forall_not_mem]
          intro U hU
          simp only [smallBlks, mem_map, mem_filter] at hU
          obtain ⟨p, ⟨hp, hp1⟩, rfl⟩ := hU
          obtain ⟨x, xt, hx⟩ := exists_cons_of_ne_nil (hv0 p hp).1
          have := (valid_mem_lt hv0 hp (show x ∈ p.2 by simp [hx])).1 hp1
          omega
        simp [h0, BlkComp]
    | succ j' =>
      exact blkComp_of_pairwise_blkOrd ((noPatAt_iff_pairwise hnd_q).1 (hinv0 (j' + 1) (Nat.zero_lt_succ j')))
  have hQ_rev : ∀ m, k ≤ m → m ≤ n → Q_rev k r M m (runRange (!asc) n m q) := by
    intro m hkm hmn
    obtain ⟨d, hd⟩ : ∃ d, m + d = n := ⟨n - m, by omega⟩
    induction d generalizing m with
    | zero =>
      have : m = n := by omega
      subst this; rw [runRange_self]
      exact ⟨hQ_q.1, hQ_q.2.1, hQ_q.2.2.1, fun j y hMj _ hjy => hQ_q.2.2.2 j y hMj hjy⟩
    | succ d ih =>
      have hlt : m < n := by omega
      have hprev := ih (m + 1) (by omega) (by omega) (by omega)
      rw [runRange_step_down (!asc) hlt]
      have hnd_u := (runRange_perm (!asc) n (m + 1) q).nodup_iff.2 hnd_q
      have hc_u := (runRange_inv (asc := !asc) hnd_q hbd_q hcomp_q (m + 1) (by omega)).2 (m + 1) le_rfl
      have hstep := Q_rev_blockOp (asc := !asc) hnd_u hkr hrM (by omega) hc_u hprev
      simpa using hstep
  exact (hQ_rev k le_rfl (by omega)).1

/-! #### Skeleton structure and two-sided inverse -/

def blksSkel (L : List (Bool × List ℕ)) : List (Option (List ℕ)) :=
  L.map (fun p => if p.1 then none else some p.2)

lemma skel_all_ge {m : ℕ} : ∀ {blk : List ℕ}, (∀ x ∈ blk, m ≤ x) → skel m blk = blk.map some
  | [], _ => rfl
  | a :: t, h => by
    have ha := h a (mem_cons_self ..)
    have ht := skel_all_ge (blk := t) (fun x hx => h x (mem_cons_of_mem _ hx))
    simp only [skel, map_cons, collapseNone, ha, ↓reduceIte] at ht ⊢
    rw [ht]; rfl

lemma collapseNone_map_some_append (a : List ℕ) (b : List (Option ℕ)) :
    collapseNone (a.map some ++ b) = a.map some ++ collapseNone b := by
  induction a with
  | nil => rfl
  | cons x t ih => simp [collapseNone, consNone, ih]

lemma collapseNone_idem (s : List (Option ℕ)) : collapseNone (collapseNone s) = collapseNone s := by
  induction s with
  | nil => rfl
  | cons a t iht =>
    simp only [collapseNone]
    generalize collapseNone t = r at iht ⊢
    cases a with
    | some v => simp [consNone, collapseNone, iht]
    | none =>
      cases r with
      | nil => simp [consNone, collapseNone]
      | cons y r' =>
        cases y with
        | none => simpa [consNone] using iht
        | some v => simpa [consNone, collapseNone] using iht

lemma skel_append_eq (k : ℕ) (a b : List ℕ) :
    skel k (a ++ b) = collapseNone (skel k a ++ skel k b) := by
  simp only [skel, map_append]
  rw [collapseNone_append_left, collapseNone_append_right, ← collapseNone_idem (b.map _),
      ← collapseNone_append_right, collapseNone_idem]

lemma skel_flatBlks_eq {m : ℕ} : ∀ {L : List (Bool × List ℕ)}, ValidBlks m L → Alt L →
    skel m (flatBlks L) = (L.map (fun p => if p.1 then [none] else p.2.map some)).flatten
  | [], _, _ => rfl
  | (false, blk) :: rest, hv, ha => by
    have hge : ∀ x ∈ blk, m ≤ x := fun x hx => (valid_mem_lt hv (mem_cons_self ..) hx).2 rfl
    have hrest_v : ValidBlks m rest := fun q hq => hv q (mem_cons_of_mem _ hq)
    have hrest_a : Alt rest := by cases rest with | nil => trivial | cons _ _ => exact ha.2
    have ih := skel_flatBlks_eq hrest_v hrest_a
    have hmap : blk.map (fun x => if m ≤ x then some x else none) = blk.map some :=
      map_congr_left (fun x hx => if_pos (hge x hx))
    change collapseNone ((blk ++ flatBlks rest).map (fun x => if m ≤ x then some x else none)) = _
    rw [map_append, hmap, collapseNone_map_some_append]
    simpa [skel] using congrArg (blk.map some ++ ·) ih
  | (true, blk) :: rest, hv, ha => by
    have hblk_v := hv (true, blk) (mem_cons_self ..)
    have hblk_skel : skel m blk = [none] :=
      skel_all_lt hblk_v.1 (fun x hx => of_decide_eq_true (hblk_v.2 x hx))
    have hrest_v : ValidBlks m rest := fun q hq => hv q (mem_cons_of_mem _ hq)
    have hrest_a : Alt rest := by cases rest with | nil => trivial | cons _ _ => exact ha.2
    have ih := skel_flatBlks_eq hrest_v hrest_a
    have h1 : skel m (blk ++ flatBlks rest) = collapseNone (none :: skel m (flatBlks rest)) := by
      rw [skel_append_eq, hblk_skel]; rfl
    change skel m (blk ++ flatBlks rest) = none :: (rest.map (fun p => if p.1 then [none] else p.2.map some)).flatten
    rw [h1, ih]
    cases rest with
    | nil => rfl
    | cons q rest' =>
      have hq1 : q.1 = false := by have : true ≠ q.1 := ha.1; cases h : q.1 <;> simp_all
      rcases q with ⟨qb, qblk⟩
      subst hq1
      obtain ⟨x, xt, hqeq⟩ := exists_cons_of_ne_nil (hrest_v (false, qblk) (mem_cons_self ..)).1
      dsimp only at hqeq
      simp only [map_cons, Bool.false_eq_true, ↓reduceIte, hqeq, flatten_cons, cons_append,
        collapseNone, consNone]
      congr 1
      have h2 := collapseNone_idem ((flatBlks ((false, x :: xt) :: rest')).map (fun y => if m ≤ y then some y else none))
      change collapseNone (skel m (flatBlks ((false, x :: xt) :: rest'))) =
        skel m (flatBlks ((false, x :: xt) :: rest')) at h2
      rw [hqeq] at ih
      rw [ih] at h2
      simp only [map_cons, Bool.false_eq_true, ↓reduceIte, flatten_cons, cons_append,
        collapseNone, consNone] at h2
      exact h2

lemma map_some_append_eq {a b : List ℕ} {t₁ t₂ : List (Option ℕ)}
    (h1 : t₁ = [] ∨ ∃ r, t₁ = none :: r) (h2 : t₂ = [] ∨ ∃ r, t₂ = none :: r)
    (heq : a.map some ++ t₁ = b.map some ++ t₂) : a = b ∧ t₁ = t₂ := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact ⟨rfl, by simpa using heq⟩
    | cons y bs =>
      simp only [map_nil, nil_append, map_cons, cons_append] at heq
      rcases h1 with rfl | ⟨r, rfl⟩ <;> simp at heq
  | cons x as ih =>
    cases b with
    | nil =>
      simp only [map_nil, nil_append, map_cons, cons_append] at heq
      rcases h2 with rfl | ⟨r, rfl⟩ <;> simp at heq
    | cons y bs =>
      simp only [map_cons, cons_append, cons.injEq, Option.some.injEq] at heq
      obtain ⟨rfl, htail⟩ := heq
      obtain ⟨hab, ht⟩ := ih htail
      exact ⟨congrArg (x :: ·) hab, ht⟩

lemma blksSkel_eq_of_skel_eq {m : ℕ} :
    ∀ {L M : List (Bool × List ℕ)}, ValidBlks m L → Alt L → ValidBlks m M → Alt M →
      skel m (flatBlks L) = skel m (flatBlks M) → blksSkel L = blksSkel M
  | [], [], _, _, _, _, _ => rfl
  | [], q :: M', _, _, hvM, _, h => by
    rw [skel_flatBlks_eq hvM (by trivial)] at h
    rcases q with ⟨qb, qblk⟩
    cases qb
    · obtain ⟨x, xt, hx⟩ := exists_cons_of_ne_nil (hvM (false, qblk) (mem_cons_self ..)).1
      dsimp only at hx; simp [skel, flatBlks, collapseNone, hx] at h
    · simp [skel, flatBlks, collapseNone] at h
  | p :: L', [], hvL, _, _, _, h => by
    rw [skel_flatBlks_eq hvL (by trivial)] at h
    rcases p with ⟨pb, pblk⟩
    cases pb
    · obtain ⟨x, xt, hx⟩ := exists_cons_of_ne_nil (hvL (false, pblk) (mem_cons_self ..)).1
      dsimp only at hx; simp [skel, flatBlks, collapseNone, hx] at h
    · simp [skel, flatBlks, collapseNone] at h
  | p :: L', q :: M', hvL, haL, hvM, haM, h => by
    rw [skel_flatBlks_eq hvL haL, skel_flatBlks_eq hvM haM] at h
    have hvL' : ValidBlks m L' := fun r hr => hvL r (mem_cons_of_mem _ hr)
    have hvM' : ValidBlks m M' := fun r hr => hvM r (mem_cons_of_mem _ hr)
    have haL' : Alt L' := by cases L' with | nil => trivial | cons _ _ => exact haL.2
    have haM' : Alt M' := by cases M' with | nil => trivial | cons _ _ => exact haM.2
    rcases p with ⟨pb, pblk⟩; rcases q with ⟨qb, qblk⟩
    cases pb <;> cases qb
    · -- both false!
      simp only [map_cons, Bool.false_eq_true, ↓reduceIte, flatten_cons] at h
      have htailL : (L'.map (fun p => if p.1 then [none] else p.2.map some)).flatten = [] ∨
          ∃ r, (L'.map (fun p => if p.1 then [none] else p.2.map some)).flatten = none :: r := by
        cases L' with
        | nil => exact Or.inl rfl
        | cons u L'' =>
          have hu1 : u.1 = true := by have : false ≠ u.1 := haL.1; cases hu : u.1 <;> simp_all
          exact Or.inr ⟨(L''.map (fun p => if p.1 then [none] else p.2.map some)).flatten, by simp [hu1]⟩
      have htailM : (M'.map (fun p => if p.1 then [none] else p.2.map some)).flatten = [] ∨
          ∃ r, (M'.map (fun p => if p.1 then [none] else p.2.map some)).flatten = none :: r := by
        cases M' with
        | nil => exact Or.inl rfl
        | cons u M'' =>
          have hu1 : u.1 = true := by have : false ≠ u.1 := haM.1; cases hu : u.1 <;> simp_all
          exact Or.inr ⟨(M''.map (fun p => if p.1 then [none] else p.2.map some)).flatten, by simp [hu1]⟩
      obtain ⟨hblk_eq, htail_eq⟩ := map_some_append_eq htailL htailM h
      subst hblk_eq
      have ih := blksSkel_eq_of_skel_eq hvL' haL' hvM' haM' (by
        rw [skel_flatBlks_eq hvL' haL', skel_flatBlks_eq hvM' haM']; exact htail_eq)
      simpa [blksSkel] using ih
    · -- false vs true: impossible!
      obtain ⟨x, xt, hx⟩ := exists_cons_of_ne_nil (hvL (false, pblk) (mem_cons_self ..)).1
      dsimp only at hx; simp [hx] at h
    · -- true vs false: impossible!
      obtain ⟨x, xt, hx⟩ := exists_cons_of_ne_nil (hvM (false, qblk) (mem_cons_self ..)).1
      dsimp only at hx; simp [hx] at h
    · -- both true!
      simp only [map_cons, ↓reduceIte, flatten_cons, singleton_append, cons.injEq, true_and] at h
      have ih := blksSkel_eq_of_skel_eq hvL' haL' hvM' haM' (by
        rw [skel_flatBlks_eq hvL' haL', skel_flatBlks_eq hvM' haM']; exact h)
      simpa [blksSkel] using ih

lemma skel_eq_of_blksSkel_eq {m : ℕ} {L M : List (Bool × List ℕ)}
    (hvL : ValidBlks m L) (haL : Alt L) (hvM : ValidBlks m M) (haM : Alt M)
    (hbs : blksSkel L = blksSkel M) : skel m (flatBlks L) = skel m (flatBlks M) := by
  rw [skel_flatBlks_eq hvL haL, skel_flatBlks_eq hvM haM]
  congr 1
  clear hvL haL hvM haM
  induction L generalizing M with
  | nil => cases M <;> simp_all [blksSkel]
  | cons p L' ih =>
    cases M with
    | nil => simp [blksSkel] at hbs
    | cons q M' =>
      rcases p with ⟨pb, pblk⟩; rcases q with ⟨qb, qblk⟩
      simp only [blksSkel, map_cons, cons.injEq] at hbs
      rcases hbs with ⟨h1, h2⟩
      cases pb <;> cases qb <;> simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, reduceCtorEq] at h1
      · subst h1; exact congrArg (pblk.map some :: ·) (ih h2)
      · exact congrArg ([none] :: ·) (ih h2)

lemma filter_false_eq_of_blksSkel_eq :
    ∀ {L M : List (Bool × List ℕ)}, blksSkel L = blksSkel M →
      L.filter (fun p => !p.1) = M.filter (fun p => !p.1)
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [blksSkel] at h
  | _ :: _, [], h => by simp [blksSkel] at h
  | (pb, pblk) :: L', (qb, qblk) :: M', h => by
    simp only [blksSkel, map_cons, cons.injEq] at h
    rcases h with ⟨h1, h2⟩
    have ih := filter_false_eq_of_blksSkel_eq h2
    cases pb <;> cases qb <;> simp_all

lemma mem_ascentTops_iff_Upre_ne {k : ℕ} {w U U_pre U_suf : List ℕ} {L1 L2 : List (Bool × List ℕ)}
    (hnd : w.Nodup) (hv : ValidBlks (k + 1) (L1 ++ (true, U) :: L2))
    (ha : Alt (L1 ++ (true, U) :: L2))
    (hw : w = flatBlks (L1 ++ (true, U) :: L2)) (hU : U = U_pre ++ k :: U_suf) :
    U_pre ≠ [] ↔ k ∈ ascentTops w := by
  have hw' : w = (flatBlks L1 ++ U_pre) ++ k :: (U_suf ++ flatBlks L2) := by
    rw [hw, hU]; simp [flatBlks, append_assoc]
  have hnd' : ((flatBlks L1 ++ U_pre) ++ k :: (U_suf ++ flatBlks L2)).Nodup := hw' ▸ hnd
  have hnk_left : k ∉ flatBlks L1 ++ U_pre := fun h =>
    (nodup_append.1 hnd').2.2 k h k (mem_cons_self ..) rfl
  have hnk_right : k ∉ U_suf ++ flatBlks L2 := (nodup_cons.1 (nodup_append.1 hnd').2.1).1
  have hU_lt : ∀ x ∈ U, x < k + 1 := fun x hx =>
    of_decide_eq_true ((hv (true, U) (by simp)).2 x hx)
  constructor
  · intro hne
    set x := U_pre.getLast hne
    have hx_pre : x ∈ U_pre := getLast_mem hne
    have hx_U : x ∈ U := by rw [hU]; exact mem_append_left _ hx_pre
    have hx_ne : x ≠ k := fun h => hnk_left (mem_append_right _ (h ▸ hx_pre))
    have hx_lt : x < k := by have := hU_lt x hx_U; omega
    refine ⟨x, ?_, hx_lt⟩
    rw [hw', infix_pair_append_cons]
    right; left
    exact ⟨by rw [getLast?_append_of_ne_nil _ hne, getLast?_eq_some_getLast hne], rfl⟩
  · rintro ⟨x, hinf, hxk⟩
    by_contra hnil
    subst hnil
    rw [hw', append_nil, infix_pair_append_cons] at hinf
    rcases hinf with h1 | ⟨hlast, _⟩ | h3
    · exact hnk_left (mem_append_left _ (h1.subset (by simp)))
    · -- x = (flatBlks L1).getLast; since Alt (L1 ++ (true, U) :: L2), L1 ends with (false, B), so x ≥ k + 1!
      cases hL1_rev : L1.reverse with
      | nil =>
        have : L1 = [] := by simpa using congrArg List.reverse hL1_rev
        subst this; simp [flatBlks] at hlast
      | cons last init_rev =>
        rcases last with ⟨lb, lblk⟩
        have hL1_eq : L1 = init_rev.reverse ++ [(lb, lblk)] := by
          simpa using congrArg List.reverse hL1_rev
        have hinf_L : [(lb, lblk), (true, U)] <:+: L1 ++ (true, U) :: L2 :=
          ⟨init_rev.reverse, L2, by simp [hL1_eq]⟩
        have hlb : lb = false := by
          have := alt_infix_ne ha hinf_L
          cases lb <;> simp_all
        subst hlb
        have hlblk_mem : (false, lblk) ∈ L1 ++ (true, U) :: L2 := by rw [hL1_eq]; simp
        have hlblk_ne : lblk ≠ [] := (hv (false, lblk) hlblk_mem).1
        have hflat_L1 : flatBlks L1 = flatBlks init_rev.reverse ++ lblk := by
          rw [hL1_eq]; simp [flatBlks]
        rw [hflat_L1, getLast?_append_of_ne_nil _ hlblk_ne] at hlast
        have hx_lblk : x ∈ lblk := getLast?_mem hlast
        have := (valid_mem_lt hv hlblk_mem hx_lblk).2 rfl
        omega
    · rcases infix_cons_iff.1 h3 with ⟨t, ht⟩ | htail
      · simp only [cons_append, cons.injEq] at ht
        omega
      · exact hnk_right (htail.subset (by simp))

lemma mem_descentTops_iff_Usuf_ne {k : ℕ} {w U U_pre U_suf : List ℕ} {L1 L2 : List (Bool × List ℕ)}
    (hnd : w.Nodup) (hv : ValidBlks (k + 1) (L1 ++ (true, U) :: L2))
    (ha : Alt (L1 ++ (true, U) :: L2))
    (hw : w = flatBlks (L1 ++ (true, U) :: L2)) (hU : U = U_pre ++ k :: U_suf) :
    U_suf ≠ [] ↔ k ∈ descentTops w := by
  have hw' : w = (flatBlks L1 ++ U_pre) ++ k :: (U_suf ++ flatBlks L2) := by
    rw [hw, hU]; simp [flatBlks, append_assoc]
  have hnd' : ((flatBlks L1 ++ U_pre) ++ k :: (U_suf ++ flatBlks L2)).Nodup := hw' ▸ hnd
  have hnk_left : k ∉ flatBlks L1 ++ U_pre := fun h =>
    (nodup_append.1 hnd').2.2 k h k (mem_cons_self ..) rfl
  have hnk_right : k ∉ U_suf ++ flatBlks L2 := (nodup_cons.1 (nodup_append.1 hnd').2.1).1
  have hU_lt : ∀ x ∈ U, x < k + 1 := fun x hx =>
    of_decide_eq_true ((hv (true, U) (by simp)).2 x hx)
  constructor
  · intro hne
    obtain ⟨y, yt, hy⟩ := exists_cons_of_ne_nil hne
    have hy_U : y ∈ U := by rw [hU, hy]; simp
    have hy_ne : y ≠ k := fun h => hnk_right (by rw [hy]; simp [h])
    have hy_lt : y < k := by have := hU_lt y hy_U; omega
    refine ⟨y, ?_, hy_lt⟩
    rw [hw', hy]
    exact ⟨flatBlks L1 ++ U_pre, yt ++ flatBlks L2, by simp [append_assoc]⟩
  · rintro ⟨y, hinf, hyk⟩
    by_contra hnil
    subst hnil
    rw [hw', nil_append, infix_pair_append_cons] at hinf
    rcases hinf with h1 | ⟨hlast, hky⟩ | h3
    · exact hnk_left (h1.subset (by simp))
    · omega
    · rcases infix_cons_iff.1 h3 with ⟨t, ht⟩ | htail
      · simp only [cons_append, cons.injEq] at ht
        cases hL2 : L2 with
        | nil => simp [flatBlks, hL2] at ht
        | cons q rest =>
          have hq1 : q.1 = false := by
            have hinf_L : [(true, U), q] <:+: L1 ++ (true, U) :: L2 := ⟨L1, rest, by simp [hL2]⟩
            have := alt_infix_ne ha hinf_L
            cases hq : q.1 <;> simp_all
          rcases q with ⟨qb, qblk⟩
          subst hq1
          have hq_mem : (false, qblk) ∈ L1 ++ (true, U) :: L2 := by rw [hL2]; simp
          obtain ⟨z, zt, hz⟩ := exists_cons_of_ne_nil (hv (false, qblk) hq_mem).1
          dsimp only at hz
          simp only [hL2, flatBlks, map_cons, flatten_cons, hz, cons_append, cons.injEq] at ht
          have hyz : y = z := ht.2.1
          subst hyz
          have := (valid_mem_lt hv hq_mem (x := y) (by simp [hz])).2 rfl
          omega
      · exact hnk_right (htail.subset (by simp))

lemma skel_k_of_split {k : ℕ} {w U U_pre U_suf : List ℕ} {L1 L2 : List (Bool × List ℕ)}
    (hnd : w.Nodup) (hv : ValidBlks (k + 1) (L1 ++ (true, U) :: L2))
    (ha : Alt (L1 ++ (true, U) :: L2))
    (hw : w = flatBlks (L1 ++ (true, U) :: L2)) (hU : U = U_pre ++ k :: U_suf) :
    skel k w =
      skel (k + 1) (flatBlks L1) ++
      (if U_pre = [] then [] else [none]) ++
      [some k] ++
      (if U_suf = [] then [] else [none]) ++
      skel (k + 1) (flatBlks L2) := by
  have hw' : w = flatBlks L1 ++ U_pre ++ k :: U_suf ++ flatBlks L2 := by
    rw [hw, hU]; simp [flatBlks, append_assoc]
  have hnd' : (flatBlks L1 ++ U_pre ++ k :: U_suf ++ flatBlks L2).Nodup := hw' ▸ hnd
  have hU_lt : ∀ x ∈ U, x < k + 1 := fun x hx => of_decide_eq_true ((hv (true, U) (by simp)).2 x hx)
  have hUpre_lt : ∀ x ∈ U_pre, x < k := fun x hx => by
    have h1 := hU_lt x (by rw [hU]; exact mem_append_left _ hx)
    have hne : x ≠ k := fun h => by
      have hndU : (U_pre ++ k :: U_suf).Nodup := by
        rw [← hU]
        exact (flatBlks_sub_of_mem_L (L := L1 ++ (true, U) :: L2) (by simp)).nodup (hw ▸ hnd)
      exact (nodup_append.1 hndU).2.2 x hx k (mem_cons_self ..) h
    omega
  have hUsuf_lt : ∀ x ∈ U_suf, x < k := fun x hx => by
    have h1 := hU_lt x (by rw [hU]; exact mem_append_right _ (mem_cons_of_mem _ hx))
    have hne : x ≠ k := fun h => by
      have hndU : (U_pre ++ k :: U_suf).Nodup := by
        rw [← hU]
        exact (flatBlks_sub_of_mem_L (L := L1 ++ (true, U) :: L2) (by simp)).nodup (hw ▸ hnd)
      exact (nodup_cons.1 (nodup_append.1 hndU).2.1).1 (h ▸ hx)
    omega
  -- Also k ∉ flatBlks L1 and k ∉ flatBlks L2, so skel k (flatBlks L1) = skel (k + 1) (flatBlks L1) and same for L2!
  have hk_nL1 : k ∉ flatBlks L1 := fun h => by
    have hnd1 := nodup_append.1 (show (flatBlks L1 ++ (U_pre ++ k :: U_suf ++ flatBlks L2)).Nodup by
      simpa [append_assoc] using hnd')
    exact hnd1.2.2 k h k (by simp) rfl
  have hk_nL2 : k ∉ flatBlks L2 := fun h => by
    have hnd2 := nodup_append.1 (show ((flatBlks L1 ++ U_pre ++ k :: U_suf) ++ flatBlks L2).Nodup from hnd')
    exact hnd2.2.2 k (by simp) k h rfl
  have hskel_eq_of_nk : ∀ {s : List ℕ}, k ∉ s → skel k s = skel (k + 1) s := by
    intro s hnk
    simp only [skel]
    congr 1
    apply map_congr_left
    intro x hx
    have hne : x ≠ k := fun h => hnk (h ▸ hx)
    by_cases h1 : k ≤ x
    · rw [if_pos h1, if_pos (by omega)]
    · rw [if_neg h1, if_neg (by omega)]
  -- Build the ValidBlks k / Alt list directly by replacing (true, U) with the k-blocks of U!
  -- Even simpler - use collapseNone directly on skel k (flatBlks L1) ++ ... ++ skel k (flatBlks L2)!
  -- Notice L1 ends with (false, _) (or is []) and L2 starts with (false, _) (or is []),
  -- so skel (k+1) (flatBlks L1) ends with some _ (or is []) and skel (k+1) (flatBlks L2) starts with some _ (or is [])!
  have hL1_ends_some : ∀ r, skel (k + 1) (flatBlks L1) ≠ r ++ [none] := by
    intro r heq
    have hL1_v : ValidBlks (k + 1) L1 := fun p hp => hv p (mem_append_left _ hp)
    have hL1_a : Alt L1 := by
      have : ∀ (M N : List (Bool × List ℕ)), Alt (M ++ N) → Alt M := by
        intro M N; induction M with
        | nil => intro _; trivial
        | cons a t ih =>
          intro h; cases t with
          | nil => trivial
          | cons _ _ => exact ⟨h.1, ih h.2⟩
      exact this L1 ((true, U) :: L2) ha
    cases hrev : L1.reverse with
    | nil =>
      have : L1 = [] := by simpa using congrArg List.reverse hrev
      subst this; simp [flatBlks, skel, collapseNone] at heq
    | cons last init_rev =>
      rcases last with ⟨lb, lblk⟩
      have hL1_eq : L1 = init_rev.reverse ++ [(lb, lblk)] := by simpa using congrArg List.reverse hrev
      have hlb : lb = false := by
        have := alt_infix_ne ha (⟨init_rev.reverse, L2, by simp [hL1_eq]⟩ : [(lb, lblk), (true, U)] <:+: _)
        cases lb <;> simp_all
      subst hlb
      rw [skel_flatBlks_eq hL1_v hL1_a, hL1_eq] at heq
      simp only [map_append, map_cons, map_nil, Bool.false_eq_true, ↓reduceIte, flatten_append,
        flatten_cons, flatten_nil, append_nil] at heq
      have hne : lblk ≠ [] := (hv (false, lblk) (by rw [hL1_eq]; simp)).1
      have hgl := congrArg List.getLast? heq
      rw [getLast?_append_of_ne_nil _ (by simp [hne]), getLast?_append_of_ne_nil _ (cons_ne_nil none []),
          getLast?_map, getLast?_eq_some_getLast hne] at hgl
      simp at hgl
  have hL2_starts_some : ∀ r, skel (k + 1) (flatBlks L2) ≠ none :: r := by
    intro r heq
    have hL2_v : ValidBlks (k + 1) L2 := fun p hp => hv p (mem_append_right _ (mem_cons_of_mem _ hp))
    have hL2_a : Alt L2 := by
      have : ∀ (M N : List (Bool × List ℕ)), Alt (M ++ N) → Alt N := by
        intro M N; induction M with
        | nil => exact id
        | cons a t ih =>
          intro h; cases t with
          | nil => cases N with | nil => trivial | cons _ _ => exact h.2
          | cons _ _ => exact ih h.2
      exact this (L1 ++ [(true, U)]) L2 (by simpa [append_assoc] using ha)
    cases hL2 : L2 with
    | nil => simp [hL2, flatBlks, skel, collapseNone] at heq
    | cons q rest =>
      have hq1 : q.1 = false := by
        have := alt_infix_ne ha (⟨L1, rest, by simp [hL2]⟩ : [(true, U), q] <:+: _)
        cases hq : q.1 <;> simp_all
      rcases q with ⟨qb, qblk⟩
      subst hq1
      rw [skel_flatBlks_eq hL2_v hL2_a, hL2] at heq
      obtain ⟨z, zt, hz⟩ := exists_cons_of_ne_nil (hv (false, qblk) (by rw [hL2]; simp)).1
      dsimp only at hz; simp [hz] at heq
  -- Now collapseNone (S1 ++ mid ++ S2) = S1 ++ mid ++ S2 whenever S1 is collapsed & doesn't end with none,
  -- mid is collapsed, and S2 is collapsed & doesn't start with none!
  have hcol_no_merge : ∀ (A B : List (Option ℕ)),
      collapseNone A = A → collapseNone B = B →
      (∀ r, A ≠ r ++ [none]) ∨ (∀ r, B ≠ none :: r) →
      collapseNone (A ++ B) = A ++ B := by
    intro A B hA hB hno
    induction A with
    | nil => simpa using hB
    | cons x t ih =>
      -- A = x  - - t is collapsed!
      have ht_col : collapseNone t = t := by
        cases t with
        | nil => rfl
        | cons y t' =>
          change consNone x (collapseNone (y :: t')) = x :: y :: t' at hA
          cases x with
          | some v => simp only [consNone, cons.injEq, true_and] at hA; exact hA
          | none =>
            cases hy : collapseNone (y :: t') with
            | nil => rw [hy] at hA; simp [consNone] at hA
            | cons z r' =>
              cases z with
              | none =>
                rw [hy] at hA
                simp only [consNone, cons.injEq, true_and] at hA
                exfalso
                have hlen : ∀ s : List (Option ℕ), (collapseNone s).length ≤ s.length := by
                  intro s; induction s with
                  | nil => simp [collapseNone]
                  | cons a s' ihs =>
                    simp only [collapseNone]
                    generalize collapseNone s' = rs at ihs ⊢
                    cases a with
                    | some v => simp [consNone]; omega
                    | none =>
                      cases rs with
                      | nil => simp [consNone]
                      | cons b s'' => cases b <;> simp [consNone] at ihs ⊢ <;> omega
                have h1 := hlen (y :: t')
                rw [hy, hA] at h1
                simp at h1
              | some v =>
                rw [hy] at hA
                simp only [consNone, cons.injEq, true_and] at hA
                exact congrArg₂ (· :: ·) hA.1 hA.2
      have hno_t : (∀ r, t ≠ r ++ [none]) ∨ (∀ r, B ≠ none :: r) := by
        rcases hno with h1 | h2
        · left; intro r hr; exact h1 (x :: r) (by simp [hr])
        · exact Or.inr h2
      have iht := ih ht_col hno_t
      simp only [cons_append, collapseNone, iht]
      cases x with
      | some v => rfl
      | none =>
        cases t with
        | nil =>
          -- A = [none], so left disjunct of hno fails, hence B doesn't start with none!
          rcases hno with h1 | h2
          · exact absurd rfl (h1 [])
          · cases B with
            | nil => rfl
            | cons b B' =>
              cases b with
              | none => exact absurd rfl (h2 B')
              | some v => rfl
        | cons y t' =>
          cases y with
          | none =>
            -- Impossible since collapseNone (none  - - none  - - t') ≠ none  - - none  - - t'!
            exfalso
            have : collapseNone (none :: none :: t') = none :: t' := by
              simp only [collapseNone] at ht_col ⊢
              rw [ht_col]; rfl
            rw [this] at hA
            have := congrArg List.length hA; simp at this
          | some v => rfl
  have hS1_col : collapseNone (skel (k + 1) (flatBlks L1)) = skel (k + 1) (flatBlks L1) := collapseNone_idem _
  have hS2_col : collapseNone (skel (k + 1) (flatBlks L2)) = skel (k + 1) (flatBlks L2) := collapseNone_idem _
  have hUpre_skel : skel k U_pre = if U_pre = [] then [] else [none] := by
    split_ifs with h
    · subst h; rfl
    · exact skel_all_lt h hUpre_lt
  have hUsuf_skel : skel k U_suf = if U_suf = [] then [] else [none] := by
    split_ifs with h
    · subst h; rfl
    · exact skel_all_lt h hUsuf_lt
  have hk_skel : skel k [k] = [some k] := by simp [skel, collapseNone, consNone]
  have hmid_col : collapseNone ((if U_pre = [] then [] else [none]) ++ [some k] ++
      (if U_suf = [] then [] else [none])) =
      (if U_pre = [] then [] else [none]) ++ [some k] ++ (if U_suf = [] then [] else [none]) := by
    split_ifs <;> rfl
  have hw_app : w = flatBlks L1 ++ (U_pre ++ [k] ++ U_suf) ++ flatBlks L2 := by
    rw [hw']; simp [append_assoc]
  rw [hw_app, skel_append_eq, skel_append_eq, skel_append_eq, skel_append_eq]
  rw [hskel_eq_of_nk hk_nL1, hskel_eq_of_nk hk_nL2, hUpre_skel, hk_skel, hUsuf_skel]
  have h1 : collapseNone ((if U_pre = [] then [] else [none]) ++ [some k]) =
      (if U_pre = [] then [] else [none]) ++ [some k] := by split_ifs <;> rfl
  rw [h1, hmid_col, hcol_no_merge _ _ hS1_col hmid_col (Or.inl hL1_ends_some)]
  have hS1mid_col : collapseNone (skel (k + 1) (flatBlks L1) ++
      ((if U_pre = [] then [] else [none]) ++ [some k] ++ (if U_suf = [] then [] else [none]))) =
      skel (k + 1) (flatBlks L1) ++
      ((if U_pre = [] then [] else [none]) ++ [some k] ++ (if U_suf = [] then [] else [none])) :=
    hcol_no_merge _ _ hS1_col hmid_col (Or.inl hL1_ends_some)
  rw [hcol_no_merge _ _ hS1mid_col hS2_col (Or.inr hL2_starts_some)]
  simp [append_assoc]

lemma list_max_mem : ∀ {s : List ℕ}, s ≠ [] → ∃ M ∈ s, ∀ x ∈ s, x ≤ M
  | [], h => absurd rfl h
  | [a], _ => ⟨a, mem_cons_self .., fun x hx => by simp at hx; omega⟩
  | a :: b :: t, _ => by
    obtain ⟨M, hM, hle⟩ := list_max_mem (s := b :: t) (cons_ne_nil b t)
    by_cases h : a ≤ M
    · exact ⟨M, mem_cons_of_mem a hM, fun x hx => (mem_cons.1 hx).elim (fun h' => h' ▸ h) (hle x)⟩
    · exact ⟨a, mem_cons_self .., fun x hx => (mem_cons.1 hx).elim (fun h' => h' ▸ le_rfl)
        (fun hx' => le_trans (hle x hx') (by omega))⟩

lemma runOp_inv_gen {n : ℕ} {asc : Bool} {w : List ℕ}
    (hp : w.Perm (range' 1 n)) (hno0 : ∀ j, NoPatAt (!asc) j w) :
    runOp (!asc) n (runOp asc n w) = w := by
  have hnd : w.Nodup := hp.nodup_iff.2 nodup_range'
  have hbd : ∀ x ∈ w, 1 ≤ x ∧ x ≤ n := fun x hx => mem_range'_one (hp.subset hx)
  have hcomp0 : ∀ j, BlkComp (smallBlksAt j w) := fun j =>
    blkComp_of_pairwise_blkOrd ((noPatAt_iff_pairwise hnd).1 (hno0 j))
  set q := runOp asc n w
  have hnd_q : q.Nodup := (runOp_perm asc n w).nodup_iff.2 hnd
  have hbd_q : ∀ x ∈ q, x ≤ n := fun x hx => (hbd x ((runOp_perm asc n w).subset hx)).2
  have hcomp_q : ∀ j, BlkComp (smallBlksAt j q) := fun j => by
    have hinv0 := (runRange_inv (asc := asc) hnd (fun x hx => (hbd x hx).2) hcomp0 0 (Nat.zero_le n)).1
    rw [runRange_zero] at hinv0
    cases j with
    | zero =>
      simp only [smallBlksAt]
      cases hsp : splitAtVal 0 q with
      | none => simp [BlkComp]
      | some ps =>
        have h0 : smallBlks (splitBlocks 0 ps.2) = [] := by
          obtain ⟨hv0, _, _⟩ := splitBlocks_spec 0 ps.2
          rw [eq_nil_iff_forall_not_mem]
          intro U hU
          simp only [smallBlks, mem_map, mem_filter] at hU
          obtain ⟨p, ⟨hp', hp1⟩, rfl⟩ := hU
          obtain ⟨x, xt, hx⟩ := exists_cons_of_ne_nil (hv0 p hp').1
          have := (valid_mem_lt hv0 hp' (show x ∈ p.2 by simp [hx])).1 hp1
          omega
        simp [h0, BlkComp]
    | succ j' =>
      exact blkComp_of_pairwise_blkOrd ((noPatAt_iff_pairwise hnd_q).1 (hinv0 (j' + 1) (Nat.zero_lt_succ j')))
  -- Handle n = 0 separately!
  cases n with
  | zero =>
    simp only [q, runOp]
  | succ n' =>
    -- Prove by descending induction on k (1 ≤ k ≤ n'+1) that skel k (runRange (!asc) (n'+1) k q) = skel k w!
    have hskel_ind : ∀ k, 1 ≤ k → k ≤ n' + 1 →
        skel k (runRange (!asc) (n' + 1) k q) = skel k w := by
      intro k hk1 hkn
      obtain ⟨d, hd⟩ : ∃ d, k + d = n' + 1 := ⟨n' + 1 - k, by omega⟩
      induction d generalizing k with
      | zero =>
        have hkn' : k = n' + 1 := by omega
        subst hkn'
        rw [runRange_self]
        exact skel_runOp_le le_rfl asc w
      | succ d ih =>
        have hklt : k < n' + 1 := by omega
        have hprev := ih (k + 1) (by omega) (by omega) (by omega)
        set σ := runRange (!asc) (n' + 1) k q
        have hσ_step : σ = blockOp (k + 1) (!asc) (runRange (!asc) (n' + 1) (k + 1) q) :=
          runRange_step_down (!asc) hklt q
        have hskel_k1 : skel (k + 1) σ = skel (k + 1) w := by
          rw [hσ_step, skel_blockOp_le le_rfl]; exact hprev
        have hperm_σ : σ.Perm w := (runRange_perm (!asc) (n' + 1) k q).trans (runOp_perm asc (n' + 1) w)
        have hnd_σ : σ.Nodup := hperm_σ.nodup_iff.2 hnd
        have hstats_q := runOp_stats (asc := asc) (m := n' + 1) hnd
        have hstats_σ := runRange_stats (asc := !asc) (n := n' + 1) (m := k) hnd_q
        have hDT_eq : descentTops σ = descentTops w := hstats_σ.1.trans hstats_q.1
        have hAT_eq : ascentTops σ = ascentTops w := hstats_σ.2.2.trans hstats_q.2.2
        have hno_σ : ∀ j, k < j → NoPatAt (!asc) j σ :=
          (runRange_inv (asc := !asc) hnd_q hbd_q hcomp_q k (by omega)).1
        -- Split splitBlocks (k + 1) w and splitBlocks (k + 1) σ at k!
        have hk_w : k ∈ w := hp.symm.subset (mem_range'.2 ⟨k - 1, by omega, by omega⟩)
        have hk_σ : k ∈ σ := hperm_σ.symm.subset hk_w
        set Lw := splitBlocks (k + 1) w
        set Lσ := splitBlocks (k + 1) σ
        obtain ⟨hvw, haw, hfw⟩ := splitBlocks_spec (k + 1) w
        obtain ⟨hvσ, haσ, hfσ⟩ := splitBlocks_spec (k + 1) σ
        change ValidBlks (k + 1) Lw at hvw; change Alt Lw at haw; change flatBlks Lw = w at hfw
        change ValidBlks (k + 1) Lσ at hvσ; change Alt Lσ at haσ; change flatBlks Lσ = σ at hfσ
        have hbs_eq : blksSkel Lσ = blksSkel Lw :=
          blksSkel_eq_of_skel_eq hvσ haσ hvw haw (by rw [hfσ, hfw]; exact hskel_k1)
        obtain ⟨pUw, hpUw, hk_Uw⟩ := mem_flatBlks_iff.1 (show k ∈ flatBlks Lw by rwa [hfw])
        have hpUw_t : pUw.1 = true := by
          have := (hvw pUw hpUw).2 k hk_Uw; rw [decide_eq_true (by omega)] at this; exact this.symm
        rcases pUw with ⟨_, Uw⟩; subst hpUw_t
        obtain ⟨Lw1, Lw2, hLw_eq⟩ := append_of_mem hpUw
        obtain ⟨pUσ, hpUσ, hk_Uσ⟩ := mem_flatBlks_iff.1 (show k ∈ flatBlks Lσ by rwa [hfσ])
        have hpUσ_t : pUσ.1 = true := by
          have := (hvσ pUσ hpUσ).2 k hk_Uσ; rw [decide_eq_true (by omega)] at this; exact this.symm
        rcases pUσ with ⟨_, Uσ⟩; subst hpUσ_t
        obtain ⟨Lσ1, Lσ2, hLσ_eq⟩ := append_of_mem hpUσ
        -- Key claim - Lw1.length = Lσ1.length!
        have hlen_eq : Lw1.length = Lσ1.length := by
          by_contra hne_len
          rcases lt_or_gt_of_ne hne_len with hlt_len | hgt_len
          · -- Branch 1: Lw1.length < Lσ1.length!
            -- Split Lσ1 = Lσ1a ++ (true, Vσ)  - - midσ where Lσ1a.length = Lw1.length!
            have hidx_lt : Lw1.length < Lσ1.length := hlt_len
            set Lσ1a := Lσ1.take Lw1.length
            set tailσ := Lσ1.drop Lw1.length
            have hLσ1_sp : Lσ1 = Lσ1a ++ tailσ := (take_append_drop Lw1.length Lσ1).symm
            have htailσ_ne : tailσ ≠ [] := by intro h; have := congrArg List.length h; simp [tailσ] at this; omega
            obtain ⟨qV, midσ, htailσ_eq⟩ := exists_cons_of_ne_nil htailσ_ne
            have hLσ1a_len : Lσ1a.length = Lw1.length := length_take_of_le (le_of_lt hidx_lt)
            -- Compare blksSkel at Lw1.length - qV.1 = true!
            have hbs_sp : blksSkel Lσ1a ++ blksSkel (qV :: midσ) ++ none :: blksSkel Lσ2 =
                blksSkel Lw1 ++ none :: blksSkel Lw2 := by
              have h1 := hbs_eq
              rw [hLσ_eq, hLw_eq, hLσ1_sp, htailσ_eq] at h1
              simpa [blksSkel, append_assoc] using h1
            have hbs_pref : blksSkel Lσ1a = blksSkel Lw1 := by
              have h1 := congrArg (List.take Lw1.length) hbs_sp
              have hlen1 : (blksSkel Lσ1a).length = Lw1.length := by simp [blksSkel, hLσ1a_len]
              have hlen2 : (blksSkel Lw1).length = Lw1.length := by simp [blksSkel]
              rw [append_assoc, take_append_of_le_length (le_of_eq hlen1.symm),
                  take_append_of_le_length (le_of_eq hlen2.symm),
                  take_of_length_le (le_of_eq hlen1), take_of_length_le (le_of_eq hlen2)] at h1
              exact h1
            have hbs_rest : blksSkel (qV :: midσ) ++ none :: blksSkel Lσ2 = none :: blksSkel Lw2 := by
              rw [append_assoc, hbs_pref] at hbs_sp
              exact append_cancel_left hbs_sp
            have hqV_t : qV.1 = true := by
              rcases qV with ⟨qb, qblk⟩
              cases qb
              · simp [blksSkel] at hbs_rest
              · rfl
            rcases qV with ⟨_, Vσ⟩; subst hqV_t
            -- Also split Lw2 = midw ++ (true, Vw)  - - Lw2b with midw.length = midσ.length!
            have hbs_mid_full : blksSkel midσ ++ none :: blksSkel Lσ2 = blksSkel Lw2 := by
              simpa [blksSkel] using hbs_rest
            set midw := Lw2.take midσ.length
            set tailw := Lw2.drop midσ.length
            have hLw2_sp : Lw2 = midw ++ tailw := (take_append_drop midσ.length Lw2).symm
            have hmid_le : midσ.length < Lw2.length := by
              have := congrArg List.length hbs_mid_full; simp [blksSkel] at this; omega
            have htailw_ne : tailw ≠ [] := by intro h; have := congrArg List.length h; simp [tailw] at this; omega
            obtain ⟨qVw, Lw2b, htailw_eq⟩ := exists_cons_of_ne_nil htailw_ne
            have hmidw_len : midw.length = midσ.length := length_take_of_le (le_of_lt hmid_le)
            have hbs_mid : blksSkel midσ = blksSkel midw := by
              have h1 := congrArg (List.take midσ.length) hbs_mid_full
              rw [hLw2_sp] at h1
              have hl1 : (blksSkel midσ).length = midσ.length := by simp [blksSkel]
              have hl2 : (blksSkel midw).length = midσ.length := by simp [blksSkel, hmidw_len]
              rw [take_append_of_le_length (le_of_eq hl1.symm),
                  show blksSkel (midw ++ tailw) = blksSkel midw ++ blksSkel tailw by simp [blksSkel],
                  take_append_of_le_length (le_of_eq hl2.symm),
                  take_of_length_le (le_of_eq hl1), take_of_length_le (le_of_eq hl2)] at h1
              exact h1
            have hqVw_t : qVw.1 = true := by
              rw [hLw2_sp, htailw_eq, show blksSkel (midw ++ qVw :: Lw2b) = blksSkel midw ++ blksSkel (qVw :: Lw2b) by simp [blksSkel],
                  ← hbs_mid] at hbs_mid_full
              have h2 := append_cancel_left hbs_mid_full
              rcases qVw with ⟨qb, qblk⟩
              cases qb
              · simp [blksSkel] at h2
              · rfl
            rcases qVw with ⟨_, Vw⟩; subst hqVw_t
            -- Since Alt Lσ holds, midσ ≠ [] and starts with (false, B0)!
            have hmidσ_ne : midσ ≠ [] := by
              rintro rfl
              have hinf : [(true, Vσ), (true, Uσ)] <:+: Lσ :=
                ⟨Lσ1a, Lσ2, by simp [hLσ_eq, hLσ1_sp, htailσ_eq]⟩
              exact alt_infix_ne haσ hinf rfl
            obtain ⟨qB0, midσ', hmidσ_eq⟩ := exists_cons_of_ne_nil hmidσ_ne
            have hqB0_f : qB0.1 = false := by
              have hinf : [(true, Vσ), qB0] <:+: Lσ :=
                ⟨Lσ1a, midσ' ++ (true, Uσ) :: Lσ2, by simp [hLσ_eq, hLσ1_sp, htailσ_eq, hmidσ_eq, append_assoc]⟩
              have := alt_infix_ne haσ hinf; cases hq : qB0.1 <;> simp_all
            rcases qB0 with ⟨_, B0⟩; subst hqB0_f
            -- Collect all false-block elements in midσ (= false-block elements in midw)!
            set midF := flatBlks (midσ.filter (fun p => !p.1))
            have hmidF_eq : flatBlks (midw.filter (fun p => !p.1)) = midF := by
              simp [midF, filter_false_eq_of_blksSkel_eq hbs_mid]
            have hB0_ne : B0 ≠ [] := (hvσ (false, B0) (by
              rw [hLσ_eq, hLσ1_sp, htailσ_eq, hmidσ_eq]; simp)).1
            have hmidF_ne : midF ≠ [] := by
              simp only [midF, hmidσ_eq, filter_cons, Bool.not_false, ↓reduceIte, flatBlks, map_cons, flatten_cons]
              exact append_ne_nil_of_left_ne_nil hB0_ne _
            obtain ⟨M, hM_midF, hM_max⟩ := list_max_mem hmidF_ne
            have hM_gt_k : k < M := by
              obtain ⟨p, hp, hMp⟩ := mem_flatBlks_iff.1 hM_midF
              have ⟨hp_m, hp_f⟩ := mem_filter.1 hp
              have hp_Lσ : p ∈ Lσ := by rw [hLσ_eq, hLσ1_sp, htailσ_eq]; simp [hp_m]
              have hp1 : p.1 = false := by cases h : p.1 <;> simp_all
              have := (valid_mem_lt hvσ hp_Lσ hMp).2 hp1; omega
            have hM_in_midσ : M ∈ flatBlks midσ := by
              obtain ⟨p, hp, hMp⟩ := mem_flatBlks_iff.1 hM_midF
              exact mem_flatBlks_iff.2 ⟨p, (mem_filter.1 hp).1, hMp⟩
            have hM_in_midw : M ∈ flatBlks midw := by
              rw [← hmidF_eq] at hM_midF
              obtain ⟨p, hp, hMp⟩ := mem_flatBlks_iff.1 hM_midF
              exact mem_flatBlks_iff.2 ⟨p, (mem_filter.1 hp).1, hMp⟩
            -- Split on whether some element x ∈ flatBlks (Lw1.filter (! ·.1)) has x < M!
            set prefF := flatBlks (Lw1.filter (fun p => !p.1))
            have hprefF_eq : flatBlks (Lσ1a.filter (fun p => !p.1)) = prefF := by
              simp [prefF, filter_false_eq_of_blksSkel_eq hbs_pref]
            by_cases hex : ∃ x ∈ prefF, x < M
            · -- Subcase 1a: x ∈ prefF with k < x < M!
              obtain ⟨x, hx_prefF, hxM⟩ := hex
              have hx_gt_k : k < x := by
                obtain ⟨p, hp, hxp⟩ := mem_flatBlks_iff.1 hx_prefF
                have ⟨hp_l, hp_f⟩ := mem_filter.1 hp
                have hp_Lw : p ∈ Lw := by rw [hLw_eq]; exact mem_append_left _ hp_l
                have hp1 : p.1 = false := by cases h : p.1 <;> simp_all
                have := (valid_mem_lt hvw hp_Lw hxp).2 hp1; omega
              cases hasc : asc
              · -- asc = false, !asc = true (no 3241 in w): build [x, k, M, a] <+ w with a ∈ Vw!
                obtain ⟨a, at', ha_eq⟩ := exists_cons_of_ne_nil (hvw (true, Vw) (by
                  rw [hLw_eq, hLw2_sp, htailw_eq]; simp)).1
                dsimp only at ha_eq
                have haVw : a ∈ Vw := by simp [ha_eq]
                have ha_lt_k : a < k := by
                  have ha_le : a < k + 1 := (valid_mem_lt hvw (p := (true, Vw)) (by rw [hLw_eq, hLw2_sp, htailw_eq]; simp) haVw).1 rfl
                  have ha_ne : a ≠ k := fun h => by
                    have hnd_w' : (flatBlks Lw1 ++ Uw ++ flatBlks midw ++ Vw ++ flatBlks Lw2b).Nodup := by
                      have h1 : flatBlks Lw = flatBlks Lw1 ++ Uw ++ flatBlks midw ++ Vw ++ flatBlks Lw2b := by
                        rw [hLw_eq, hLw2_sp, htailw_eq]; simp [flatBlks, append_assoc]
                      rw [← h1, hfw]; exact hnd
                    have h1 := nodup_append.1 (nodup_append.1 hnd_w').1
                    exact h1.2.2 k (by simp [hk_Uw]) k (h ▸ haVw) rfl
                  omega
                have hx_Lw1 : x ∈ flatBlks Lw1 := by
                  obtain ⟨p, hp, hxp⟩ := mem_flatBlks_iff.1 hx_prefF
                  exact mem_flatBlks_iff.2 ⟨p, (mem_filter.1 hp).1, hxp⟩
                have hsub4 : [x, k, M, a] <+ w := by
                  rw [← hfw, hLw_eq, hLw2_sp, htailw_eq]
                  have hf1 : flatBlks (Lw1 ++ (true, Uw) :: (midw ++ (true, Vw) :: Lw2b)) =
                      flatBlks Lw1 ++ Uw ++ flatBlks midw ++ Vw ++ flatBlks Lw2b := by
                    simp [flatBlks, append_assoc]
                  rw [hf1]
                  exact ((((singleton_sublist.2 hx_Lw1).append (singleton_sublist.2 hk_Uw)).append
                    (singleton_sublist.2 hM_in_midw)).append (singleton_sublist.2 haVw)).trans
                    (sublist_append_left _ _)
                have hno_x := hno0 x k M a hsub4 hx_gt_k hxM (lt_trans ha_lt_k hx_gt_k)
                simp [hasc] at hno_x
                omega
              · -- asc = true, !asc = false (no 3142 in σ at x > k): build [x, a, M, k] <+ σ with a ∈ Vσ!
                obtain ⟨a, at', ha_eq⟩ := exists_cons_of_ne_nil (hvσ (true, Vσ) (by
                  rw [hLσ_eq, hLσ1_sp, htailσ_eq]; simp)).1
                dsimp only at ha_eq
                have haVσ : a ∈ Vσ := by simp [ha_eq]
                have ha_lt_k : a < k := by
                  have ha_le : a < k + 1 := (valid_mem_lt hvσ (p := (true, Vσ)) (by rw [hLσ_eq, hLσ1_sp, htailσ_eq]; simp) haVσ).1 rfl
                  have ha_ne : a ≠ k := fun h => by
                    have hnd_σ' : (flatBlks Lσ1a ++ Vσ ++ flatBlks midσ ++ Uσ ++ flatBlks Lσ2).Nodup := by
                      have h1 : flatBlks Lσ = flatBlks Lσ1a ++ Vσ ++ flatBlks midσ ++ Uσ ++ flatBlks Lσ2 := by
                        rw [hLσ_eq, hLσ1_sp, htailσ_eq]; simp [flatBlks, append_assoc]
                      rw [← h1, hfσ]; exact hnd_σ
                    have h1 := nodup_append.1 (nodup_append.1 hnd_σ').1
                    exact h1.2.2 k (by simp [h ▸ haVσ]) k hk_Uσ rfl
                  omega
                have hx_Lσ1a : x ∈ flatBlks Lσ1a := by
                  rw [← hprefF_eq] at hx_prefF
                  obtain ⟨p, hp, hxp⟩ := mem_flatBlks_iff.1 hx_prefF
                  exact mem_flatBlks_iff.2 ⟨p, (mem_filter.1 hp).1, hxp⟩
                have hsub4 : [x, a, M, k] <+ σ := by
                  rw [← hfσ, hLσ_eq, hLσ1_sp, htailσ_eq]
                  have hf1 : flatBlks (Lσ1a ++ (true, Vσ) :: midσ ++ (true, Uσ) :: Lσ2) =
                      flatBlks Lσ1a ++ Vσ ++ flatBlks midσ ++ Uσ ++ flatBlks Lσ2 := by
                    simp [flatBlks, append_assoc]
                  rw [hf1]
                  exact ((((singleton_sublist.2 hx_Lσ1a).append (singleton_sublist.2 haVσ)).append
                    (singleton_sublist.2 hM_in_midσ)).append (singleton_sublist.2 hk_Uσ)).trans
                    (sublist_append_left _ _)
                have hno_x := hno_σ x hx_gt_k a M k hsub4 (lt_trans ha_lt_k hx_gt_k) hxM hx_gt_k
                simp [hasc] at hno_x
                omega
            · -- Subcase 1b: ∀ x ∈ prefF, M ≤ x (hence M < x by Nodup)! Use P1 k M w!
              simp only [not_exists, not_and, not_lt] at hex
              have hP1_w : P1 k M w := by
                have hf1 : w = flatBlks Lw1 ++ Uw ++ flatBlks midw ++ (Vw ++ flatBlks Lw2b) := by
                  rw [← hfw, hLw_eq, hLw2_sp, htailw_eq]; simp [flatBlks, append_assoc]
                have hnd_sp : (flatBlks Lw1 ++ Uw ++ flatBlks midw ++ (Vw ++ flatBlks Lw2b)).Nodup := hf1 ▸ hnd
                refine ⟨?_, ?_, ?_⟩
                · rw [hf1]
                  have hf2 : flatBlks Lw1 ++ Uw ++ flatBlks midw ++ (Vw ++ flatBlks Lw2b) =
                      (flatBlks Lw1 ++ (Uw ++ flatBlks midw)) ++ (Vw ++ flatBlks Lw2b) := by simp [append_assoc]
                  rw [hf2]
                  exact (((singleton_sublist.2 hk_Uw).append (singleton_sublist.2 hM_in_midw)).trans
                    (sublist_append_right (flatBlks Lw1) _)).trans (sublist_append_left _ _)
                · intro y hy hsub3
                  -- In w = flatBlks Lw1 ++ Uw ++ flatBlks midw ++ (Vw ++ flatBlks Lw2b),
                  -- k ∈ Uw and M ∈ flatBlks midw, so y must lie in Uw ++ flatBlks midw!
                  rw [hf1] at hsub3
                  have hk_nL1 : k ∉ flatBlks Lw1 := fun h =>
                    (nodup_append.1 (nodup_append.1 (nodup_append.1 hnd_sp).1).1).2.2 k h k hk_Uw rfl
                  have hM_nR : M ∉ Vw ++ flatBlks Lw2b := fun h =>
                    (nodup_append.1 hnd_sp).2.2 M (mem_append_right _ hM_in_midw) M h rfl
                  have hy_mid : y ∈ Uw ++ flatBlks midw := by
                    have hf2 : flatBlks Lw1 ++ Uw ++ flatBlks midw ++ (Vw ++ flatBlks Lw2b) =
                        flatBlks Lw1 ++ (Uw ++ flatBlks midw) ++ (Vw ++ flatBlks Lw2b) := by simp [append_assoc]
                    rw [hf2, append_assoc, sublist_append_iff] at hsub3
                    obtain ⟨l1, l2, heq, h1, h2⟩ := hsub3
                    rcases split3_eq heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · rw [sublist_append_iff] at h2
                      obtain ⟨r1, r2, heq2, hr1, hr2⟩ := h2
                      rcases split3_eq heq2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                      · exact absurd (hr2.subset (by simp)) hM_nR
                      · exact absurd (hr2.subset (by simp)) hM_nR
                      · exact absurd (singleton_sublist.1 hr2) hM_nR
                      · exact hr1.subset (by simp)
                    · exact absurd (singleton_sublist.1 h1) hk_nL1
                    · exact absurd (h1.subset (by simp)) hk_nL1
                    · exact absurd (h1.subset (by simp)) hk_nL1
                  rcases mem_append.1 hy_mid with hy_U | hy_mw
                  · have := (valid_mem_lt hvw (p := (true, Uw)) (by rw [hLw_eq]; simp) hy_U).1 rfl; omega
                  · obtain ⟨p, hp, hyp⟩ := mem_flatBlks_iff.1 hy_mw
                    have hp_Lw : p ∈ Lw := by rw [hLw_eq, hLw2_sp]; exact mem_append_right _ (mem_cons_of_mem _ (mem_append_left _ hp))
                    cases hp1 : p.1
                    · have hy_midF : y ∈ midF := by
                        rw [← hmidF_eq]
                        exact mem_flatBlks_iff.2 ⟨p, mem_filter.2 ⟨hp, by simp [hp1]⟩, hyp⟩
                      have := hM_max y hy_midF; omega
                    · have := (valid_mem_lt hvw hp_Lw hyp).1 hp1; omega
                · intro x hkx hxM hxk
                  rw [hf1] at hxk
                  have hk_nR : k ∉ flatBlks midw ++ (Vw ++ flatBlks Lw2b) := fun h => by
                    have hnd2 := nodup_append.1 (show ((flatBlks Lw1 ++ Uw) ++ (flatBlks midw ++ (Vw ++ flatBlks Lw2b))).Nodup by
                      simpa [append_assoc] using hnd_sp)
                    exact hnd2.2.2 k (mem_append_right _ hk_Uw) k h rfl
                  have hx_L1U : x ∈ flatBlks Lw1 ++ Uw := by
                    have hf2 : flatBlks Lw1 ++ Uw ++ flatBlks midw ++ (Vw ++ flatBlks Lw2b) =
                        (flatBlks Lw1 ++ Uw) ++ (flatBlks midw ++ (Vw ++ flatBlks Lw2b)) := by simp [append_assoc]
                    rw [hf2, sublist_append_iff] at hxk
                    obtain ⟨l1, l2, heq, h1, h2⟩ := hxk
                    rcases split2_eq heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · exact absurd (h2.subset (by simp)) hk_nR
                    · exact absurd (singleton_sublist.1 h2) hk_nR
                    · exact h1.subset (by simp)
                  rcases mem_append.1 hx_L1U with hx_L1 | hx_U
                  · obtain ⟨p, hp, hxp⟩ := mem_flatBlks_iff.1 hx_L1
                    have hp_Lw : p ∈ Lw := by rw [hLw_eq]; exact mem_append_left _ hp
                    cases hp1 : p.1
                    · have hx_pF : x ∈ prefF := mem_flatBlks_iff.2 ⟨p, mem_filter.2 ⟨hp, by simp [hp1]⟩, hxp⟩
                      have := hex x hx_pF; omega
                    · have := (valid_mem_lt hvw hp_Lw hxp).1 hp1; omega
                  · have := (valid_mem_lt hvw (p := (true, Uw)) (by rw [hLw_eq]; simp) hx_U).1 rfl; omega
              -- Transfer P1 k M from w → q → σ!
              have hP1_q : P1 k M q := by
                rw [show q = runRange asc (n' + 1) 0 w from (runRange_zero asc (n' + 1) w).symm]
                exact P1_runRange hnd (fun x hx => (hbd x hx).2) hcomp0 hM_gt_k (Nat.zero_le _) hP1_w
              have hP1_σ : P1 k M σ :=
                P1_runRange hnd_q hbd_q hcomp_q hM_gt_k (by omega) hP1_q
              -- Contradiction - in σ, [M, k] <+ σ!
              have hMk_σ : [M, k] <+ σ := by
                rw [← hfσ, hLσ_eq, hLσ1_sp, htailσ_eq]
                have hf1 : flatBlks (Lσ1a ++ (true, Vσ) :: midσ ++ (true, Uσ) :: Lσ2) =
                    (flatBlks Lσ1a ++ Vσ) ++ (flatBlks midσ ++ Uσ) ++ flatBlks Lσ2 := by
                  simp [flatBlks, append_assoc]
                rw [hf1]
                exact (((singleton_sublist.2 hM_in_midσ).append (singleton_sublist.2 hk_Uσ)).trans
                  (sublist_append_right _ _)).trans (sublist_append_left _ _)
              exact nodup_not_both_sub hnd_σ (by omega) hP1_σ.1 hMk_σ
          · -- Branch 2: Lσ1.length < Lw1.length!
            have hidx_lt : Lσ1.length < Lw1.length := hgt_len
            set Lw1a := Lw1.take Lσ1.length
            set tailw := Lw1.drop Lσ1.length
            have hLw1_sp : Lw1 = Lw1a ++ tailw := (take_append_drop Lσ1.length Lw1).symm
            have htailw_ne : tailw ≠ [] := by intro h; have := congrArg List.length h; simp [tailw] at this; omega
            obtain ⟨qVw, midw, htailw_eq⟩ := exists_cons_of_ne_nil htailw_ne
            have hLw1a_len : Lw1a.length = Lσ1.length := length_take_of_le (le_of_lt hidx_lt)
            have hbs_sp : blksSkel Lw1a ++ blksSkel (qVw :: midw) ++ none :: blksSkel Lw2 =
                blksSkel Lσ1 ++ none :: blksSkel Lσ2 := by
              have h1 := hbs_eq.symm
              rw [hLw_eq, hLσ_eq, hLw1_sp, htailw_eq] at h1
              simpa [blksSkel, append_assoc] using h1
            have hbs_pref : blksSkel Lw1a = blksSkel Lσ1 := by
              have h1 := congrArg (List.take Lσ1.length) hbs_sp
              have hlen1 : (blksSkel Lw1a).length = Lσ1.length := by simp [blksSkel, hLw1a_len]
              have hlen2 : (blksSkel Lσ1).length = Lσ1.length := by simp [blksSkel]
              rw [append_assoc, take_append_of_le_length (le_of_eq hlen1.symm),
                  take_append_of_le_length (le_of_eq hlen2.symm),
                  take_of_length_le (le_of_eq hlen1), take_of_length_le (le_of_eq hlen2)] at h1
              exact h1
            have hbs_rest : blksSkel (qVw :: midw) ++ none :: blksSkel Lw2 = none :: blksSkel Lσ2 := by
              rw [append_assoc, hbs_pref] at hbs_sp
              exact append_cancel_left hbs_sp
            have hqVw_t : qVw.1 = true := by
              rcases qVw with ⟨qb, qblk⟩
              cases qb
              · simp [blksSkel] at hbs_rest
              · rfl
            rcases qVw with ⟨_, Vw⟩; subst hqVw_t
            have hbs_mid_full : blksSkel midw ++ none :: blksSkel Lw2 = blksSkel Lσ2 := by
              simpa [blksSkel] using hbs_rest
            set midσ := Lσ2.take midw.length
            set tailσ := Lσ2.drop midw.length
            have hLσ2_sp : Lσ2 = midσ ++ tailσ := (take_append_drop midw.length Lσ2).symm
            have hmid_le : midw.length < Lσ2.length := by
              have := congrArg List.length hbs_mid_full; simp [blksSkel] at this; omega
            have htailσ_ne : tailσ ≠ [] := by intro h; have := congrArg List.length h; simp [tailσ] at this; omega
            obtain ⟨qVσ, Lσ2b, htailσ_eq⟩ := exists_cons_of_ne_nil htailσ_ne
            have hmidσ_len : midσ.length = midw.length := length_take_of_le (le_of_lt hmid_le)
            have hbs_mid : blksSkel midw = blksSkel midσ := by
              have h1 := congrArg (List.take midw.length) hbs_mid_full
              rw [hLσ2_sp] at h1
              have hl1 : (blksSkel midw).length = midw.length := by simp [blksSkel]
              have hl2 : (blksSkel midσ).length = midw.length := by simp [blksSkel, hmidσ_len]
              rw [take_append_of_le_length (le_of_eq hl1.symm),
                  show blksSkel (midσ ++ tailσ) = blksSkel midσ ++ blksSkel tailσ by simp [blksSkel],
                  take_append_of_le_length (le_of_eq hl2.symm),
                  take_of_length_le (le_of_eq hl1), take_of_length_le (le_of_eq hl2)] at h1
              exact h1
            have hqVσ_t : qVσ.1 = true := by
              rw [hLσ2_sp, htailσ_eq, show blksSkel (midσ ++ qVσ :: Lσ2b) = blksSkel midσ ++ blksSkel (qVσ :: Lσ2b) by simp [blksSkel],
                  ← hbs_mid] at hbs_mid_full
              have h2 := append_cancel_left hbs_mid_full
              rcases qVσ with ⟨qb, qblk⟩
              cases qb
              · simp [blksSkel] at h2
              · rfl
            rcases qVσ with ⟨_, Vσ⟩; subst hqVσ_t
            have hmidw_ne : midw ≠ [] := by
              rintro rfl
              have hinf : [(true, Vw), (true, Uw)] <:+: Lw :=
                ⟨Lw1a, Lw2, by simp [hLw_eq, hLw1_sp, htailw_eq]⟩
              exact alt_infix_ne haw hinf rfl
            obtain ⟨qB0, midw', hmidw_eq⟩ := exists_cons_of_ne_nil hmidw_ne
            have hqB0_f : qB0.1 = false := by
              have hinf : [(true, Vw), qB0] <:+: Lw :=
                ⟨Lw1a, midw' ++ (true, Uw) :: Lw2, by simp [hLw_eq, hLw1_sp, htailw_eq, hmidw_eq, append_assoc]⟩
              have := alt_infix_ne haw hinf; cases hq : qB0.1 <;> simp_all
            rcases qB0 with ⟨_, B0⟩; subst hqB0_f
            set midF := flatBlks (midw.filter (fun p => !p.1))
            have hmidF_eq : flatBlks (midσ.filter (fun p => !p.1)) = midF := by
              simp [midF, filter_false_eq_of_blksSkel_eq hbs_mid.symm]
            have hB0_ne : B0 ≠ [] := (hvw (false, B0) (by
              rw [hLw_eq, hLw1_sp, htailw_eq, hmidw_eq]; simp)).1
            obtain ⟨r, B0t, hB0_eq⟩ := exists_cons_of_ne_nil hB0_ne
            have hr_B0 : r ∈ B0 := by simp [hB0_eq]
            have hr_midF : r ∈ midF := by
              simp [midF, hmidw_eq, flatBlks, hr_B0]
            have hmidF_ne : midF ≠ [] := ne_nil_of_mem hr_midF
            obtain ⟨M, hM_midF, hM_max⟩ := list_max_mem hmidF_ne
            have hkr : k < r := by
              have := (valid_mem_lt hvw (p := (false, B0)) (by rw [hLw_eq, hLw1_sp, htailw_eq, hmidw_eq]; simp) hr_B0).2 rfl
              omega
            have hrM : r ≤ M := hM_max r hr_midF
            have hMn : M ≤ n' + 1 := by
              have hM_in_w : M ∈ w := by
                rw [← hfw, hLw_eq, hLw1_sp, htailw_eq]
                obtain ⟨p, hp, hMp⟩ := mem_flatBlks_iff.1 hM_midF
                exact mem_flatBlks_iff.2 ⟨p, by simp [(mem_filter.1 hp).1], hMp⟩
              exact (hbd M hM_in_w).2
            have hM_in_midw : M ∈ flatBlks midw := by
              obtain ⟨p, hp, hMp⟩ := mem_flatBlks_iff.1 hM_midF
              exact mem_flatBlks_iff.2 ⟨p, (mem_filter.1 hp).1, hMp⟩
            have hM_in_midσ : M ∈ flatBlks midσ := by
              rw [← hmidF_eq] at hM_midF
              obtain ⟨p, hp, hMp⟩ := mem_flatBlks_iff.1 hM_midF
              exact mem_flatBlks_iff.2 ⟨p, (mem_filter.1 hp).1, hMp⟩
            have hr_in_midσ : r ∈ flatBlks midσ := by
              rw [← hmidF_eq] at hr_midF
              obtain ⟨p, hp, hrp⟩ := mem_flatBlks_iff.1 hr_midF
              exact mem_flatBlks_iff.2 ⟨p, (mem_filter.1 hp).1, hrp⟩
            set prefF := flatBlks (Lw1a.filter (fun p => !p.1))
            have hprefF_eq : flatBlks (Lσ1.filter (fun p => !p.1)) = prefF := by
              simp [prefF, filter_false_eq_of_blksSkel_eq hbs_pref.symm]
            by_cases hex : ∃ x ∈ prefF, x < M
            · -- Subcase 2a: x ∈ prefF with k < x < M!
              obtain ⟨x, hx_prefF, hxM⟩ := hex
              have hx_gt_k : k < x := by
                obtain ⟨p, hp, hxp⟩ := mem_flatBlks_iff.1 hx_prefF
                have ⟨hp_l, hp_f⟩ := mem_filter.1 hp
                have hp_Lw : p ∈ Lw := by rw [hLw_eq, hLw1_sp]; exact mem_append_left _ (mem_append_left _ hp_l)
                have hp1 : p.1 = false := by cases h : p.1 <;> simp_all
                have := (valid_mem_lt hvw hp_Lw hxp).2 hp1; omega
              cases hasc : asc
              · -- asc = false, !asc = true (no 3241 in σ at x > k): build [x, k, M, a] <+ σ with a ∈ Vσ!
                obtain ⟨a, at', ha_eq⟩ := exists_cons_of_ne_nil (hvσ (true, Vσ) (by
                  rw [hLσ_eq, hLσ2_sp, htailσ_eq]; simp)).1
                dsimp only at ha_eq
                have haVσ : a ∈ Vσ := by simp [ha_eq]
                have ha_lt_k : a < k := by
                  have ha_le : a < k + 1 := (valid_mem_lt hvσ (p := (true, Vσ)) (by rw [hLσ_eq, hLσ2_sp, htailσ_eq]; simp) haVσ).1 rfl
                  have ha_ne : a ≠ k := fun h => by
                    have hnd_σ' : (flatBlks Lσ1 ++ Uσ ++ flatBlks midσ ++ Vσ ++ flatBlks Lσ2b).Nodup := by
                      have h1 : flatBlks Lσ = flatBlks Lσ1 ++ Uσ ++ flatBlks midσ ++ Vσ ++ flatBlks Lσ2b := by
                        rw [hLσ_eq, hLσ2_sp, htailσ_eq]; simp [flatBlks, append_assoc]
                      rw [← h1, hfσ]; exact hnd_σ
                    have h1 := nodup_append.1 (nodup_append.1 hnd_σ').1
                    exact h1.2.2 k (by simp [hk_Uσ]) k (h ▸ haVσ) rfl
                  omega
                have hx_Lσ1 : x ∈ flatBlks Lσ1 := by
                  rw [← hprefF_eq] at hx_prefF
                  obtain ⟨p, hp, hxp⟩ := mem_flatBlks_iff.1 hx_prefF
                  exact mem_flatBlks_iff.2 ⟨p, (mem_filter.1 hp).1, hxp⟩
                have hsub4 : [x, k, M, a] <+ σ := by
                  rw [← hfσ, hLσ_eq, hLσ2_sp, htailσ_eq]
                  have hf1 : flatBlks (Lσ1 ++ (true, Uσ) :: (midσ ++ (true, Vσ) :: Lσ2b)) =
                      flatBlks Lσ1 ++ Uσ ++ flatBlks midσ ++ Vσ ++ flatBlks Lσ2b := by
                    simp [flatBlks, append_assoc]
                  rw [hf1]
                  exact ((((singleton_sublist.2 hx_Lσ1).append (singleton_sublist.2 hk_Uσ)).append
                    (singleton_sublist.2 hM_in_midσ)).append (singleton_sublist.2 haVσ)).trans
                    (sublist_append_left _ _)
                have hno_x := hno_σ x hx_gt_k k M a hsub4 hx_gt_k hxM (lt_trans ha_lt_k hx_gt_k)
                simp [hasc] at hno_x
                omega
              · -- asc = true, !asc = false (no 3142 in w): build [x, a, M, k] <+ w with a ∈ Vw!
                obtain ⟨a, at', ha_eq⟩ := exists_cons_of_ne_nil (hvw (true, Vw) (by
                  rw [hLw_eq, hLw1_sp, htailw_eq]; simp)).1
                dsimp only at ha_eq
                have haVw : a ∈ Vw := by simp [ha_eq]
                have ha_lt_k : a < k := by
                  have ha_le : a < k + 1 := (valid_mem_lt hvw (p := (true, Vw)) (by rw [hLw_eq, hLw1_sp, htailw_eq]; simp) haVw).1 rfl
                  have ha_ne : a ≠ k := fun h => by
                    have hnd_w' : (flatBlks Lw1a ++ Vw ++ flatBlks midw ++ Uw ++ flatBlks Lw2).Nodup := by
                      have h1 : flatBlks Lw = flatBlks Lw1a ++ Vw ++ flatBlks midw ++ Uw ++ flatBlks Lw2 := by
                        rw [hLw_eq, hLw1_sp, htailw_eq]; simp [flatBlks, append_assoc]
                      rw [← h1, hfw]; exact hnd
                    have h1 := nodup_append.1 (nodup_append.1 hnd_w').1
                    exact h1.2.2 k (by simp [h ▸ haVw]) k hk_Uw rfl
                  omega
                have hx_Lw1a : x ∈ flatBlks Lw1a := by
                  obtain ⟨p, hp, hxp⟩ := mem_flatBlks_iff.1 hx_prefF
                  exact mem_flatBlks_iff.2 ⟨p, (mem_filter.1 hp).1, hxp⟩
                have hsub4 : [x, a, M, k] <+ w := by
                  rw [← hfw, hLw_eq, hLw1_sp, htailw_eq]
                  have hf1 : flatBlks (Lw1a ++ (true, Vw) :: midw ++ (true, Uw) :: Lw2) =
                      flatBlks Lw1a ++ Vw ++ flatBlks midw ++ Uw ++ flatBlks Lw2 := by
                    simp [flatBlks, append_assoc]
                  rw [hf1]
                  exact ((((singleton_sublist.2 hx_Lw1a).append (singleton_sublist.2 haVw)).append
                    (singleton_sublist.2 hM_in_midw)).append (singleton_sublist.2 hk_Uw)).trans
                    (sublist_append_left _ _)
                have hno_x := hno0 x a M k hsub4 (lt_trans ha_lt_k hx_gt_k) hxM hx_gt_k
                simp [hasc] at hno_x
                omega
            · -- Subcase 2b: ∀ x ∈ prefF, M ≤ x! Use Q_high k r M w and Q_transfer!
              simp only [not_exists, not_and, not_lt] at hex
              have hQ0 : Q_high k r M w := by
                have hf1 : w = (flatBlks Lw1a ++ Vw) ++ r :: (B0t ++ flatBlks midw') ++ Uw ++ flatBlks Lw2 := by
                  rw [← hfw, hLw_eq, hLw1_sp, htailw_eq, hmidw_eq, hB0_eq]
                  simp [flatBlks, append_assoc]
                have hnd_sp : ((flatBlks Lw1a ++ Vw) ++ r :: (B0t ++ flatBlks midw') ++ Uw ++ flatBlks Lw2).Nodup :=
                  hf1 ▸ hnd
                have hmid_tail_le : ∀ y ∈ B0t ++ flatBlks midw', y ≤ M := by
                  intro y hy
                  have hy_mw : y ∈ flatBlks midw := by
                    rw [hmidw_eq, hB0_eq]
                    simp only [flatBlks, map_cons, flatten_cons, cons_append, mem_cons]
                    exact Or.inr hy
                  obtain ⟨p, hp, hyp⟩ := mem_flatBlks_iff.1 hy_mw
                  have hp_Lw : p ∈ Lw := by rw [hLw_eq, hLw1_sp, htailw_eq]; simp [hp]
                  cases hp1 : p.1
                  · exact hM_max y (mem_flatBlks_iff.2 ⟨p, mem_filter.2 ⟨hp, by simp [hp1]⟩, hyp⟩)
                  · have := (valid_mem_lt hvw hp_Lw hyp).1 hp1; omega
                have hr_nleft : r ∉ flatBlks Lw1a ++ Vw := fun h => by
                  have h1 := nodup_append.1 (show ((flatBlks Lw1a ++ Vw) ++ (r :: (B0t ++ flatBlks midw') ++ Uw ++ flatBlks Lw2)).Nodup by
                    simpa [append_assoc] using hnd_sp)
                  exact h1.2.2 r h r (by simp) rfl
                have hk_nL2 : k ∉ flatBlks Lw2 := fun h =>
                  (nodup_append.1 hnd_sp).2.2 k (by simp [hk_Uw]) k h rfl
                refine ⟨?_, ?_, ?_, ?_⟩
                · rw [hf1]
                  have h1 : [r, k] <+ r :: (B0t ++ flatBlks midw') ++ Uw :=
                    Sublist.cons_cons r ((singleton_sublist.2 hk_Uw).trans (sublist_append_right _ _))
                  have hf2 : (flatBlks Lw1a ++ Vw) ++ r :: (B0t ++ flatBlks midw') ++ Uw ++ flatBlks Lw2 =
                      ((flatBlks Lw1a ++ Vw) ++ (r :: (B0t ++ flatBlks midw') ++ Uw)) ++ flatBlks Lw2 := by
                    simp [append_assoc]
                  rw [hf2]
                  exact (h1.trans (sublist_append_right (flatBlks Lw1a ++ Vw) _)).trans
                    (sublist_append_left _ _)
                · rcases eq_or_lt_of_le hrM with rfl | hrM_lt
                  · exact Or.inl rfl
                  · right
                    have hM_in_tail : M ∈ B0t ++ flatBlks midw' := by
                      rw [hmidw_eq, hB0_eq] at hM_in_midw
                      simp only [flatBlks, map_cons, flatten_cons, cons_append, mem_cons] at hM_in_midw
                      rcases hM_in_midw with rfl | hM'
                      · omega
                      · exact hM'
                    have hM_nright : M ∉ Uw ++ flatBlks Lw2 := fun h => by
                      have h1 := nodup_append.1 (show (((flatBlks Lw1a ++ Vw) ++ r :: (B0t ++ flatBlks midw')) ++ (Uw ++ flatBlks Lw2)).Nodup by
                        simpa [append_assoc] using hnd_sp)
                      exact h1.2.2 M (by simp [hM_in_tail]) M h rfl
                    refine ⟨?_, fun y hy hsub3 => ?_⟩
                    · rw [hf1]
                      have h1 : [r, M] <+ r :: (B0t ++ flatBlks midw') :=
                        Sublist.cons_cons r (singleton_sublist.2 hM_in_tail)
                      have hf2 : (flatBlks Lw1a ++ Vw) ++ r :: (B0t ++ flatBlks midw') ++ Uw ++ flatBlks Lw2 =
                          (flatBlks Lw1a ++ Vw) ++ (r :: (B0t ++ flatBlks midw')) ++ (Uw ++ flatBlks Lw2) := by
                        simp [append_assoc]
                      rw [hf2]
                      exact (h1.trans (sublist_append_right _ _)).trans (sublist_append_left _ _)
                    · rw [hf1] at hsub3
                      have hf2 : (flatBlks Lw1a ++ Vw) ++ r :: (B0t ++ flatBlks midw') ++ Uw ++ flatBlks Lw2 =
                          (flatBlks Lw1a ++ Vw) ++ (r :: (B0t ++ flatBlks midw')) ++ (Uw ++ flatBlks Lw2) := by
                        simp [append_assoc]
                      rw [hf2, append_assoc, sublist_append_iff] at hsub3
                      obtain ⟨l1, l2, heq, h1, h2⟩ := hsub3
                      rcases split3_eq heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                      · rw [sublist_append_iff] at h2
                        obtain ⟨r1, r2, heq2, hr1, hr2⟩ := h2
                        rcases split3_eq heq2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                        · exact absurd (hr2.subset (by simp)) hM_nright
                        · exact absurd (hr2.subset (by simp)) hM_nright
                        · exact absurd (singleton_sublist.1 hr2) hM_nright
                        · have hy_mem : y ∈ r :: (B0t ++ flatBlks midw') := hr1.subset (by simp)
                          rcases mem_cons.1 hy_mem with rfl | hy'
                          · omega
                          · have := hmid_tail_le y hy'; omega
                      · exact absurd (singleton_sublist.1 h1) hr_nleft
                      · exact absurd (h1.subset (by simp)) hr_nleft
                      · exact absurd (h1.subset (by simp)) hr_nleft
                · intro y hy hsub3
                  rw [hf1] at hsub3
                  have hf2 : (flatBlks Lw1a ++ Vw) ++ r :: (B0t ++ flatBlks midw') ++ Uw ++ flatBlks Lw2 =
                      (flatBlks Lw1a ++ Vw) ++ (r :: (B0t ++ flatBlks midw') ++ Uw) ++ flatBlks Lw2 := by
                    simp [append_assoc]
                  rw [hf2, append_assoc, sublist_append_iff] at hsub3
                  obtain ⟨l1, l2, heq, h1, h2⟩ := hsub3
                  rcases split3_eq heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · rw [sublist_append_iff] at h2
                    obtain ⟨r1, r2, heq2, hr1, hr2⟩ := h2
                    rcases split3_eq heq2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · exact absurd (hr2.subset (by simp)) hk_nL2
                    · exact absurd (hr2.subset (by simp)) hk_nL2
                    · exact absurd (singleton_sublist.1 hr2) hk_nL2
                    · have hy_mem : y ∈ r :: (B0t ++ flatBlks midw') ++ Uw := hr1.subset (by simp)
                      rcases mem_append.1 hy_mem with hy1 | hy2
                      · rcases mem_cons.1 hy1 with rfl | hy'
                        · omega
                        · have := hmid_tail_le y hy'; omega
                      · have := (valid_mem_lt hvw (p := (true, Uw)) (by rw [hLw_eq]; simp) hy2).1 rfl; omega
                  · exact absurd (singleton_sublist.1 h1) hr_nleft
                  · exact absurd (h1.subset (by simp)) hr_nleft
                  · exact absurd (h1.subset (by simp)) hr_nleft
                · intro x hkx hxM hxr
                  rw [hf1] at hxr
                  have hr_nright : r ∉ (B0t ++ flatBlks midw') ++ Uw ++ flatBlks Lw2 := fun h => by
                    have h1 := nodup_cons.1 (nodup_append.1 (show ((flatBlks Lw1a ++ Vw) ++ r :: ((B0t ++ flatBlks midw') ++ Uw ++ flatBlks Lw2)).Nodup by
                      simpa [append_assoc] using hnd_sp)).2.1
                    exact h1.1 h
                  have hx_left : x ∈ flatBlks Lw1a ++ Vw := by
                    have hf2 : (flatBlks Lw1a ++ Vw) ++ r :: (B0t ++ flatBlks midw') ++ Uw ++ flatBlks Lw2 =
                        (flatBlks Lw1a ++ Vw) ++ r :: ((B0t ++ flatBlks midw') ++ Uw ++ flatBlks Lw2) := by
                      simp [append_assoc]
                    rw [hf2] at hxr
                    rcases sub2_append_cons_iff.1 hxr with h | ⟨hx1, _⟩ | ⟨_, hr2⟩ | ⟨_, hr2⟩ | h
                    · exact absurd (h.subset (by simp)) hr_nleft
                    · exact hx1
                    · exact absurd hr2 hr_nright
                    · exact absurd hr2 hr_nright
                    · exact absurd (h.subset (by simp)) hr_nright
                  rcases mem_append.1 hx_left with hx_L1a | hx_Vw
                  · obtain ⟨p, hp, hxp⟩ := mem_flatBlks_iff.1 hx_L1a
                    have hp_Lw : p ∈ Lw := by rw [hLw_eq, hLw1_sp]; exact mem_append_left _ (mem_append_left _ hp)
                    cases hp1 : p.1
                    · have hx_pF : x ∈ prefF := mem_flatBlks_iff.2 ⟨p, mem_filter.2 ⟨hp, by simp [hp1]⟩, hxp⟩
                      have hle := hex x hx_pF
                      have hne_xM : x ≠ M := fun h => by
                        have hnd1 := nodup_append.1 (show ((flatBlks Lw1a ++ Vw) ++ (flatBlks midw ++ Uw ++ flatBlks Lw2)).Nodup by
                          have hf3 : flatBlks Lw = (flatBlks Lw1a ++ Vw) ++ (flatBlks midw ++ Uw ++ flatBlks Lw2) := by
                            rw [hLw_eq, hLw1_sp, htailw_eq]; simp [flatBlks, append_assoc]
                          rw [← hf3, hfw]; exact hnd)
                        exact hnd1.2.2 x (mem_append_left _ hx_L1a) x (mem_append_left _ (mem_append_left _ (h ▸ hM_in_midw))) rfl
                      omega
                    · have := (valid_mem_lt hvw hp_Lw hxp).1 hp1; omega
                  · have := (valid_mem_lt hvw (p := (true, Vw)) (by rw [hLw_eq, hLw1_sp, htailw_eq]; simp) hx_Vw).1 rfl; omega
              -- Apply Q_transfer - [r, k] <+ σ!
              have hrk_σ : [r, k] <+ σ :=
                Q_transfer hnd (fun x hx => (hbd x hx).2) hcomp0 hkr hrM hMn hQ0
              -- Contradiction - in σ, [k, r] <+ σ!
              have hkr_σ : [k, r] <+ σ := by
                rw [← hfσ, hLσ_eq, hLσ2_sp, htailσ_eq]
                have hf1 : flatBlks (Lσ1 ++ (true, Uσ) :: (midσ ++ (true, Vσ) :: Lσ2b)) =
                    flatBlks Lσ1 ++ (Uσ ++ flatBlks midσ) ++ (Vσ ++ flatBlks Lσ2b) := by
                  simp [flatBlks, append_assoc]
                rw [hf1]
                exact (((singleton_sublist.2 hk_Uσ).append (singleton_sublist.2 hr_in_midσ)).trans
                  (sublist_append_right _ _)).trans (sublist_append_left _ _)
              exact nodup_not_both_sub hnd_σ (by omega) hrk_σ hkr_σ
        -- Now Lw1.length = Lσ1.length! Therefore blksSkel Lσ1 = blksSkel Lw1 and blksSkel Lσ2 = blksSkel Lw2!
        have hbs_L1 : blksSkel Lσ1 = blksSkel Lw1 := by
          have h1 := congrArg (List.take Lw1.length) hbs_eq
          rw [hLσ_eq, hLw_eq] at h1
          have hl1 : (blksSkel Lσ1).length = Lw1.length := by simp [blksSkel, hlen_eq]
          have hl2 : (blksSkel Lw1).length = Lw1.length := by simp [blksSkel]
          rw [show blksSkel (Lσ1 ++ (true, Uσ) :: Lσ2) = blksSkel Lσ1 ++ blksSkel ((true, Uσ) :: Lσ2) by simp [blksSkel],
              show blksSkel (Lw1 ++ (true, Uw) :: Lw2) = blksSkel Lw1 ++ blksSkel ((true, Uw) :: Lw2) by simp [blksSkel],
              take_append_of_le_length (le_of_eq hl1.symm), take_append_of_le_length (le_of_eq hl2.symm),
              take_of_length_le (le_of_eq hl1), take_of_length_le (le_of_eq hl2)] at h1
          exact h1
        have hbs_L2 : blksSkel Lσ2 = blksSkel Lw2 := by
          have h1 := hbs_eq
          rw [hLσ_eq, hLw_eq,
              show blksSkel (Lσ1 ++ (true, Uσ) :: Lσ2) = blksSkel Lσ1 ++ none :: blksSkel Lσ2 by simp [blksSkel],
              show blksSkel (Lw1 ++ (true, Uw) :: Lw2) = blksSkel Lw1 ++ none :: blksSkel Lw2 by simp [blksSkel],
              hbs_L1] at h1
          exact cons.inj (append_cancel_left h1) |>.2
        have hAlt_pref : ∀ {M N : List (Bool × List ℕ)}, Alt (M ++ N) → Alt M := by
          intro M N; induction M with
          | nil => intro _; trivial
          | cons a t ih =>
            intro h; cases t with
            | nil => trivial
            | cons _ _ => exact ⟨h.1, ih h.2⟩
        have hAlt_suf : ∀ {M N : List (Bool × List ℕ)}, Alt (M ++ N) → Alt N := by
          intro M N; induction M with
          | nil => exact id
          | cons a t ih =>
            intro h; cases t with
            | nil => cases N with | nil => trivial | cons _ _ => exact h.2
            | cons _ _ => exact ih h.2
        have hskel_L1 : skel (k + 1) (flatBlks Lσ1) = skel (k + 1) (flatBlks Lw1) :=
          skel_eq_of_blksSkel_eq (fun p hp => hvσ p (by rw [hLσ_eq]; exact mem_append_left _ hp))
            (hAlt_pref (hLσ_eq ▸ haσ))
            (fun p hp => hvw p (by rw [hLw_eq]; exact mem_append_left _ hp))
            (hAlt_pref (hLw_eq ▸ haw)) hbs_L1
        have hskel_L2 : skel (k + 1) (flatBlks Lσ2) = skel (k + 1) (flatBlks Lw2) :=
          skel_eq_of_blksSkel_eq (fun p hp => hvσ p (by rw [hLσ_eq]; exact mem_append_right _ (mem_cons_of_mem _ hp)))
            (hAlt_suf (show Alt ((Lσ1 ++ [(true, Uσ)]) ++ Lσ2) by simpa [append_assoc, ← hLσ_eq] using haσ))
            (fun p hp => hvw p (by rw [hLw_eq]; exact mem_append_right _ (mem_cons_of_mem _ hp)))
            (hAlt_suf (show Alt ((Lw1 ++ [(true, Uw)]) ++ Lw2) by simpa [append_assoc, ← hLw_eq] using haw)) hbs_L2
        -- Split Uw and Uσ at k!
        cases hspUw : splitAtVal k Uw with
        | none => exact absurd hk_Uw (splitAtVal_none.1 hspUw)
        | some psUw =>
          rcases psUw with ⟨Uw_pre, Uw_suf⟩
          obtain ⟨hUweq, _⟩ := splitAtVal_some.1 hspUw
          cases hspUσ : splitAtVal k Uσ with
          | none => exact absurd hk_Uσ (splitAtVal_none.1 hspUσ)
          | some psUσ =>
            rcases psUσ with ⟨Uσ_pre, Uσ_suf⟩
            obtain ⟨hUσeq, _⟩ := splitAtVal_some.1 hspUσ
            have hpre_iff : Uσ_pre = [] ↔ Uw_pre = [] := by
              have h1 := mem_ascentTops_iff_Upre_ne hnd_σ (hLσ_eq ▸ hvσ) (hLσ_eq ▸ haσ) (hLσ_eq ▸ hfσ.symm) hUσeq
              have h2 := mem_ascentTops_iff_Upre_ne hnd (hLw_eq ▸ hvw) (hLw_eq ▸ haw) (hLw_eq ▸ hfw.symm) hUweq
              rw [hAT_eq] at h1
              tauto
            have hsuf_iff : Uσ_suf = [] ↔ Uw_suf = [] := by
              have h1 := mem_descentTops_iff_Usuf_ne hnd_σ (hLσ_eq ▸ hvσ) (hLσ_eq ▸ haσ) (hLσ_eq ▸ hfσ.symm) hUσeq
              have h2 := mem_descentTops_iff_Usuf_ne hnd (hLw_eq ▸ hvw) (hLw_eq ▸ haw) (hLw_eq ▸ hfw.symm) hUweq
              rw [hDT_eq] at h1
              tauto
            rw [skel_k_of_split hnd_σ (hLσ_eq ▸ hvσ) (hLσ_eq ▸ haσ) (hLσ_eq ▸ hfσ.symm) hUσeq,
                skel_k_of_split hnd (hLw_eq ▸ hvw) (hLw_eq ▸ haw) (hLw_eq ▸ hfw.symm) hUweq,
                hskel_L1, hskel_L2]
            by_cases h1 : Uw_pre = [] <;> by_cases h2 : Uw_suf = [] <;>
              simp [hpre_iff, hsuf_iff, h1, h2]
    -- At k = 1 - skel 1 (runRange (!asc) (n'+1) 1 q) = skel 1 w → runRange (!asc) (n'+1) 1 q = w!
    have hskel1 := hskel_ind 1 le_rfl (by omega)
    have h1_w : ∀ x ∈ w, 1 ≤ x := fun x hx => (hbd x hx).1
    have h1_σ1 : ∀ x ∈ runRange (!asc) (n' + 1) 1 q, 1 ≤ x := fun x hx =>
      h1_w x (((runRange_perm (!asc) (n' + 1) 1 q).trans (runOp_perm asc (n' + 1) w)).subset hx)
    rw [skel_one_eq_map h1_σ1, skel_one_eq_map h1_w] at hskel1
    have hσ1_eq : runRange (!asc) (n' + 1) 1 q = w :=
      map_injective_iff.2 (Option.some_injective _) hskel1
    -- Finally, runOp (!asc) (n'+1) q = blockOp 1 (!asc) (runRange (!asc) (n'+1) 1 q) = blockOp 1 (!asc) w = w!
    rw [← runRange_zero, runRange_step_down (!asc) (Nat.zero_lt_succ n'), hσ1_eq]
    unfold blockOp
    cases hsp1 : splitAtVal 1 w with
    | none => rfl
    | some ps1 =>
      rcases ps1 with ⟨pre1, suf1⟩
      obtain ⟨hw1, _⟩ := splitAtVal_some.1 hsp1
      have hsm1 : smallBlks (splitBlocks 1 suf1) = [] := by
        obtain ⟨hv1, _, hf1⟩ := splitBlocks_spec 1 suf1
        rw [eq_nil_iff_forall_not_mem]
        intro U hU
        simp only [smallBlks, mem_map, mem_filter] at hU
        obtain ⟨p, ⟨hp', hp1⟩, rfl⟩ := hU
        obtain ⟨x, xt, hx⟩ := exists_cons_of_ne_nil (hv1 p hp').1
        have hlt := (valid_mem_lt hv1 hp' (show x ∈ p.2 by simp [hx])).1 hp1
        have hx_w : x ∈ w := by rw [hw1, ← hf1]; exact mem_append_right _ (mem_cons_of_mem 1 (mem_flatBlks_iff.2 ⟨p, hp', by simp [hx]⟩))
        have := h1_w x hx_w
        omega
      have hrep1 : replaceSmall (splitBlocks 1 suf1) (sortBlks (!asc) (smallBlks (splitBlocks 1 suf1))) =
          splitBlocks 1 suf1 := by
        rw [hsm1]; simp only [sortBlks, mergeSort_nil]
        have : ∀ M : List (Bool × List ℕ), replaceSmall M [] = M := by
          intro M; induction M with
          | nil => rfl
          | cons p r ih => rcases p with ⟨pb, pblk⟩; cases pb <;> simp [replaceSmall, ih]
        exact this _
      dsimp only
      change pre1 ++ 1 :: flatBlks (replaceSmall (splitBlocks 1 suf1) (sortBlks (!asc) (smallBlks (splitBlocks 1 suf1)))) = w
      rw [hrep1, (splitBlocks_spec 1 suf1).2.2, ← hw1]

theorem ncard_3142_eq_3241 (n : ℕ) (T B : Set ℕ) :
    {l : List ℕ | l.Perm (range' 1 n) ∧ ¬ Contains3142 l ∧
        descentTops l = T ∧ descentBottoms l = B}.ncard =
      {l : List ℕ | l.Perm (range' 1 n) ∧ ¬ Contains3241 l ∧
        descentTops l = T ∧ descentBottoms l = B}.ncard := by
  have hr : (range' 1 n).Nodup := nodup_range'
  apply Set.ncard_congr (fun l _ => runOp true n l)
  · rintro l ⟨hp, hav, hT, hB⟩
    have hnd : l.Nodup := hp.nodup_iff.2 hr
    have hbd : ∀ x ∈ l, x ≤ n := fun x hx => (mem_range'_one (hp.subset hx)).2
    have hst := runOp_stats (asc := true) (m := n) hnd
    exact ⟨(runOp_perm true n l).trans hp, runOp_avoids_3241 hnd hbd hav,
      hst.1.trans hT, hst.2.1.trans hB⟩
  · rintro a b ⟨ha, hav, -, -⟩ ⟨hb, hbv, -, -⟩ hab
    have ha' := runOp_inv_gen (asc := true) ha ((not_contains3142_iff a).1 hav)
    have hb' := runOp_inv_gen (asc := true) hb ((not_contains3142_iff b).1 hbv)
    simp only [Bool.not_true] at ha' hb'
    have h1 := congrArg (runOp false n) hab
    rw [ha', hb'] at h1
    exact h1
  · rintro σ ⟨hp, hav, hT, hB⟩
    have hnd : σ.Nodup := hp.nodup_iff.2 hr
    have hbd : ∀ x ∈ σ, x ≤ n := fun x hx => (mem_range'_one (hp.subset hx)).2
    have hst := runOp_stats (asc := false) (m := n) hnd
    refine ⟨runOp false n σ, ⟨(runOp_perm false n σ).trans hp,
      runOp_avoids_3142 hnd hbd hav, hst.1.trans hT, hst.2.1.trans hB⟩, ?_⟩
    exact runOp_inv_gen (asc := false) hp ((not_contains3241_iff σ).1 hav)

end Arxiv230608065Four





theorem OMA.solution : type_of% @OMA.S_arxiv_2306_08065_c2.main :=
  ⟨Arxiv230608065.main_thm,
   Arxiv230608065Four.ncard_3142_eq_3241,
   Arxiv230608065Four.ncard_3142_eq_4132 Arxiv230608065Four.ncard_3142_eq_3241⟩
