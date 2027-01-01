import OMAStatements.S_oeis_a000262_c2
import Mathlib

/-
Route. First conjunct: the merged proof of the parent edition oeis-a000262 (pull request 8480 of
lefttosolve2/open-math-agents, over the statement of @Heart-galaxy, pull request 6909), copied below
with its namespace renamed and its final theorem made a private lemma. Second conjunct (new here):
a sequence of k nonempty lists whose concatenation is a word with every letter once is the same as
a word (n! choices) cut into k nonempty pieces (C(n-1, k-1) choices, by stars and bars: lemma from
lane 3's part file of oeis-a141146-c2); every set of k lists arises from exactly k! such sequences
(its orderings). So the sets of k lists number n!/k! * C(n-1, k-1), and summing over k and
reindexing gives Aicardi's sum.
-/

namespace OMA.P_oeis_a000262_c2

namespace Parent

open Finset

open Finset

/-- The summand `k! * C(n,k) * C(n+1,k)`; it is the Lah number `L(n+1, n+1-k)`. -/
def lahT (n k : ℕ) : ℕ := Nat.factorial k * Nat.choose n k * Nat.choose (n + 1) k

theorem lahT_eq (n k : ℕ) : lahT n k = Nat.choose n k * (n + 1).descFactorial k := by
  rw [lahT, Nat.descFactorial_eq_factorial_mul_choose]
  ring

theorem lahT_zero (n : ℕ) : lahT n 0 = 1 := by simp [lahT]

theorem lahT_eq_zero {n k : ℕ} (h : n < k) : lahT n k = 0 := by
  simp [lahT, Nat.choose_eq_zero_of_lt h]

/-- The Lah recurrence for the reversed triangle. -/
theorem lahT_succ_succ (n k : ℕ) :
    (lahT (n + 1) (k + 1) : ℤ) = (2 * (n : ℤ) + 2 - k) * lahT n k + lahT n (k + 1) := by
  rcases Nat.lt_or_ge n k with h | h
  · rw [lahT_eq_zero h, lahT_eq_zero (by omega : n < k + 1), lahT_eq_zero (by omega : n + 1 < k + 1)]
    simp
  · rw [lahT_eq, lahT_eq, lahT_eq, Nat.choose_succ_succ, show n + 1 + 1 = (n + 1) + 1 by rfl,
      Nat.succ_descFactorial_succ, Nat.descFactorial_succ]
    have key := Nat.choose_succ_right_eq n k
    have hk : ((n - k : ℕ) : ℤ) = (n : ℤ) - k := Nat.cast_sub h
    have hk' : ((n + 1 - k : ℕ) : ℤ) = (n : ℤ) + 1 - k := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    have key' : (Nat.choose n (k + 1) : ℤ) * (k + 1) = (Nat.choose n k : ℤ) * ((n : ℤ) - k) := by
      rw [← hk]
      exact_mod_cast key
    push_cast
    rw [hk']
    linear_combination ((n + 1).descFactorial k : ℤ) * key'

/-- The reversed Lah vector: `V n j = L(n, n - j)`. -/
def V : ℕ → ℕ → ℕ
  | 0, j => if j = 0 then 1 else 0
  | n + 1, j => lahT n j

theorem V_zero_right (n : ℕ) : V n 0 = 1 := by
  cases n with
  | zero => rfl
  | succ n => exact lahT_zero n

theorem V_eq_zero {n j : ℕ} (h : n < j) : V n j = 0 := by
  cases n with
  | zero => simp [V]; omega
  | succ n => exact lahT_eq_zero (by omega)

theorem V_succ_succ (n j : ℕ) :
    (V (n + 1) (j + 1) : ℤ) = (2 * (n : ℤ) - j) * V n j + V n (j + 1) := by
  cases n with
  | zero =>
    simp only [V]
    rw [lahT_eq_zero (by omega : 0 < j + 1)]
    rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj
      simp
    · simp [show j ≠ 0 by omega]
  | succ m =>
    simp only [V]
    rw [lahT_succ_succ]
    push_cast
    ring

theorem a_eq_sum (n : ℕ) :
    (OMA.S_oeis_a000262_c2.a n : ℤ) = ∑ j ∈ range (n + 1), (V n j : ℤ) := by
  cases n with
  | zero => simp [OMA.S_oeis_a000262_c2.a, V]
  | succ n =>
    rw [Finset.sum_range_succ, show V (n + 1) (n + 1) = 0 from lahT_eq_zero (by omega)]
    simp only [OMA.S_oeis_a000262_c2.a, V, lahT, Nat.cast_sum, Nat.cast_zero, add_zero]

theorem sum_extend (n m : ℕ) (h : n + 1 ≤ m) :
    ∑ j ∈ range m, (V n j : ℤ) = ∑ j ∈ range (n + 1), (V n j : ℤ) := by
  symm
  apply Finset.sum_subset (Finset.range_subset_range.mpr h)
  intro j _ hj
  rw [Finset.mem_range, not_lt] at hj
  rw [V_eq_zero (by omega)]
  simp

theorem base (k j : ℕ) : ((k + 1 : ℕ) : ℤ) ∣ (V (k + 1) j : ℤ) - V 0 j := by
  cases j with
  | zero => simp [V_zero_right]
  | succ i =>
    simp only [V, if_neg (Nat.succ_ne_zero i), Nat.cast_zero, sub_zero]
    have : lahT k (i + 1) = Nat.choose k (i + 1) * ((k + 1) * k.descFactorial i) := by
      rw [lahT_eq, Nat.succ_descFactorial_succ]
    rw [this]
    exact Int.natCast_dvd_natCast.mpr ⟨Nat.choose k (i + 1) * k.descFactorial i, by ring⟩

theorem period (k : ℕ) (n : ℕ) : ∀ j : ℕ, ((k + 1 : ℕ) : ℤ) ∣ (V (n + (k + 1)) j : ℤ) - V n j := by
  induction n with
  | zero =>
    intro j
    simpa using base k j
  | succ n ih =>
    intro j
    cases j with
    | zero => simp [V_zero_right]
    | succ i =>
      rw [show n + 1 + (k + 1) = (n + (k + 1)) + 1 by ring, V_succ_succ, V_succ_succ]
      have h1 := ih i
      have h2 := ih (i + 1)
      have e : (2 * ((n + (k + 1) : ℕ) : ℤ) - i) * V (n + (k + 1)) i + V (n + (k + 1)) (i + 1) -
          ((2 * (n : ℤ) - i) * V n i + V n (i + 1)) =
          (2 * ((n + (k + 1) : ℕ) : ℤ) - i) * ((V (n + (k + 1)) i : ℤ) - V n i) +
          2 * ((k + 1 : ℕ) : ℤ) * V n i + ((V (n + (k + 1)) (i + 1) : ℤ) - V n (i + 1)) := by
        push_cast
        ring
      rw [e]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_right h1 _) ⟨2 * (V n i : ℤ), by ring⟩) h2


end Parent

/-- The parent's theorem (Bala's congruence), proof copied from pull request 8480. -/
private lemma parent_solution :
    ∀ k : ℕ, 2 ≤ k → ∀ n : ℕ, Nat.ModEq k (OMA.S_oeis_a000262_c2.a (n + k))
      (OMA.S_oeis_a000262_c2.a n) := by
  intro k hk n
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [Nat.modEq_iff_dvd, Parent.a_eq_sum, Parent.a_eq_sum,
    ← Parent.sum_extend n (n + (k + 1) + 1) (by omega), ← Finset.sum_sub_distrib]
  rw [← dvd_neg, ← Finset.sum_neg_distrib]
  apply Finset.dvd_sum
  intro j _
  rw [neg_sub]
  exact Parent.period k n j

namespace Count

open Finset
open OMA.S_oeis_a000262_c2 (a IsSetOfLists SetOfLists)

open Finset

def W (n : ℕ) : Type := {w : List (Fin n) // w.Nodup ∧ w.length = n}

def Comp (n k : ℕ) : Type := {c : Fin k → ℕ // (∀ i, 0 < c i) ∧ ∑ i, c i = n}

def P (n k : ℕ) : Type :=
  {f : Fin k → List (Fin n) // (∀ i, f i ≠ []) ∧ (List.ofFn f).flatten.Nodup ∧
    (List.ofFn f).flatten.length = n}

def T (n k : ℕ) : Type := {S : SetOfLists n // S.1.card = k}

lemma mem_of_nodup_length {n : ℕ} {w : List (Fin n)} (h1 : w.Nodup) (h2 : w.length = n)
    (x : Fin n) : x ∈ w := by
  have : w.toFinset = univ := by
    apply Finset.eq_univ_of_card
    rw [List.toFinset_card_of_nodup h1, h2, Fintype.card_fin]
  rw [← List.mem_toFinset, this]; exact mem_univ x

lemma length_of_nodup_mem {n : ℕ} {w : List (Fin n)} (h1 : w.Nodup) (h2 : ∀ x, x ∈ w) :
    w.length = n := by
  have : w.toFinset = univ := by ext x; simp [h2 x]
  rw [← List.toFinset_card_of_nodup h1, this, card_univ, Fintype.card_fin]

def wEquiv (n : ℕ) : W n ≃ (Fin n ↪ Fin n) where
  toFun w := ⟨fun i => w.1[i.1]'(by rw [w.2.2]; exact i.2), by
    intro i j h
    exact Fin.ext ((List.Nodup.getElem_inj_iff w.2.1).mp h)⟩
  invFun e := ⟨List.ofFn e, List.nodup_ofFn.mpr e.injective, List.length_ofFn⟩
  left_inv w := by
    apply Subtype.ext
    apply List.ext_getElem
    · simp [w.2.2]
    · intro i h1 h2; simp only [List.getElem_ofFn]; rfl
  right_inv e := by
    ext i; simp

lemma card_W (n : ℕ) : Nat.card (W n) = Nat.factorial n := by
  rw [Nat.card_congr (wEquiv n), Nat.card_eq_fintype_card, Fintype.card_embedding_eq]
  simp [Nat.descFactorial_self]


/-- stars and bars for functions `Fin g → ℕ` (lane 3, oeis-a141146-c2 part file) -/
lemma card_piAntidiag_fin (g s : ℕ) :
    #(piAntidiag (univ : Finset (Fin g)) s) = (g + s - 1).choose s := by
  classical
  have h := Finset.card_finsuppAntidiag_nat_eq_choose (s := (univ : Finset (Fin g))) s
  rw [card_univ, Fintype.card_fin] at h
  rw [← h]
  refine Finset.card_nbij' (fun f => Finsupp.equivFunOnFinite.symm f) (fun f => ⇑f) ?_ ?_ ?_ ?_
  · intro f hf
    simp only [mem_coe, mem_piAntidiag] at hf
    simp only [mem_coe, mem_finsuppAntidiag]
    refine ⟨?_, by simp⟩
    simpa using hf.1
  · intro f hf
    simp only [mem_coe, mem_finsuppAntidiag] at hf
    simp only [mem_coe, mem_piAntidiag]
    refine ⟨?_, by simp⟩
    simpa using hf.1
  · intro f _
    simp
  · intro f _
    simp

lemma sum_succ_fin {k : ℕ} (d : Fin k → ℕ) : ∑ i, (d i + 1) = ∑ i, d i + k := by
  rw [sum_add_distrib]; simp

lemma card_comp (n k : ℕ) :
    Nat.card (Comp n k) = if k ≤ n then (k + (n - k) - 1).choose (n - k) else 0 := by
  split_ifs with hk
  · let e : Comp n k ≃ ↥(piAntidiag (univ : Finset (Fin k)) (n - k)) :=
      { toFun := fun c => ⟨fun i => c.1 i - 1, by
          rw [mem_piAntidiag]
          refine ⟨?_, fun i _ => mem_univ i⟩
          have h1 : ∑ i, (c.1 i - 1 + 1) = ∑ i, (c.1 i - 1) + k := sum_succ_fin _
          have h2 : ∑ i, (c.1 i - 1 + 1) = ∑ i, c.1 i :=
            sum_congr rfl (fun i _ => by have := c.2.1 i; omega)
          have h3 : ∑ i, c.1 i = n := c.2.2
          show ∑ i, (c.1 i - 1) = n - k
          omega⟩
        invFun := fun d => ⟨fun i => d.1 i + 1, fun i => Nat.succ_pos _, by
          have h1 : ∑ i, (d.1 i + 1) = ∑ i, d.1 i + k := sum_succ_fin _
          have h2 : ∑ i, d.1 i = n - k := (mem_piAntidiag.mp d.2).1
          show ∑ i, (d.1 i + 1) = n
          omega⟩
        left_inv := fun c => by
          apply Subtype.ext; funext i; have := c.2.1 i; simp; omega
        right_inv := fun d => by
          apply Subtype.ext; funext i; simp }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, card_piAntidiag_fin]
  · have : IsEmpty (Comp n k) := ⟨fun c => by
      have h1 : ∑ i : Fin k, 1 ≤ ∑ i, c.1 i := sum_le_sum (fun i _ => c.2.1 i)
      simp at h1
      have := c.2.2
      omega⟩
    simp

lemma splitLengths_flatten {α : Type*} (L : List (List α)) :
    (L.map List.length).splitLengths L.flatten = L := by
  induction L with
  | nil => rfl
  | cons l L ih => simp [ih]

lemma ofFn_getElem_of_length {α : Type*} {k : ℕ} (L : List α) (h : L.length = k) :
    List.ofFn (fun i : Fin k => L[i.1]'(h ▸ i.2)) = L := by
  apply List.ext_getElem
  · simp [h]
  · intro i h1 h2; simp

section split
variable {n k : ℕ}

def split (p : W n × Comp n k) : List (List (Fin n)) := (List.ofFn p.2.1).splitLengths p.1.1

lemma split_length (p : W n × Comp n k) : (split p).length = k := by simp [split]

lemma split_sum (p : W n × Comp n k) : (List.ofFn p.2.1).sum = p.1.1.length := by
  rw [List.sum_ofFn, p.2.2.2, p.1.2.2]

lemma split_flatten (p : W n × Comp n k) : (split p).flatten = p.1.1 :=
  List.flatten_splitLengths _ _ (split_sum p).ge

lemma split_getElem_length (p : W n × Comp n k) (i : Fin k) :
    ((split p)[i.1]'(by rw [split_length]; exact i.2)).length = p.2.1 i := by
  unfold split
  rw [List.splitLengths_length_getElem _ _ (split_sum p).le]; simp

end split

def pEquiv (n k : ℕ) : P n k ≃ W n × Comp n k where
  toFun f := (⟨(List.ofFn f.1).flatten, f.2.2.1, f.2.2.2⟩,
    ⟨fun i => (f.1 i).length, fun i => List.length_pos_iff.mpr (f.2.1 i), by
      have h := f.2.2.2
      rw [List.length_flatten, List.map_ofFn, List.sum_ofFn] at h
      exact h⟩)
  invFun p := ⟨fun i => (split p)[i.1]'(by rw [split_length]; exact i.2), by
    have hof := ofFn_getElem_of_length (split p) (split_length p)
    refine ⟨fun i => ?_, ?_, ?_⟩
    · rw [← List.length_pos_iff, split_getElem_length]; exact p.2.2.1 i
    · rw [hof, split_flatten]; exact p.1.2.1
    · rw [hof, split_flatten]; exact p.1.2.2⟩
  left_inv f := by
    apply Subtype.ext
    funext i
    have h : split ((⟨(List.ofFn f.1).flatten, f.2.2.1, f.2.2.2⟩ : W n),
        (⟨fun i => (f.1 i).length, fun i => List.length_pos_iff.mpr (f.2.1 i), by
      have h := f.2.2.2
      rw [List.length_flatten, List.map_ofFn, List.sum_ofFn] at h
      exact h⟩ : Comp n k)) =
        List.ofFn f.1 := by
      unfold split
      have : List.ofFn (fun i => (f.1 i).length) = (List.ofFn f.1).map List.length := by
        rw [List.map_ofFn]; rfl
      simp only [this, splitLengths_flatten]
    exact (List.getElem_of_eq h _).trans (by simp)
  right_inv p := by
    have hof := ofFn_getElem_of_length (split p) (split_length p)
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · show (List.ofFn fun i : Fin k => (split p)[i.1]'(by rw [split_length]; exact i.2)).flatten = p.1.1
      rw [hof, split_flatten]
    · funext i
      exact split_getElem_length p i

lemma card_P (n k : ℕ) : Nat.card (P n k) = Nat.factorial n * Nat.card (Comp n k) := by
  rw [Nat.card_congr (pEquiv n k), Nat.card_prod, card_W]


section fiber
variable {n k : ℕ}

lemma P_disj (f : P n k) {i j : Fin k} {x : Fin n} (hi : x ∈ f.1 i) (hj : x ∈ f.1 j) :
    i = j := by
  have hp := List.pairwise_ofFn.mp (List.nodup_flatten.mp f.2.2.1).2
  rcases lt_trichotomy i j with h | h | h
  · exact (hp h hi hj).elim
  · exact h
  · exact (hp h hj hi).elim

lemma P_inj (f : P n k) : Function.Injective f.1 := by
  intro i j h
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (f.2.1 i)
  exact P_disj f hx (h ▸ hx)

lemma P_isSetOfLists (f : P n k) : IsSetOfLists n (univ.image f.1) := by
  classical
  refine ⟨fun l hl => ?_, fun x => ?_⟩
  · obtain ⟨i, _, rfl⟩ := mem_image.mp hl
    exact ⟨f.2.1 i, (List.nodup_flatten.mp f.2.2.1).1 _ (List.mem_ofFn.mpr ⟨i, rfl⟩)⟩
  · have hx := mem_of_nodup_length f.2.2.1 f.2.2.2 x
    obtain ⟨l, hl, hxl⟩ := List.mem_flatten.mp hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
    refine ⟨f.1 i, ⟨mem_image_of_mem _ (mem_univ i), hxl⟩, ?_⟩
    rintro l' ⟨hl', hxl'⟩
    obtain ⟨j, _, rfl⟩ := mem_image.mp hl'
    rw [P_disj f hxl' hxl]

def Φ (f : P n k) : T n k :=
  ⟨⟨univ.image f.1, P_isSetOfLists f⟩, by
    simp only
    rw [card_image_of_injective _ (P_inj f), card_univ, Fintype.card_fin]⟩

lemma Φ_val (f : P n k) : (Φ f).1.1 = univ.image f.1 := rfl

lemma fib_val {S : T n k} (f : {f : P n k // Φ f = S}) : S.1.1 = univ.image f.1.1 :=
  (congrArg (fun U : T n k => U.1.1) f.2).symm

noncomputable def fiberEquiv (S : T n k) : {f : P n k // Φ f = S} ≃ (Fin k ≃ {l // l ∈ S.1.1}) where
  toFun f := Equiv.ofBijective
    (fun i => ⟨f.1.1 i, by rw [fib_val f]; exact mem_image_of_mem _ (mem_univ i)⟩)
    ⟨fun i j h => P_inj f.1 (congrArg Subtype.val h), fun l => by
      have hl : l.1 ∈ univ.image f.1.1 := (fib_val f) ▸ l.2
      obtain ⟨i, _, hi⟩ := mem_image.mp hl
      exact ⟨i, Subtype.ext hi⟩⟩
  invFun e := ⟨⟨fun i => (e i).1, by
      have huniq : ∀ i j : Fin k, ∀ x, x ∈ (e i).1 → x ∈ (e j).1 → i = j := by
        intro i j x hi hj
        obtain ⟨l, _, hl⟩ := S.1.2.2 x
        have h1 := hl _ ⟨(e i).2, hi⟩
        have h2 := hl _ ⟨(e j).2, hj⟩
        exact e.injective (Subtype.ext (h1.trans h2.symm))
      have hnd : (List.ofFn fun i => (e i).1).flatten.Nodup := by
        refine List.nodup_flatten.mpr ⟨fun l hl => ?_, List.pairwise_ofFn.mpr ?_⟩
        · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
          exact (S.1.2.1 _ (e i).2).2
        · intro i j hij x hi hj
          exact hij.ne (huniq i j x hi hj)
      refine ⟨fun i => (S.1.2.1 _ (e i).2).1, hnd, length_of_nodup_mem hnd ?_⟩
      intro x
      obtain ⟨l, ⟨hl, hxl⟩, _⟩ := S.1.2.2 x
      refine List.mem_flatten.mpr ⟨l, List.mem_ofFn.mpr ⟨e.symm ⟨l, hl⟩, by simp⟩, hxl⟩⟩, by
      apply Subtype.ext; apply Subtype.ext
      show univ.image _ = S.1.1
      ext l
      simp only [mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩; exact (e i).2
      · intro hl; exact ⟨e.symm ⟨l, hl⟩, by simp⟩⟩
  left_inv f := by
    apply Subtype.ext; apply Subtype.ext; funext i; rfl
  right_inv e := by
    ext i; rfl

lemma card_P_eq (n k : ℕ) : Nat.card (P n k) = Nat.card (T n k) * Nat.factorial k := by
  classical
  have e1 := (Equiv.sigmaFiberEquiv (Φ (n := n) (k := k))).symm
  have e2 : (Σ S : T n k, {f : P n k // Φ f = S}) ≃ T n k × Equiv.Perm (Fin k) :=
    (Equiv.sigmaCongrRight fun S => (fiberEquiv S).trans
      (Equiv.equivCongr (Equiv.refl _) (S.1.1.equivFinOfCardEq S.2))).trans
      (Equiv.sigmaEquivProd _ _)
  rw [Nat.card_congr (e1.trans e2), Nat.card_prod, Nat.card_eq_fintype_card (α := Equiv.Perm _),
    Fintype.card_perm, Fintype.card_fin]

end fiber

instance (n : ℕ) : Finite (SetOfLists n) := by
  classical
  refine Finite.of_injective (fun S : SetOfLists n => S.1.subtype List.Nodup) ?_
  intro S S' h
  apply Subtype.ext
  have h1 := Finset.subtype_map_of_mem (fun l hl => (S.2.1 l hl).2)
  have h2 := Finset.subtype_map_of_mem (fun l hl => (S'.2.1 l hl).2)
  rw [← h1, ← h2]
  simp only at h
  rw [h]

lemma card_le (n : ℕ) (S : SetOfLists n) : S.1.card ≤ n := by
  classical
  let g : Fin n → {l // l ∈ S.1} := fun x => ⟨(S.2.2 x).exists.choose, (S.2.2 x).exists.choose_spec.1⟩
  have hg : Function.Surjective g := by
    intro l
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (S.2.1 l.1 l.2).1
    refine ⟨x, Subtype.ext ?_⟩
    exact (S.2.2 x).unique (S.2.2 x).exists.choose_spec ⟨l.2, hx⟩
  have := Fintype.card_le_of_surjective g hg
  simpa using this

lemma card_sum (n : ℕ) : Nat.card (SetOfLists n) = ∑ k ∈ range (n + 1), Nat.card (T n k) := by
  classical
  let c : SetOfLists n → Fin (n + 1) := fun S => ⟨S.1.card, Nat.lt_succ_of_le (card_le n S)⟩
  rw [Nat.card_congr (Equiv.sigmaFiberEquiv c).symm, Nat.card_sigma, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl (fun k _ => Nat.card_congr ?_)
  exact Equiv.subtypeEquivRight (fun S => by simp [c, Fin.ext_iff])

theorem count (n : ℕ) : Nat.card (SetOfLists n) = a n := by
  have hT : ∀ k, Nat.card (T n k) * Nat.factorial k =
      Nat.factorial n * (if k ≤ n then (k + (n - k) - 1).choose (n - k) else 0) := by
    intro k; rw [← card_comp, ← card_P, card_P_eq]
  rw [card_sum]
  cases n with
  | zero =>
    have := hT 0
    simp at this
    simp [this, a]
  | succ m =>
    rw [sum_range_succ', a, ← sum_range_reflect]
    have h0 := hT 0
    simp at h0
    rw [h0, add_zero]
    refine sum_congr rfl (fun j hj => ?_)
    rw [mem_range] at hj
    rw [show m + 1 - 1 - j = m - j by omega]
    have hj' := hT (m - j + 1)
    rw [if_pos (by omega), show m - j + 1 + (m + 1 - (m - j + 1)) - 1 = m by omega,
      show m + 1 - (m - j + 1) = j by omega] at hj'
    have key := Nat.choose_mul_factorial_mul_factorial (show j ≤ m + 1 by omega)
    rw [show m + 1 - j = m - j + 1 by omega] at key
    apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (m - j + 1))
    rw [hj', ← key]
    ring


end Count

end OMA.P_oeis_a000262_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a000262_c2.main :=
  ⟨OMA.P_oeis_a000262_c2.parent_solution, OMA.P_oeis_a000262_c2.Count.count⟩
