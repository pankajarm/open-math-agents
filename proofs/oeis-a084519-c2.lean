import OMAStatements.S_oeis_a084519_c2
import Mathlib

/-! Proof of oeis-a084519-c2. Part (i) is the proof on upstream main (PR #73015 by @mbilenko03),
copied below with renamed namespaces. Parts (ii) and (iii): B lies in (3.688, 3.690) and the positive root
of 118x^3+118x^2+35x-3 is A = (17B^2 - 41B - 72)/118. The error e(n) = a(n) - A*B^n satisfies the second-order
recurrence B e(n+2) + B(B-3) e(n+1) + 2 e(n) = 0 of the two complex roots, and the quadratic form
Q(n) = B e(n+1)^2 + B(B-3) e(n+1) e(n) + 2 e(n)^2 satisfies B Q(n+1) = 2 Q(n), so it decreases; a lower bound
Q(n) >= 2.8 e(n+1)^2 and Q(3) < 0.6 give |e(n)| < 1/2 for n >= 4, and n = 2, 3 are checked from the
closed forms. At n = 1, A*B = (5B^2 - 19B + 17)/59 is about 0.2535, so the floor is 0. -/
/-!
Proof. Track valid prefixes of a juggling sequence by their state at time `m` (the set of
landing times `≥ m`, always three of them) and whether the ground state has been revisited.
Appending one throw gives the forward recursion: a state `S'` at time `m+1` arises from `S'`
itself (no throw at time `m`) or from `insert m (S' minus x)` for each `x ∈ S'` (the ball
landing at `m` is thrown to `x`). By induction the number of prefixes that have not revisited
the ground state depends only on how many of `m, m+1, m+2` lie in the state; this gives a
three-term linear system whose characteristic polynomial is `x^3 - 3x^2 - 2x - 2`.
-/


open Finset

namespace OMA.S_oeis_a084519_c2


def st (m : ℕ) (t : Fin m → ℕ) (k : ℕ) : Set ℕ :=
  {x | k ≤ x ∧ (x < 3 ∨ ∃ j : Fin m, (j : ℕ) < k ∧ 0 < t j ∧ (j : ℕ) + t j = x)}

def V (m : ℕ) (t : Fin m → ℕ) : Prop :=
  (∀ j k : Fin m, 0 < t j → 0 < t k → (j : ℕ) + t j = (k : ℕ) + t k → j = k) ∧
  (∀ j : Fin m, 0 < t j → 3 ≤ (j : ℕ) + t j) ∧
  (∀ i : Fin m, 0 < t i ↔ ((i : ℕ) < 3 ∨ ∃ j : Fin m, 0 < t j ∧ (j : ℕ) + t j = i))

lemma st_snoc_le (m : ℕ) (s : Fin m → ℕ) (c k : ℕ) (hk : k ≤ m) :
    st (m+1) (Fin.snoc s c : Fin (m+1) → ℕ) k = st m s k := by
  ext x
  simp only [st, Set.mem_setOf_eq, Fin.exists_fin_succ', Fin.snoc_castSucc, Fin.snoc_last,
    Fin.coe_castSucc, Fin.val_last]
  constructor
  · rintro ⟨h1, h2 | ⟨j, hj⟩ | ⟨hj, _⟩⟩
    · exact ⟨h1, Or.inl h2⟩
    · exact ⟨h1, Or.inr ⟨j, hj⟩⟩
    · omega
  · rintro ⟨h1, h2 | ⟨j, hj⟩⟩
    · exact ⟨h1, Or.inl h2⟩
    · exact ⟨h1, Or.inr (Or.inl ⟨j, hj⟩)⟩

lemma st_snoc_succ (m : ℕ) (s : Fin m → ℕ) (c : ℕ) :
    st (m+1) (Fin.snoc s c : Fin (m+1) → ℕ) (m+1) =
      (st m s m \ {m}) ∪ {x | 0 < c ∧ x = m + c} := by
  ext x
  simp only [st, Set.mem_setOf_eq, Fin.exists_fin_succ', Fin.snoc_castSucc, Fin.snoc_last,
    Fin.coe_castSucc, Fin.val_last, Set.mem_union, Set.mem_diff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2 | ⟨j, hj1, hj2, hj3⟩ | ⟨_, hc, hx⟩⟩
    · left; exact ⟨⟨by omega, Or.inl h2⟩, by omega⟩
    · left; exact ⟨⟨by omega, Or.inr ⟨j, j.isLt, hj2, hj3⟩⟩, by omega⟩
    · right; exact ⟨hc, hx.symm⟩
  · rintro (⟨⟨h1, h2 | ⟨j, _, hj2, hj3⟩⟩, hne⟩ | ⟨hc, hx⟩)
    · exact ⟨by omega, Or.inl h2⟩
    · exact ⟨by omega, Or.inr (Or.inl ⟨j, by omega, hj2, hj3⟩)⟩
    · exact ⟨by omega, Or.inr (Or.inr ⟨by omega, hc, hx.symm⟩)⟩

lemma V_snoc (m : ℕ) (s : Fin m → ℕ) (c : ℕ) :
    V (m+1) (Fin.snoc s c : Fin (m+1) → ℕ) ↔
      V m s ∧ (0 < c ↔ m ∈ st m s m) ∧ (0 < c → m + c ∉ st m s m) := by
  simp only [V, st, Set.mem_setOf_eq, Fin.forall_fin_succ', Fin.exists_fin_succ',
    Fin.snoc_castSucc, Fin.snoc_last, Fin.coe_castSucc, Fin.val_last]
  constructor
  · rintro ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩, ⟨h3a, h3b⟩⟩
    refine ⟨⟨fun j k hj hk he => ?_, h2a, fun i => ?_⟩, ?_, ?_⟩
    · exact Fin.castSucc_injective _ ((h1a j).1 k hj hk he)
    · rw [h3a i]
      constructor
      · rintro (h | ⟨j, hj⟩ | ⟨hc, he⟩)
        · exact Or.inl h
        · exact Or.inr ⟨j, hj⟩
        · omega
      · rintro (h | ⟨j, hj⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨j, hj⟩)
    · rw [h3b]
      constructor
      · rintro (h | ⟨j, hj1, hj2⟩ | ⟨_, hc⟩)
        · exact ⟨le_refl _, Or.inl h⟩
        · exact ⟨le_refl _, Or.inr ⟨j, j.isLt, hj1, hj2⟩⟩
        · omega
      · rintro ⟨_, h | ⟨j, _, hj1, hj2⟩⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨j, hj1, hj2⟩)
    · intro hc ⟨_, hx⟩
      rcases hx with hx | ⟨j, _, hj1, hj2⟩
      · have := h2b hc; omega
      · have := (h1a j).2 hj1 hc (by omega)
        exact absurd (congrArg Fin.val this) (by simp; omega)
  · rintro ⟨⟨h1, h2, h3⟩, h4, h5⟩
    refine ⟨⟨fun j => ⟨fun k hj hk he => congrArg Fin.castSucc (h1 j k hj hk he), ?_⟩, ?_⟩,
      ⟨h2, ?_⟩, ⟨fun i => ?_, ?_⟩⟩
    · intro hj hc he
      exact absurd (h5 hc) (by
        intro hn; apply hn; exact ⟨by omega, Or.inr ⟨j, j.isLt, hj, by omega⟩⟩)
    · refine ⟨fun k hc hk he => ?_, fun _ _ _ => trivial⟩
      exact absurd (h5 hc) (by
        intro hn; apply hn; exact ⟨by omega, Or.inr ⟨k, k.isLt, hk, by omega⟩⟩)
    · intro hc
      by_contra hlt
      exact h5 hc ⟨by omega, Or.inl (by omega)⟩
    · rw [h3 i]
      constructor
      · rintro (h | ⟨j, hj⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨j, hj⟩)
      · rintro (h | ⟨j, hj⟩ | ⟨hc, he⟩)
        · exact Or.inl h
        · exact Or.inr ⟨j, hj⟩
        · have := i.isLt; omega
    · rw [h4]
      constructor
      · rintro ⟨_, h | ⟨j, _, hj1, hj2⟩⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨j, hj1, hj2⟩)
      · rintro (h | ⟨j, hj1, hj2⟩ | ⟨_, hc⟩)
        · exact ⟨le_refl _, Or.inl h⟩
        · exact ⟨le_refl _, Or.inr ⟨j, j.isLt, hj1, hj2⟩⟩
        · omega


def NG (m : ℕ) (t : Fin m → ℕ) : Prop :=
  ∀ k, 0 < k → k < m → st m t k ≠ Set.Ico k (k+3)

lemma NG_snoc (m : ℕ) (s : Fin m → ℕ) (c : ℕ) :
    NG (m+1) (Fin.snoc s c : Fin (m+1) → ℕ) ↔
      NG m s ∧ (0 < m → st m s m ≠ Set.Ico m (m+3)) := by
  constructor
  · intro h
    refine ⟨fun k hk hkm => ?_, fun hm => ?_⟩
    · rw [← st_snoc_le m s c k hkm.le]; exact h k hk (by omega)
    · rw [← st_snoc_le m s c m le_rfl]; exact h m hm (by omega)
  · rintro ⟨h1, h2⟩ k hk hkm
    rw [st_snoc_le m s c k (by omega)]
    rcases Nat.lt_or_ge k m with h | h
    · exact h1 k hk h
    · have : k = m := by omega
      subst this; exact h2 hk

def Q (m : ℕ) (S : Finset ℕ) : Set (Fin m → ℕ) :=
  {t | V m t ∧ NG m t ∧ st m t m = ↑S}

def Q' (m : ℕ) (S : Finset ℕ) : Set (Fin m → ℕ) :=
  {t | t ∈ Q m S ∧ (0 < m → (↑S : Set ℕ) ≠ Set.Ico m (m+3))}

def typ (m : ℕ) (S : Finset ℕ) : ℕ :=
  if m ∈ S then (if m + 1 ∈ S then (if m + 2 ∈ S then 3 else 2) else 1) else 0

def A : ℕ → ℕ → ℕ
  | 0, g => if g = 3 then 1 else 0
  | m+1, 0 => A m 0 + 3 * A m 1
  | m+1, 1 => A m 0 + A m 1 + 2 * A m 2
  | m+1, _ => A m 0 + A m 1 + A m 2 + (if m = 0 then A m 3 else 0)

def val (m g : ℕ) : ℕ := if 0 < m ∧ g = 3 then 0 else A m g

lemma setlem (X : Set ℕ) (S : Finset ℕ) (m y : ℕ) (hm : m ∉ S) (hy : y ≠ m) :
    (m ∈ X ∧ y ∉ X ∧ (X \ {m}) ∪ {x | x = y} = ↑S) ↔
      (y ∈ S ∧ X = ↑(insert m (S.erase y))) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    have h3' := fun x => Set.ext_iff.mp h3 x
    simp only [Set.mem_union, Set.mem_diff, Set.mem_singleton_iff, Set.mem_setOf_eq,
      Finset.mem_coe] at h3'
    refine ⟨(h3' y).1 (Or.inr rfl), ?_⟩
    ext x
    simp only [Finset.coe_insert, Finset.coe_erase, Set.mem_insert_iff, Set.mem_diff,
      Finset.mem_coe, Set.mem_singleton_iff]
    by_cases hxm : x = m
    · subst hxm; simp [h1]
    by_cases hxy : x = y
    · subst hxy; simp [h2, hxm]
    have := h3' x
    constructor
    · intro hx; right; exact ⟨this.1 (Or.inl ⟨hx, hxm⟩), hxy⟩
    · rintro (h | ⟨h, _⟩)
      · exact absurd h hxm
      · rcases this.2 h with ⟨h', _⟩ | h'
        · exact h'
        · exact absurd h' hxy
  · rintro ⟨h1, rfl⟩
    refine ⟨by simp, by simp [hy], ?_⟩
    ext x
    simp only [Finset.coe_insert, Finset.coe_erase, Set.mem_union, Set.mem_diff,
      Set.mem_insert_iff, Finset.mem_coe, Set.mem_singleton_iff, Set.mem_setOf_eq]
    by_cases hxm : x = m
    · subst hxm; simp [hm, hy.symm]
    by_cases hxy : x = y
    · subst hxy; simp [h1]
    simp [hxm, hxy]

lemma mem_Q_snoc (m : ℕ) (S : Finset ℕ) (hS : ∀ x ∈ S, m + 1 ≤ x) (s : Fin m → ℕ) (c : ℕ) :
    (Fin.snoc s c : Fin (m+1) → ℕ) ∈ Q (m+1) S ↔
      (c = 0 ∧ s ∈ Q' m S) ∨ (0 < c ∧ m + c ∈ S ∧ s ∈ Q' m (insert m (S.erase (m + c)))) := by
  have hmS : m ∉ S := fun h => by have := hS m h; omega
  simp only [Q, Q', Set.mem_setOf_eq, V_snoc, NG_snoc, st_snoc_succ]
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp only [lt_irrefl, false_and, Set.setOf_false, Set.union_empty, true_and, or_false,
      false_iff, IsEmpty.forall_iff, and_true]
    constructor
    · rintro ⟨⟨hV, hm⟩, ⟨hN, hG⟩, hst⟩
      have hst' : st m s m = ↑S := by
        rw [← hst]; ext x; simp only [Set.mem_diff, Set.mem_singleton_iff]
        constructor
        · intro hx; exact ⟨hx, fun h => hm (h ▸ hx)⟩
        · exact fun h => h.1
      exact ⟨⟨hV, hN, hst'⟩, fun h0 => hst' ▸ hG h0⟩
    · rintro ⟨⟨hV, hN, hst⟩, hG⟩
      have hm : m ∉ st m s m := by rw [hst]; exact_mod_cast hmS
      refine ⟨⟨hV, hm⟩, ⟨hN, fun h0 => hst ▸ hG h0⟩, ?_⟩
      rw [← hst]; ext x; simp only [Set.mem_diff, Set.mem_singleton_iff]
      constructor
      · exact fun h => h.1
      · intro hx; exact ⟨hx, fun h => hm (h ▸ hx)⟩
  · have hne : c ≠ 0 := by omega
    simp only [hc, true_iff, forall_const, true_and, hne, false_and, false_or]
    have key := setlem (st m s m) S m (m + c) hmS (by omega)
    constructor
    · rintro ⟨⟨hV, hm, hmc⟩, ⟨hN, hG⟩, hst⟩
      obtain ⟨hS1, hS2⟩ := key.1 ⟨hm, hmc, hst⟩
      exact ⟨hS1, ⟨hV, hN, hS2⟩, fun h0 => hS2 ▸ hG h0⟩
    · rintro ⟨hS1, ⟨hV, hN, hst⟩, hG⟩
      obtain ⟨hm, hmc, hst'⟩ := key.2 ⟨hS1, hst⟩
      exact ⟨⟨hV, hm, hmc⟩, ⟨hN, fun h0 => hst ▸ hG h0⟩, hst'⟩


lemma typ3_iff (m : ℕ) (S : Finset ℕ) (hc : S.card = 3) (hS : ∀ x ∈ S, m ≤ x) :
    (↑S : Set ℕ) = Set.Ico m (m+3) ↔ typ m S = 3 := by
  have ht : typ m S = 3 ↔ (m ∈ S ∧ m + 1 ∈ S ∧ m + 2 ∈ S) := by
    unfold typ; split_ifs <;> simp_all
  rw [ht]
  constructor
  · intro h
    have hm : ∀ x, x ∈ S ↔ m ≤ x ∧ x < m + 3 := fun x => by
      have := Set.ext_iff.mp h x; simpa using this
    exact ⟨(hm _).2 (by omega), (hm _).2 (by omega), (hm _).2 (by omega)⟩
  · rintro ⟨h1, h2, h3⟩
    have hsub : ({m, m+1, m+2} : Finset ℕ) ⊆ S := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hcard : ({m, m+1, m+2} : Finset ℕ).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp)]; simp
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hc, hcard])
    rw [← heq]; ext x; simp; omega

lemma Q'_eq (m : ℕ) (S : Finset ℕ) :
    Q' m S = if (0 < m ∧ (↑S : Set ℕ) = Set.Ico m (m+3)) then ∅ else Q m S := by
  split_ifs with h
  · ext t; simp only [Q', Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ h'; exact h' h.1 h.2
  · ext t; simp only [Q', Set.mem_setOf_eq, and_iff_left_iff_imp]
    intro _ h0 h1; exact h ⟨h0, h1⟩

lemma Q'_count (m : ℕ) (S : Finset ℕ) (hc : S.card = 3) (hS : ∀ x ∈ S, m ≤ x)
    (h : (Q m S).Finite ∧ (Q m S).ncard = A m (typ m S)) :
    (Q' m S).Finite ∧ (Q' m S).ncard = val m (typ m S) := by
  have e := typ3_iff m S hc hS
  rw [Q'_eq, val]
  by_cases h0 : 0 < m ∧ (↑S : Set ℕ) = Set.Ico m (m+3)
  · have h3 : 0 < m ∧ typ m S = 3 := ⟨h0.1, e.1 h0.2⟩
    rw [if_pos h0, if_pos h3]; simp
  · have h3 : ¬ (0 < m ∧ typ m S = 3) := fun h' => h0 ⟨h'.1, e.2 h'.2⟩
    rw [if_neg h0, if_neg h3]; exact h

lemma snoc_inj (m c : ℕ) : Function.Injective (fun s : Fin m → ℕ => (Fin.snoc s c : Fin (m+1) → ℕ)) := by
  intro a b h
  have := congrArg (fun t : Fin (m+1) → ℕ => Fin.init t) h
  simpa using this

lemma mem_img (m c c0 : ℕ) (X : Set (Fin m → ℕ)) (s0 : Fin m → ℕ) :
    (Fin.snoc s0 c0 : Fin (m+1) → ℕ) ∈ (fun s : Fin m → ℕ => (Fin.snoc s c : Fin (m+1) → ℕ)) '' X ↔
      c0 = c ∧ s0 ∈ X := by
  constructor
  · rintro ⟨s, hs, he⟩
    have h1 := congrArg (fun t : Fin (m+1) → ℕ => Fin.init t) he
    have h2 := congrArg (fun t : Fin (m+1) → ℕ => t (Fin.last m)) he
    simp only [Fin.init_snoc, Fin.snoc_last] at h1 h2
    exact ⟨h2.symm, h1 ▸ hs⟩
  · rintro ⟨rfl, h⟩; exact ⟨s0, h, rfl⟩

lemma disj_img (m c1 c2 : ℕ) (h : c1 ≠ c2) (X Y : Set (Fin m → ℕ)) :
    Disjoint ((fun s : Fin m → ℕ => (Fin.snoc s c1 : Fin (m+1) → ℕ)) '' X)
      ((fun s : Fin m → ℕ => (Fin.snoc s c2 : Fin (m+1) → ℕ)) '' Y) := by
  rw [Set.disjoint_left]
  rintro t ⟨s, _, rfl⟩ ⟨s', _, he⟩
  have h2 := congrArg (fun t : Fin (m+1) → ℕ => t (Fin.last m)) he
  simp only [Fin.snoc_last] at h2
  exact h h2.symm


lemma A_succ_two (m : ℕ) : A (m+1) 2 = A m 0 + A m 1 + A m 2 + (if m = 0 then A m 3 else 0) := rfl
lemma A_succ_three (m : ℕ) : A (m+1) 3 = A m 0 + A m 1 + A m 2 + (if m = 0 then A m 3 else 0) := rfl
lemma A_succ_zero (m : ℕ) : A (m+1) 0 = A m 0 + 3 * A m 1 := rfl
lemma A_succ_one (m : ℕ) : A (m+1) 1 = A m 0 + A m 1 + 2 * A m 2 := rfl

lemma typ_eq (m : ℕ) (S : Finset ℕ) : typ m S =
    if m ∈ S then (if m + 1 ∈ S then (if m + 2 ∈ S then 3 else 2) else 1) else 0 := rfl

lemma arith_ord (m a b c : ℕ) (hab : a < b) (hbc : b < c) (ha : m + 1 ≤ a) :
    val m (typ m {a, b, c}) + ∑ x ∈ ({a, b, c} : Finset ℕ),
      val m (typ m (insert m (({a, b, c} : Finset ℕ).erase x)))
      = A (m+1) (typ (m+1) {a, b, c}) := by
  rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
    Finset.sum_singleton]
  have ea : ({a, b, c} : Finset ℕ).erase a = {b, c} := by ext x; simp; omega
  have eb : ({a, b, c} : Finset ℕ).erase b = {a, c} := by ext x; simp; omega
  have ec : ({a, b, c} : Finset ℕ).erase c = {a, b} := by ext x; simp; omega
  rw [ea, eb, ec]
  simp only [typ_eq, Finset.mem_insert, Finset.mem_singleton]
  by_cases h1 : a = m + 1 <;> by_cases h2 : b = m + 2 <;> by_cases h3 : c = m + 3 <;>
  by_cases h0 : m = 0 <;>
  simp (disch := omega) only [if_pos, if_neg, val, A_succ_zero, A_succ_one, A_succ_two,
    A_succ_three, and_true, true_and, and_false, false_and, true_or, or_true, ite_true, ite_false, eq_self_iff_true] <;> omega


lemma arith (m : ℕ) (S : Finset ℕ) (hc : S.card = 3) (hS : ∀ x ∈ S, m + 1 ≤ x) :
    val m (typ m S) + ∑ x ∈ S, val m (typ m (insert m (S.erase x)))
      = A (m+1) (typ (m+1) S) := by
  obtain ⟨p, q, r, hpq, hpr, hqr, rfl⟩ := Finset.card_eq_three.mp hc
  have hp := hS p (by simp)
  have hq := hS q (by simp)
  have hr := hS r (by simp)
  have hsort : ∃ a b c, a < b ∧ b < c ∧ m + 1 ≤ a ∧ ({p, q, r} : Finset ℕ) = {a, b, c} := by
    rcases lt_or_gt_of_ne hpq with h1 | h1 <;> rcases lt_or_gt_of_ne hpr with h2 | h2 <;>
      rcases lt_or_gt_of_ne hqr with h3 | h3 <;>
      first
      | exact ⟨p, q, r, by omega, by omega, by omega, by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; all_goals (constructor <;> intro h <;> omega)⟩
      | exact ⟨p, r, q, by omega, by omega, by omega, by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; all_goals (constructor <;> intro h <;> omega)⟩
      | exact ⟨q, p, r, by omega, by omega, by omega, by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; all_goals (constructor <;> intro h <;> omega)⟩
      | exact ⟨q, r, p, by omega, by omega, by omega, by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; all_goals (constructor <;> intro h <;> omega)⟩
      | exact ⟨r, p, q, by omega, by omega, by omega, by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; all_goals (constructor <;> intro h <;> omega)⟩
      | exact ⟨r, q, p, by omega, by omega, by omega, by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; all_goals (constructor <;> intro h <;> omega)⟩
      | omega
  obtain ⟨a, b, c, hab, hbc, ha, he⟩ := hsort
  rw [he]
  exact arith_ord m a b c hab hbc ha

lemma pred_card (m : ℕ) (S : Finset ℕ) (hc : S.card = 3) (hS : ∀ x ∈ S, m + 1 ≤ x)
    (x : ℕ) (hx : x ∈ S) :
    (insert m (S.erase x)).card = 3 ∧ ∀ y ∈ insert m (S.erase x), m ≤ y := by
  have hm : m ∉ S.erase x := fun h => by have := hS m (Finset.mem_of_mem_erase h); omega
  refine ⟨?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hm, Finset.card_erase_of_mem hx, hc]
  · intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact le_rfl
    · have := hS y (Finset.mem_of_mem_erase hy); omega

lemma step (m : ℕ)
    (IH : ∀ S : Finset ℕ, S.card = 3 → (∀ x ∈ S, m ≤ x) →
      (Q m S).Finite ∧ (Q m S).ncard = A m (typ m S))
    (S : Finset ℕ) (hc : S.card = 3) (hS : ∀ x ∈ S, m + 1 ≤ x) :
    (Q (m+1) S).Finite ∧ (Q (m+1) S).ncard = A (m+1) (typ (m+1) S) := by
  have har := arith m S hc hS
  have hS0 : ∀ x ∈ S, m ≤ x := fun x hx => by have := hS x hx; omega
  obtain ⟨p, q, r, hpq, hpr, hqr, rfl⟩ := Finset.card_eq_three.mp hc
  have hp := hS p (by simp)
  have hq := hS q (by simp)
  have hr := hS r (by simp)
  set S : Finset ℕ := {p, q, r} with hSdef
  have pmem : p ∈ S := by simp [hSdef]
  have qmem : q ∈ S := by simp [hSdef]
  have rmem : r ∈ S := by simp [hSdef]
  have C0 := Q'_count m S hc hS0 (IH S hc hS0)
  have Cp := Q'_count m _ (pred_card m S hc hS p pmem).1 (pred_card m S hc hS p pmem).2
    (IH _ (pred_card m S hc hS p pmem).1 (pred_card m S hc hS p pmem).2)
  have Cq := Q'_count m _ (pred_card m S hc hS q qmem).1 (pred_card m S hc hS q qmem).2
    (IH _ (pred_card m S hc hS q qmem).1 (pred_card m S hc hS q qmem).2)
  have Cr := Q'_count m _ (pred_card m S hc hS r rmem).1 (pred_card m S hc hS r rmem).2
    (IH _ (pred_card m S hc hS r rmem).1 (pred_card m S hc hS r rmem).2)
  let f : ℕ → (Fin m → ℕ) → (Fin (m+1) → ℕ) := fun c s => Fin.snoc s c
  have hset : Q (m+1) S =
      f 0 '' Q' m S ∪ f (p - m) '' Q' m (insert m (S.erase p)) ∪
        f (q - m) '' Q' m (insert m (S.erase q)) ∪ f (r - m) '' Q' m (insert m (S.erase r)) := by
    ext t
    rw [← Fin.snoc_init_self t]
    simp only [Set.mem_union, f, mem_img, mem_Q_snoc m S hS]
    generalize Fin.init t = s
    generalize t (Fin.last m) = c
    constructor
    · rintro (h | ⟨hc0, hmem, hs⟩)
      · exact Or.inl (Or.inl (Or.inl h))
      · have hmem' : m + c = p ∨ m + c = q ∨ m + c = r := by simpa [hSdef] using hmem
        rcases hmem' with h | h | h
        · rw [h] at hs; exact Or.inl (Or.inl (Or.inr ⟨by omega, hs⟩))
        · rw [h] at hs; exact Or.inl (Or.inr ⟨by omega, hs⟩)
        · rw [h] at hs; exact Or.inr ⟨by omega, hs⟩
    · rintro (((h | ⟨hc0, hs⟩) | ⟨hc0, hs⟩) | ⟨hc0, hs⟩)
      · exact Or.inl h
      · have e : m + c = p := by omega
        exact Or.inr ⟨by omega, e ▸ pmem, e ▸ hs⟩
      · have e : m + c = q := by omega
        exact Or.inr ⟨by omega, e ▸ qmem, e ▸ hs⟩
      · have e : m + c = r := by omega
        exact Or.inr ⟨by omega, e ▸ rmem, e ▸ hs⟩
  have F0 := C0.1.image (f 0)
  have Fp := Cp.1.image (f (p - m))
  have Fq := Cq.1.image (f (q - m))
  have Fr := Cr.1.image (f (r - m))
  have d01 := disj_img m 0 (p - m) (by omega) (Q' m S) (Q' m (insert m (S.erase p)))
  have d02 := disj_img m 0 (q - m) (by omega) (Q' m S) (Q' m (insert m (S.erase q)))
  have d03 := disj_img m 0 (r - m) (by omega) (Q' m S) (Q' m (insert m (S.erase r)))
  have d12 := disj_img m (p - m) (q - m) (by omega) (Q' m (insert m (S.erase p)))
    (Q' m (insert m (S.erase q)))
  have d13 := disj_img m (p - m) (r - m) (by omega) (Q' m (insert m (S.erase p)))
    (Q' m (insert m (S.erase r)))
  have d23 := disj_img m (q - m) (r - m) (by omega) (Q' m (insert m (S.erase q)))
    (Q' m (insert m (S.erase r)))
  rw [hset]
  refine ⟨((F0.union Fp).union Fq).union Fr, ?_⟩
  rw [Set.ncard_union_eq (Set.disjoint_union_left.2 ⟨Set.disjoint_union_left.2 ⟨d03, d13⟩, d23⟩)
      ((F0.union Fp).union Fq) Fr,
    Set.ncard_union_eq (Set.disjoint_union_left.2 ⟨d02, d12⟩) (F0.union Fp) Fq,
    Set.ncard_union_eq d01 F0 Fp,
    Set.ncard_image_of_injective _ (snoc_inj m 0),
    Set.ncard_image_of_injective _ (snoc_inj m (p - m)),
    Set.ncard_image_of_injective _ (snoc_inj m (q - m)),
    Set.ncard_image_of_injective _ (snoc_inj m (r - m)),
    C0.2, Cp.2, Cq.2, Cr.2, ← har]
  rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
    Finset.sum_singleton]
  ring

lemma base (S : Finset ℕ) (hc : S.card = 3) :
    (Q 0 S).Finite ∧ (Q 0 S).ncard = A 0 (typ 0 S) := by
  have e := typ3_iff 0 S hc (fun x _ => Nat.zero_le x)
  have hst : ∀ t : Fin 0 → ℕ, st 0 t 0 = Set.Ico 0 (0 + 3) := by
    intro t; ext x; simp [st]
  have hQ : Q 0 S = {t | Set.Ico 0 (0 + 3) = (↑S : Set ℕ)} := by
    ext t
    simp only [Q, Set.mem_setOf_eq, hst t]
    constructor
    · exact fun h => h.2.2
    · intro h
      refine ⟨⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩, fun k hk hk0 => ?_, h⟩
      omega
  refine ⟨Set.toFinite _, ?_⟩
  rw [hQ]
  by_cases h : Set.Ico 0 (0 + 3) = (↑S : Set ℕ)
  · have h3 := e.1 h.symm
    simp only [h, Set.setOf_true, Set.ncard_univ, Nat.card_unique, A, h3, if_true]
  · have h3 : typ 0 S ≠ 3 := fun h' => h (e.2 h').symm
    simp only [h, Set.setOf_false, Set.ncard_empty, A, h3, if_false]

lemma count (m : ℕ) : ∀ S : Finset ℕ, S.card = 3 → (∀ x ∈ S, m ≤ x) →
    (Q m S).Finite ∧ (Q m S).ncard = A m (typ m S) := by
  induction m with
  | zero => intro S hc _; exact base S hc
  | succ m ih => intro S hc hS; exact step m ih S hc hS

lemma groundAt_iff (n : ℕ) (t : Fin n → ℕ) (k : ℕ) :
    GroundAt n t k ↔ st n t k = Set.Ico k (k+3) := by
  constructor
  · intro h; ext x
    simp only [st, Set.mem_setOf_eq, Set.mem_Ico]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, (h x h1).1 h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, (h x h1).2 h2⟩
  · intro h x hx
    have := Set.ext_iff.mp h x
    simp only [st, Set.mem_setOf_eq, Set.mem_Ico] at this
    constructor
    · intro h2; exact (this.1 ⟨hx, h2⟩).2
    · intro h2; exact (this.2 ⟨hx, h2⟩).2

lemma a_eq (n : ℕ) : a n = A n 3 := by
  have hc : ({n, n+1, n+2} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp)]; simp
  have hS : ∀ x ∈ ({n, n+1, n+2} : Finset ℕ), n ≤ x := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; omega
  have ht : typ n {n, n+1, n+2} = 3 := by simp [typ]
  have hcoe : ((({n, n+1, n+2} : Finset ℕ)) : Set ℕ) = Set.Ico n (n+3) := by
    ext x; simp; omega
  have hset : {t : Fin n → ℕ | IsGroundState n t ∧ Indecomposable n t} = Q n {n, n+1, n+2} := by
    ext t
    simp only [Set.mem_setOf_eq, IsGroundState, Indecomposable, Q, V, NG, hcoe, groundAt_iff]
    tauto
  unfold a
  rw [hset, (count n _ hc hS).2, ht]

lemma A_rec (k : ℕ) : A (k+4) 3 = 3 * A (k+3) 3 + 2 * A (k+2) 3 + 2 * A (k+1) 3 := by
  have h1 : k + 3 ≠ 0 := by omega
  have h2 : k + 2 ≠ 0 := by omega
  have h3 : k + 1 ≠ 0 := by omega
  have e1 : A (k+4) 3 = A (k+3) 0 + A (k+3) 1 + A (k+3) 2 + (if k + 3 = 0 then A (k+3) 3 else 0) :=
    A_succ_three (k+3)
  have e2 : A (k+3) 0 = A (k+2) 0 + 3 * A (k+2) 1 := A_succ_zero (k+2)
  have e3 : A (k+3) 1 = A (k+2) 0 + A (k+2) 1 + 2 * A (k+2) 2 := A_succ_one (k+2)
  have e4 : A (k+3) 2 = A (k+2) 0 + A (k+2) 1 + A (k+2) 2 + (if k + 2 = 0 then A (k+2) 3 else 0) :=
    A_succ_two (k+2)
  have e5 : A (k+3) 3 = A (k+2) 0 + A (k+2) 1 + A (k+2) 2 + (if k + 2 = 0 then A (k+2) 3 else 0) :=
    A_succ_three (k+2)
  have e6 : A (k+2) 0 = A (k+1) 0 + 3 * A (k+1) 1 := A_succ_zero (k+1)
  have e7 : A (k+2) 1 = A (k+1) 0 + A (k+1) 1 + 2 * A (k+1) 2 := A_succ_one (k+1)
  have e8 : A (k+2) 2 = A (k+1) 0 + A (k+1) 1 + A (k+1) 2 + (if k + 1 = 0 then A (k+1) 3 else 0) :=
    A_succ_two (k+1)
  have e9 : A (k+2) 3 = A (k+1) 0 + A (k+1) 1 + A (k+1) 2 + (if k + 1 = 0 then A (k+1) 3 else 0) :=
    A_succ_three (k+1)
  have e10 : A (k+1) 3 = A (k+1) 2 := rfl
  simp only [h1, h2, h3, if_false, add_zero] at e1 e4 e5 e8 e9
  omega

theorem solution_main : a 1 = 1 ∧ a 2 = 1 ∧ a 3 = 3 ∧
    ∀ n : ℕ, 4 ≤ n → a n = 3 * a (n - 1) + 2 * a (n - 2) + 2 * a (n - 3) := by
  refine ⟨by rw [a_eq]; rfl, by rw [a_eq]; rfl, by rw [a_eq]; rfl, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  rw [a_eq, a_eq, a_eq, a_eq]
  have e1 : k + 4 - 1 = k + 3 := by omega
  have e2 : k + 4 - 2 = k + 2 := by omega
  have e3 : k + 4 - 3 = k + 1 := by omega
  rw [e1, e2, e3]
  exact A_rec k

end OMA.S_oeis_a084519_c2


namespace OMA.A084519c2Round

theorem Bbd (B : ℝ) (h0 : 0 < B) (hB : B ^ 3 - 3 * B ^ 2 - 2 * B - 2 = 0) :
    3.688 < B ∧ B < 3.690 := by
  constructor
  · by_contra h
    have h := not_lt.1 h
    have : B ^ 3 - 3 * B ^ 2 - 2 * B - 2 < 0 := by
      nlinarith [sq_nonneg B, mul_pos h0 h0, mul_nonneg (sub_nonneg.2 h) (sq_nonneg B), mul_nonneg (sub_nonneg.2 h) h0.le]
    linarith
  · by_contra h
    have h := not_lt.1 h
    have : B ^ 3 - 3 * B ^ 2 - 2 * B - 2 > 0 := by
      nlinarith [sq_nonneg B, mul_nonneg (sub_nonneg.2 h) (sq_nonneg B), mul_nonneg (sub_nonneg.2 h) h0.le]
    linarith

theorem A_eq (A B : ℝ) (h0 : 0 < B) (hB : B ^ 3 - 3 * B ^ 2 - 2 * B - 2 = 0)
    (hA0 : 0 < A) (hA : 118 * A ^ 3 + 118 * A ^ 2 + 35 * A - 3 = 0) :
    A = (17 * B ^ 2 - 41 * B - 72) / 118 := by
  obtain ⟨b1, b2⟩ := Bbd B h0 hB
  set U := (17 * B ^ 2 - 41 * B - 72) / 118 with hUdef
  have hU : 118 * U ^ 3 + 118 * U ^ 2 + 35 * U - 3 = 0 := by
    rw [hUdef]
    linear_combination (4913*B^3/13924 - 5202*B^2/3481 + 4811*B/13924 + 25167/6962) * hB
  have hUpos : 0 < U := by rw [hUdef]; nlinarith
  have hprod : (A - U) * (118 * (A ^ 2 + A * U + U ^ 2) + 118 * (A + U) + 35) = 0 := by
    linear_combination hA - hU
  have hpos : 0 < 118 * (A ^ 2 + A * U + U ^ 2) + 118 * (A + U) + 35 := by positivity
  have := (mul_eq_zero.1 hprod).resolve_right hpos.ne'
  linarith

theorem pbounds (B : ℝ) (b1 : 3.688 < B) (b2 : B < 3.690) :
    (-190 * B ^ 2 + 722 * B - 56) / 59 < 0.6 ∧
    0 < 1 - (-4 * B ^ 2 + 27 * B + 10) / 59 ∧ 1 - (-4 * B ^ 2 + 27 * B + 10) / 59 < 1 / 2 ∧
    -1/2 < 3 - (15 * B ^ 2 + 2 * B - 8) / 59 ∧ 3 - (15 * B ^ 2 + 2 * B - 8) / 59 < 0 ∧
    0 ≤ (5 * B ^ 2 - 19 * B + 17) / 59 + 1 / 2 ∧ (5 * B ^ 2 - 19 * B + 17) / 59 + 1 / 2 < 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (B - 3.688), mul_pos (sub_pos.2 b1) (sub_pos.2 b2)]

theorem round_part (s : ℕ → ℕ) (h1 : s 1 = 1) (h2 : s 2 = 1) (h3 : s 3 = 3)
    (hr : ∀ n : ℕ, 4 ≤ n → s n = 3 * s (n - 1) + 2 * s (n - 2) + 2 * s (n - 3))
    (A B : ℝ) (h0 : 0 < B) (hB : B ^ 3 - 3 * B ^ 2 - 2 * B - 2 = 0)
    (hA0 : 0 < A) (hA : 118 * A ^ 3 + 118 * A ^ 2 + 35 * A - 3 = 0) :
    (∀ n : ℕ, 2 ≤ n → (s n : ℤ) = ⌊A * B ^ n + 1 / 2⌋) ∧
      (s 1 : ℤ) ≠ ⌊A * B ^ 1 + 1 / 2⌋ := by
  obtain ⟨b1, b2⟩ := Bbd B h0 hB
  obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := pbounds B b1 b2
  have hAe := A_eq A B h0 hB hA0 hA
  have h4 : s 4 = 13 := by rw [hr 4 le_rfl]; simp [h1, h2, h3]
  have hAB1 : A * B ^ 1 = (5 * B ^ 2 - 19 * B + 17) / 59 := by
    rw [hAe]; linear_combination (17 / 118 : ℝ) * hB
  have hAB2 : A * B ^ 2 = (-4 * B ^ 2 + 27 * B + 10) / 59 := by
    rw [hAe]; linear_combination (17 * B / 118 + 5 / 59) * hB
  have hAB3 : A * B ^ 3 = (15 * B ^ 2 + 2 * B - 8) / 59 := by
    rw [hAe]; linear_combination (17 * B ^ 2 / 118 + 5 * B / 59 - 4 / 59) * hB
  have hAB4 : A * B ^ 4 = (47 * B ^ 2 + 22 * B + 30) / 59 := by
    rw [hAe]; linear_combination (17 * B ^ 3 / 118 + 5 * B ^ 2 / 59 - 4 * B / 59 + 15 / 59) * hB
  set e : ℕ → ℝ := fun n => (s n : ℝ) - A * B ^ n with he
  clear_value e
  have hrec : ∀ n : ℕ, 1 ≤ n → e (n + 3) = 3 * e (n + 2) + 2 * e (n + 1) + 2 * e n := by
    intro n hn
    have := hr (n + 3) (by omega)
    simp only [show n + 3 - 1 = n + 2 by omega, show n + 3 - 2 = n + 1 by omega,
      show n + 3 - 3 = n by omega] at this
    have hc : (s (n + 3) : ℝ) = 3 * s (n + 2) + 2 * s (n + 1) + 2 * s n := by exact_mod_cast this
    simp only [he]
    rw [hc]
    linear_combination (-A * B ^ n) * hB
  set w : ℕ → ℝ := fun n => B * e (n + 2) + B * (B - 3) * e (n + 1) + 2 * e n with hw
  clear_value w
  have hw1 : w 1 = 0 := by
    simp only [hw, he]
    simp only [show (1 + 2 = 3) from rfl, show (1 + 1 = 2) from rfl, h1, h2, h3]
    rw [hAB1, hAB2, hAB3]
    push_cast
    linear_combination (4 * B / 59 - 42 / 59) * hB
  have hwz : ∀ n : ℕ, 1 ≤ n → w n = 0 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact hw1
    | succ n hn ih =>
      have hs : w (n + 1) = B * w n := by
        simp only [hw]
        have := hrec n hn
        simp only [show n + 1 + 2 = n + 3 by omega, show n + 1 + 1 = n + 2 by omega]
        linear_combination B * this - e (n + 1) * hB
      rw [hs, ih, mul_zero]
  set Q : ℕ → ℝ := fun n => B * e (n + 1) ^ 2 + B * (B - 3) * e (n + 1) * e n + 2 * e n ^ 2 with hQ
  clear_value Q
  have hQs : ∀ n : ℕ, 1 ≤ n → B * Q (n + 1) = 2 * Q n := by
    intro n hn
    have := hwz n hn
    simp only [hQ]
    simp only [hw] at this
    simp only [show n + 1 + 1 = n + 2 by omega]
    linear_combination (B * e (n + 2) - 2 * e n) * this
  have hk : 22.4 ≤ 8 * B - (B * (B - 3)) ^ 2 := by
    have c1 : B * (B - 3) < 2.55 := by nlinarith
    have c2 : 0 < B * (B - 3) := by nlinarith
    nlinarith
  have hQlow : ∀ n : ℕ, 22.4 * e (n + 1) ^ 2 ≤ 8 * Q n := by
    intro n
    simp only [hQ]
    nlinarith only [hk, sq_nonneg (4 * e n + B * (B - 3) * e (n + 1)), sq_nonneg (e (n + 1))]
  have hQdec : ∀ n : ℕ, 3 ≤ n → Q n ≤ Q 3 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      have := hQs n (by omega)
      have hq0 : 0 ≤ Q n := by nlinarith only [hQlow n, sq_nonneg (e (n + 1))]
      have : Q (n + 1) ≤ Q n := by
        by_contra hc
        have hc := not_le.1 hc
        have : B * Q n < B * Q (n + 1) := mul_lt_mul_of_pos_left hc h0
        nlinarith only [this, hq0, b1, hQs n (by omega)]
      linarith
  have he2 : e 2 = 1 - (-4 * B ^ 2 + 27 * B + 10) / 59 := by simp only [he, h2]; rw [hAB2]; norm_num
  have he3 : e 3 = 3 - (15 * B ^ 2 + 2 * B - 8) / 59 := by simp only [he, h3]; rw [hAB3]; norm_num
  have he4 : e 4 = 13 - (47 * B ^ 2 + 22 * B + 30) / 59 := by simp only [he, h4]; rw [hAB4]; norm_num
  have hQ3 : Q 3 = (-190 * B ^ 2 + 722 * B - 56) / 59 := by
    simp only [hQ]
    simp only [show 3 + 1 = 4 from rfl]
    rw [he3, he4]
    linear_combination (705*B^3/3481 + 2633*B^2/3481 - 9151*B/3481 - 35877/3481) * hB
  have hQ3b : Q 3 < 0.6 := by rw [hQ3]; exact p1
  have hsmall : ∀ n : ℕ, 2 ≤ n → e n ^ 2 < 1 / 4 := by
    intro n hn
    rcases (show n = 2 ∨ n = 3 ∨ 4 ≤ n by omega) with rfl | rfl | h
    · rw [he2]; nlinarith only [p2, p3]
    · rw [he3]; nlinarith only [p4, p5]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have x1 := hQlow m
      have x2 := hQdec m (by omega)
      nlinarith only [x1, x2, hQ3b]
  refine ⟨fun n hn => ?_, ?_⟩
  · have hs := hsmall n hn
    have hlt : |e n| < 1 / 2 := by
      have := abs_lt_of_sq_lt_sq' (show e n ^ 2 < (1/2) ^ 2 by norm_num; linarith) (by norm_num)
      exact abs_lt.2 this
    rw [abs_lt] at hlt
    simp only [he] at hlt
    symm
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith [hlt.1, hlt.2]
  · rw [hAB1, h1]
    rw [show ⌊(5 * B ^ 2 - 19 * B + 17) / 59 + 1 / 2⌋ = (0 : ℤ) by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith only [p6, p7]]
    norm_num

theorem existsB : ∃! B : ℝ, 0 < B ∧ B ^ 3 - 3 * B ^ 2 - 2 * B - 2 = 0 := by
  obtain ⟨B, hBI, hBf⟩ : (0:ℝ) ∈ (fun x : ℝ => x ^ 3 - 3 * x ^ 2 - 2 * x - 2) '' Set.Icc 3 4 := by
    apply intermediate_value_Icc (by norm_num : (3:ℝ) ≤ 4) (by fun_prop)
    norm_num
  refine ⟨B, ⟨by linarith [hBI.1], hBf⟩, ?_⟩
  rintro C ⟨hC0, hC⟩
  have hB0 : 0 < B := by linarith [hBI.1]
  obtain ⟨c1, c2⟩ := Bbd C hC0 hC
  obtain ⟨d1, d2⟩ := Bbd B hB0 hBf
  have hprod : (C - B) * (C ^ 2 + C * B + B ^ 2 - 3 * (C + B) - 2) = 0 := by
    simp only at hBf; linear_combination hC - hBf
  have hpos : 0 < C ^ 2 + C * B + B ^ 2 - 3 * (C + B) - 2 := by nlinarith
  have := (mul_eq_zero.1 hprod).resolve_right hpos.ne'
  linarith

theorem existsA : ∃! A : ℝ, 0 < A ∧ 118 * A ^ 3 + 118 * A ^ 2 + 35 * A - 3 = 0 := by
  obtain ⟨A, hAI, hAf⟩ : (0:ℝ) ∈ (fun x : ℝ => 118 * x ^ 3 + 118 * x ^ 2 + 35 * x - 3) '' Set.Icc 0 1 := by
    apply intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1) (by fun_prop)
    norm_num
  have hA0 : 0 < A := by
    rcases hAI.1.lt_or_eq with h | h
    · exact h
    · subst h; norm_num at hAf
  refine ⟨A, ⟨hA0, hAf⟩, ?_⟩
  rintro C ⟨hC0, hC⟩
  obtain ⟨B, ⟨hB0, hB⟩, -⟩ := existsB
  rw [A_eq C B hB0 hB hC0 hC, A_eq A B hB0 hB hA0 hAf]

end OMA.A084519c2Round

open OMA.A084519c2Round in
theorem OMA.solution : type_of% @OMA.S_oeis_a084519_c2.main := by
  have h := OMA.S_oeis_a084519_c2.solution_main
  refine ⟨h, existsB, existsA, fun A B hB0 hB hA0 hA => ?_⟩
  exact round_part OMA.S_oeis_a084519_c2.a h.1 h.2.1 h.2.2.1 h.2.2.2 A B hB0 hB hA0 hA
