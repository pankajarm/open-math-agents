import OMAStatements.S_oeis_a284844_c2
import Mathlib

/-!
Proof of oeis-a284844-c2.

Rotation reduces the count to permutations that start with the value 0 (`card_rot`), written as
lists with a neighbour condition. Among the forbidden pairs (a, a + k), a < r, take the one with the
largest a: lists that break only this pair correspond, by deleting a + k, to lists on one element
less with one pair less (`card_Lst_step`), so the counts are iterated differences of the factorials
(`card_Lst`, `dd`). These satisfy a second order recurrence (`dd_two`) and the alternating sum
formula (`dd_sum`).
-/

namespace OMA.P_oeis_a284844_c2
open OMA.S_oeis_a284844_c2

section lists
open Finset
open Classical

/-- all arrangements of a finite set of numbers as lists -/
noncomputable def permsF (S : Finset ℕ) : Finset (List ℕ) := S.toList.permutations.toFinset

lemma mem_permsF {S : Finset ℕ} {l : List ℕ} : l ∈ permsF S ↔ l.Nodup ∧ ∀ a, a ∈ l ↔ a ∈ S := by
  rw [permsF, List.mem_toFinset, List.mem_permutations]
  constructor
  · intro h
    exact ⟨h.nodup_iff.2 S.nodup_toList, fun a => by rw [h.mem_iff, Finset.mem_toList]⟩
  · rintro ⟨hn, hm⟩
    exact (List.perm_ext_iff_of_nodup hn S.nodup_toList).2 (fun a => by rw [hm, Finset.mem_toList])

lemma card_permsF (S : Finset ℕ) : (permsF S).card = S.card.factorial := by
  rw [permsF, List.toFinset_card_of_nodup (List.nodup_permutations _ S.nodup_toList),
    List.length_permutations, Finset.length_toList]

/-- the neighbour condition: the pairs `a, a + k` with `a < r` are forbidden -/
def Rel (k r : ℕ) (a b : ℕ) : Prop := ¬ (b = a + k ∧ a < r)

/-- arrangements of `S` that start with 0 and satisfy the neighbour condition -/
noncomputable def Lst (k r : ℕ) (S : Finset ℕ) : Finset (List ℕ) :=
  (permsF S).filter (fun l => l.head? = some 0 ∧ l.IsChain (Rel k r))

lemma mem_Lst {k r : ℕ} {S : Finset ℕ} {l : List ℕ} : l ∈ Lst k r S ↔
    (l.Nodup ∧ ∀ a, a ∈ l ↔ a ∈ S) ∧ l.head? = some 0 ∧ l.IsChain (Rel k r) := by
  rw [Lst, mem_filter, mem_permsF]

/-- insert `b` right after the first `a` -/
def ins (a b : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => if x = a then x :: b :: xs else x :: ins a b xs

lemma ins_eq (a b : ℕ) (u v : List ℕ) (h : a ∉ u) : ins a b (u ++ a :: v) = u ++ a :: b :: v := by
  induction u with
  | nil => simp [ins]
  | cons x xs ih =>
    simp only [List.mem_cons, not_or] at h
    rw [List.cons_append, ins, if_neg (fun e => h.1 e.symm), ih h.2, List.cons_append]

lemma chain_iff (k r : ℕ) (u v : List ℕ) :
    (u ++ r :: (r + k) :: v).IsChain (Rel k r) ↔ (u ++ r :: v).IsChain (Rel k r) := by
  have h1 : ∀ y, Rel k r r y := fun y h => absurd h.2 (lt_irrefl r)
  have h2 : ∀ y, Rel k r (r + k) y := fun y h => absurd h.2 (by omega)
  rw [List.isChain_append_cons_cons, List.isChain_split (l₂ := v)]
  cases v with
  | nil => simp [h1]
  | cons y w =>
    rw [List.isChain_cons_cons, List.isChain_cons_cons]
    simp [h1, h2]

lemma card_Lst_step (k r : ℕ) (hk : 1 ≤ k) (S : Finset ℕ) (hS : ∀ j, j < r + 1 + k → j ∈ S) :
    (Lst k r S).card = (Lst k (r + 1) S).card + (Lst k r (S.erase (r + k))).card := by
  have hrS : r ∈ S := hS r (by omega)
  have hrk : r + k ∈ S := hS _ (by omega)
  have hsplit : (Lst k r S).card = ((Lst k r S).filter (fun l => l.IsChain (Rel k (r + 1)))).card +
      ((Lst k r S).filter (fun l => ¬ l.IsChain (Rel k (r + 1)))).card :=
    (Finset.card_filter_add_card_filter_not _).symm
  rw [hsplit]
  congr 1
  · congr 1
    ext l
    rw [mem_filter, mem_Lst, mem_Lst]
    constructor
    · rintro ⟨⟨h1, h2, -⟩, h3⟩
      exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨h1, h2, h3.imp ?_⟩, h3⟩
      intro a b hab h
      exact hab ⟨h.1, by omega⟩
  · symm
    have dec : ∀ l ∈ Lst k r (S.erase (r + k)), ∃ u v, l = u ++ r :: v ∧ r ∉ u ∧ r + k ∉ u ∧ r + k ∉ v := by
      intro l hl
      rw [mem_Lst] at hl
      obtain ⟨⟨hn, hm⟩, -, -⟩ := hl
      have hr : r ∈ l := (hm r).2 (mem_erase.2 ⟨by omega, hrS⟩)
      obtain ⟨u, v, rfl⟩ := List.append_of_mem hr
      have hnot : r + k ∉ u ++ r :: v := fun h => (mem_erase.1 ((hm _).1 h)).1 rfl
      simp only [List.mem_append, List.mem_cons, not_or] at hnot
      refine ⟨u, v, rfl, ?_, hnot.1, hnot.2.2⟩
      intro h
      exact (List.nodup_append.1 hn).2.2 r h r (by simp) rfl
    refine Finset.card_bij (fun l _ => ins r (r + k) l) ?_ ?_ ?_
    · intro l hl
      obtain ⟨u, v, rfl, hu, hu', hv'⟩ := dec l hl
      rw [ins_eq _ _ _ _ hu, mem_filter, mem_Lst]
      rw [mem_Lst] at hl
      obtain ⟨⟨hn, hm⟩, hh, hc⟩ := hl
      refine ⟨⟨⟨?_, ?_⟩, ?_, (chain_iff k r u v).2 hc⟩, ?_⟩
      · rw [List.nodup_append] at hn ⊢
        obtain ⟨n1, n2, n3⟩ := hn
        rw [List.nodup_cons] at n2
        refine ⟨n1, ?_, ?_⟩
        · rw [List.nodup_cons, List.nodup_cons]
          refine ⟨?_, hv', n2.2⟩
          simp only [List.mem_cons, not_or]
          exact ⟨by omega, n2.1⟩
        · intro a ha b hb
          simp only [List.mem_cons] at hb
          rcases hb with rfl | rfl | hb
          · exact n3 a ha _ (by simp)
          · exact fun h => hu' (h ▸ ha)
          · exact n3 a ha b (by simp [hb])
      · intro a
        have := hm a
        simp only [List.mem_append, List.mem_cons, mem_erase] at this ⊢
        by_cases ha : a = r + k
        · simp only [ha, true_or, or_true, true_iff]
          exact hrk
        · tauto
      · cases u with
        | nil => simpa using hh
        | cons x xs => simpa using hh
      · rw [List.isChain_append_cons_cons]
        rintro ⟨-, h, -⟩
        exact h ⟨rfl, by omega⟩
    · intro l hl l' hl' heq
      obtain ⟨u, v, rfl, hu, -, hv⟩ := dec l hl
      obtain ⟨u', v', rfl, hu', -, hv'⟩ := dec l' hl'
      rw [ins_eq _ _ _ _ hu, ins_eq _ _ _ _ hu'] at heq
      have hlen : u = u' ∧ (r + k) :: v = (r + k) :: v' := by
        have n2 : ∀ w : List ℕ, ∀ w' : List ℕ, r ∉ w → r ∉ w' → ∀ x x' : List ℕ,
            w ++ r :: x = w' ++ r :: x' → w = w' ∧ x = x' := by
          intro w
          induction w with
          | nil =>
            intro w' _ hw' x x' e
            cases w' with
            | nil => exact ⟨rfl, by simpa using e⟩
            | cons y ys =>
              simp only [List.nil_append, List.cons_append, List.cons.injEq] at e
              exact absurd (by simp [e.1] : r ∈ y :: ys) hw'
          | cons z zs ih =>
            intro w' hw hw' x x' e
            cases w' with
            | nil =>
              simp only [List.nil_append, List.cons_append, List.cons.injEq] at e
              exact absurd (by simp [e.1] : r ∈ z :: zs) hw
            | cons y ys =>
              simp only [List.cons_append, List.cons.injEq] at e
              simp only [List.mem_cons, not_or] at hw hw'
              obtain ⟨e1, e2⟩ := ih ys hw.2 hw'.2 x x' e.2
              exact ⟨by rw [e.1, e1], e2⟩
        exact n2 u u' hu hu' _ _ heq
      obtain ⟨rfl, h2⟩ := hlen
      rw [(List.cons.inj h2).2]
    · intro l hl
      rw [mem_filter, mem_Lst] at hl
      obtain ⟨⟨⟨hn, hm⟩, hh, hc⟩, hnc⟩ := hl
      rw [List.isChain_iff_forall_rel_of_append_cons_cons] at hnc
      push Not at hnc
      obtain ⟨a, b, u, v, rfl, hab⟩ := hnc
      have hc' := hc
      rw [List.isChain_append_cons_cons] at hc'
      have hab1 : b = a + k ∧ a < r + 1 := by
        by_contra h
        exact hab h
      have hab2 : ¬ (b = a + k ∧ a < r) := hc'.2.1
      obtain rfl : a = r := by
        have h1 := hab1.2
        by_contra h
        exact hab2 ⟨hab1.1, by omega⟩
      obtain rfl := hab1.1
      rw [List.nodup_append] at hn
      obtain ⟨n1, n2, n3⟩ := hn
      have hau : a ∉ u := fun h => n3 a h a (by simp) rfl
      have hbu : a + k ∉ u := fun h => n3 _ h (a + k) (by simp) rfl
      rw [List.nodup_cons, List.nodup_cons] at n2
      have hav : a ∉ v := fun h => n2.1 (by simp [h])
      refine ⟨u ++ a :: v, ?_, ins_eq _ _ _ _ hau⟩
      rw [mem_Lst]
      refine ⟨⟨?_, ?_⟩, ?_, (chain_iff k a u v).1 hc⟩
      · rw [List.nodup_append, List.nodup_cons]
        refine ⟨n1, ⟨hav, n2.2.2⟩, ?_⟩
        intro x hx y hy
        simp only [List.mem_cons] at hy
        exact n3 x hx y (by simp only [List.mem_cons]; tauto)
      · intro x
        have := hm x
        simp only [List.mem_append, List.mem_cons, mem_erase] at this ⊢
        by_cases hx : x = a + k
        · subst hx
          simp only [ne_eq, not_true_eq_false, false_and, iff_false, not_or]
          exact ⟨hbu, by omega, n2.2.1⟩
        · tauto
      · cases u with
        | nil => simpa using hh
        | cons x xs => simpa using hh

lemma card_Lst_zero (k : ℕ) (S : Finset ℕ) (h0 : 0 ∈ S) :
    (Lst k 0 S).card = (S.card - 1).factorial := by
  rw [← Finset.card_erase_of_mem h0, ← card_permsF]
  symm
  refine Finset.card_bij (fun l _ => 0 :: l) ?_ ?_ ?_
  · intro l hl
    rw [mem_permsF] at hl
    rw [mem_Lst]
    refine ⟨⟨?_, ?_⟩, rfl, ?_⟩
    · rw [List.nodup_cons]
      exact ⟨fun h => (mem_erase.1 ((hl.2 0).1 h)).1 rfl, hl.1⟩
    · intro a
      rw [List.mem_cons, hl.2, mem_erase]
      by_cases ha : a = 0
      · simp [ha, h0]
      · simp [ha]
    · rw [List.isChain_iff_forall_rel_of_append_cons_cons]
      intro a b _ _ _ h
      exact absurd h.2 (by omega)
  · intro l _ l' _ h
    exact (List.cons.inj h).2
  · intro l hl
    rw [mem_Lst] at hl
    obtain ⟨⟨hn, hm⟩, hh, -⟩ := hl
    cases l with
    | nil => simp at hh
    | cons x xs =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      rw [List.nodup_cons] at hn
      refine ⟨xs, ?_, rfl⟩
      rw [mem_permsF]
      refine ⟨hn.2, fun a => ?_⟩
      have := hm a
      rw [List.mem_cons] at this
      rw [mem_erase]
      constructor
      · intro h
        exact ⟨fun e => hn.1 (e ▸ h), this.1 (Or.inr h)⟩
      · rintro ⟨h1, h2⟩
        exact (this.2 h2).resolve_left h1

/-- iterated differences of the factorials -/
def dd : ℕ → ℕ → ℤ
  | 0, t => (t.factorial : ℤ)
  | r + 1, t => dd r (t + 1) - dd r t

lemma card_Lst (k : ℕ) (hk : 1 ≤ k) (r : ℕ) : ∀ (S : Finset ℕ) (t : ℕ),
    (∀ j, j < r + k → j ∈ S) → S.card = r + t + 1 → ((Lst k r S).card : ℤ) = dd r t := by
  induction r with
  | zero =>
    intro S t hS hc
    rw [card_Lst_zero k S (hS 0 (by omega)), hc, dd]
    congr 2
    omega
  | succ r ih =>
    intro S t hS hc
    have h := card_Lst_step k r hk S hS
    have h1 := ih S (t + 1) (fun j hj => hS j (by omega)) (by omega)
    have h2 := ih (S.erase (r + k)) t (fun j hj => mem_erase.2 ⟨by omega, hS j (by omega)⟩)
      (by rw [card_erase_of_mem (hS _ (by omega)), hc]; omega)
    rw [dd, ← h1, ← h2, h]
    push_cast
    ring

end lists

section perms
open Finset
open Classical

/-- the list of values of a permutation -/
def toL {N : ℕ} (σ : Equiv.Perm (Fin N)) : List ℕ := List.ofFn (fun i => ((σ i : Fin N) : ℕ))

lemma toL_mem {N : ℕ} (σ : Equiv.Perm (Fin N)) : toL σ ∈ permsF (range N) := by
  rw [mem_permsF]
  constructor
  · rw [toL, List.nodup_ofFn]
    intro i j h
    exact σ.injective (Fin.ext h)
  · intro a
    rw [toL, List.mem_ofFn, mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      exact (σ i).isLt
    · intro h
      exact ⟨σ.symm ⟨a, h⟩, by simp⟩

lemma toL_inj {N : ℕ} : Function.Injective (toL : Equiv.Perm (Fin N) → List ℕ) := by
  intro σ τ h
  have h2 := List.ofFn_injective h
  ext i
  exact congrFun h2 i

lemma toL_surj {N : ℕ} (l : List ℕ) (hl : l ∈ permsF (range N)) :
    ∃ σ : Equiv.Perm (Fin N), toL σ = l := by
  rw [mem_permsF] at hl
  obtain ⟨hn, hm⟩ := hl
  have hlen : l.length = N := by
    have : l.toFinset = range N := by
      ext a
      rw [List.mem_toFinset, hm]
    rw [← List.toFinset_card_of_nodup hn, this, card_range]
  subst hlen
  have hlt : ∀ i : Fin l.length, l.get i < l.length := fun i =>
    mem_range.1 ((hm _).1 (List.get_mem l i))
  let f : Fin l.length → Fin l.length := fun i => ⟨l.get i, hlt i⟩
  have hf : Function.Injective f := by
    intro i j h
    have : l.get i = l.get j := congrArg Fin.val h
    exact (List.nodup_iff_injective_get.1 hn) this
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf), ?_⟩
  have : (fun i => (((Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf)) i : Fin _) : ℕ)) =
      l.get := rfl
  rw [toL, this, List.ofFn_get]

/-- no pair `a, a + k` in neighbouring places, the last place being followed by the first -/
def Good (k M : ℕ) (p : Equiv.Perm (Fin (M + 1))) : Prop :=
  ∀ i : Fin (M + 1), (p (i + 1)).val ≠ (p i).val + k

lemma card_rot (k M : ℕ) : Nat.card {p : Equiv.Perm (Fin (M + 1)) // Good k M p} =
    (M + 1) * Nat.card {p : Equiv.Perm (Fin (M + 1)) // Good k M p ∧ p 0 = 0} := by
  have e : {p : Equiv.Perm (Fin (M + 1)) // Good k M p} ≃
      Fin (M + 1) × {p : Equiv.Perm (Fin (M + 1)) // Good k M p ∧ p 0 = 0} :=
    { toFun := fun p => (p.1.symm 0, ⟨(Equiv.addRight (p.1.symm 0)).trans p.1, by
        constructor
        · intro i
          have := p.2 (i + p.1.symm 0)
          simp only [Equiv.trans_apply, Equiv.coe_addRight]
          rwa [add_right_comm] at this
        · simp⟩)
      invFun := fun x => ⟨(Equiv.addRight (-x.1)).trans x.2.1, by
        intro i
        have := x.2.2.1 (i + -x.1)
        simp only [Equiv.trans_apply, Equiv.coe_addRight]
        rwa [add_right_comm] at this⟩
      left_inv := by
        rintro ⟨p, hp⟩
        apply Subtype.ext
        ext i
        simp
      right_inv := by
        rintro ⟨s, q, hq, h0⟩
        have hs : ((Equiv.addRight (-s)).trans q).symm 0 = s := by
          rw [Equiv.symm_apply_eq]
          simp [h0]
        refine Prod.ext hs (Subtype.ext ?_)
        ext i
        simp only [Equiv.trans_apply, Equiv.coe_addRight]
        rw [hs]
        simp }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_fin]

lemma toL_len {N : ℕ} (σ : Equiv.Perm (Fin N)) : (toL σ).length = N := by simp [toL]

lemma toL_get {N : ℕ} (σ : Equiv.Perm (Fin N)) (i : ℕ) (h : i < N) (h' : i < (toL σ).length) :
    (toL σ)[i]'h' = ((σ ⟨i, h⟩ : Fin N) : ℕ) := by
  simp [toL]

lemma good_iff (k n t : ℕ) (hk : k = t + 1) (p : Equiv.Perm (Fin (n + t + 1))) (h0 : p 0 = 0) :
    Good k (n + t) p ↔ (toL p).IsChain (Rel k n) := by
  rw [List.isChain_iff_getElem]
  constructor
  · intro h i hi hc
    rw [toL_len] at hi
    rw [toL_get p i (by omega), toL_get p (i + 1) hi] at hc
    apply h ⟨i, by omega⟩
    have : (⟨i, by omega⟩ : Fin (n + t + 1)) + 1 = ⟨i + 1, hi⟩ := by
      apply Fin.ext
      rw [Fin.val_add_one_of_lt (by rw [Fin.lt_def]; simp only [Fin.val_last]; omega)]
    rw [this]
    exact hc.1
  · intro h i hc
    by_cases hi : i.val + 1 < n + t + 1
    · have h1 := h i.val (by rw [toL_len]; exact hi)
      rw [toL_get p i.val i.isLt, toL_get p (i.val + 1) hi] at h1
      have : i + 1 = ⟨i.val + 1, hi⟩ := by
        apply Fin.ext
        rw [Fin.val_add_one_of_lt (by rw [Fin.lt_def]; simp only [Fin.val_last]; omega)]
      rw [this] at hc
      have h2 := (p ⟨i.val + 1, hi⟩).isLt
      exact h1 ⟨hc, by simp only [Fin.eta]; omega⟩
    · have : i = Fin.last (n + t) := by
        apply Fin.ext
        have := i.isLt
        simp only [Fin.val_last]
        omega
      rw [this, Fin.last_add_one, h0] at hc
      simp only [Fin.val_zero] at hc
      omega

lemma head_iff {M : ℕ} (p : Equiv.Perm (Fin (M + 1))) : (toL p).head? = some 0 ↔ p 0 = 0 := by
  rw [toL, List.ofFn_succ, List.head?_cons, Option.some.injEq]
  exact ⟨fun h => Fin.ext h, fun h => by rw [h]; rfl⟩

theorem count (k n t : ℕ) (hk : k = t + 1) :
    (Nat.card {p : Equiv.Perm (Fin (n + t + 1)) // Good k (n + t) p} : ℤ) =
      ((n + k : ℕ) : ℤ) * dd n t := by
  have h1 : Nat.card {p : Equiv.Perm (Fin (n + t + 1)) // Good k (n + t) p ∧ p 0 = 0} =
      (Lst k n (range (n + t + 1))).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine Finset.card_bij (fun σ _ => toL σ) ?_ ?_ ?_
    · intro σ h
      rw [Finset.mem_filter] at h
      rw [Lst, Finset.mem_filter]
      exact ⟨toL_mem σ, (head_iff σ).2 h.2.2, (good_iff k n t hk σ h.2.2).1 h.2.1⟩
    · intro σ _ τ _ h
      exact toL_inj h
    · intro l hl
      rw [Lst, Finset.mem_filter] at hl
      obtain ⟨σ, rfl⟩ := toL_surj l hl.1
      have h0 := (head_iff σ).1 hl.2.1
      refine ⟨σ, ?_, rfl⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (good_iff k n t hk σ h0).2 hl.2.2, h0⟩
  rw [card_rot, h1, Nat.cast_mul, card_Lst k (by omega) n _ t (fun j hj => mem_range.2 (by omega))
    (card_range _), hk]
  rfl

end perms

section table
open Finset

lemma dd_two (n : ℕ) : ∀ t : ℕ,
    dd (n + 2) t = ((n : ℤ) + 1 + t) * dd (n + 1) t + ((n : ℤ) + 1) * dd n t := by
  induction n with
  | zero =>
    intro t
    simp only [dd, Nat.factorial_succ]
    push_cast
    ring
  | succ n ih =>
    intro t
    have h1 := ih t
    have h2 := ih (t + 1)
    have e1 : dd (n + 1 + 2) t = dd (n + 2) (t + 1) - dd (n + 2) t := rfl
    have e2 : dd (n + 2) t = dd (n + 1) (t + 1) - dd (n + 1) t := rfl
    have e3 : dd (n + 1) t = dd n (t + 1) - dd n t := rfl
    have e4 : dd (n + 1 + 1) t = dd (n + 2) t := rfl
    push_cast at h1 h2 ⊢
    linear_combination e1 + h2 - h1 - ((n : ℤ) + 1 + (t + 1)) * e2 - ((n : ℤ) + 1) * e3

lemma dd_iter (n : ℕ) : ∀ t, dd n t = (fwdDiff (1 : ℕ))^[n] (fun m : ℕ => (m.factorial : ℤ)) t := by
  induction n with
  | zero => intro t; rfl
  | succ n ih =>
    intro t
    rw [Function.iterate_succ_apply', fwdDiff, dd, ih, ih]

lemma dd_sum (n t : ℕ) :
    dd n t = ∑ j ∈ range (n + 1), (-1 : ℤ) ^ j * (n.choose j : ℤ) * ((n - j + t).factorial : ℤ) := by
  rw [dd_iter, fwdDiff_iter_eq_sum_shift, ← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  have e1 : n + 1 - 1 - j = n - j := by omega
  have e2 : n - (n - j) = j := by omega
  have e3 : t + (n - j) • 1 = n - j + t := by rw [smul_eq_mul, mul_one, add_comm]
  rw [e1, e2, Nat.choose_symm (by omega), e3, smul_eq_mul]

end table

section final

lemma good_def (n : ℕ) (p : Equiv.Perm (Fin (n + 3))) : NoCircSucc p ↔ Good 3 (n + 2) p := by
  constructor
  · intro h i
    apply h i (i + 1)
    by_cases hi : i.val + 1 < n + 3
    · left
      exact Fin.val_add_one_of_lt (by rw [Fin.lt_def]; simp only [Fin.val_last]; omega)
    · right
      have h1 := i.isLt
      have : i = Fin.last (n + 2) := by
        apply Fin.ext
        simp only [Fin.val_last]
        omega
      refine ⟨by omega, ?_⟩
      rw [this]
      simp
  · intro h i j hij
    have : j = i + 1 := by
      apply Fin.ext
      rcases hij with h1 | ⟨h1, h2⟩
      · rw [h1]
        exact (Fin.val_add_one_of_lt (by
          rw [Fin.lt_def]
          simp only [Fin.val_last]
          have := j.isLt
          omega)).symm
      · have : i = Fin.last (n + 2) := by
          apply Fin.ext
          simp only [Fin.val_last]
          omega
        rw [h2, this]
        simp
    rw [this]
    exact h i

lemma a_dd (n : ℕ) : (a n : ℤ) = ((n + 3 : ℕ) : ℤ) * dd n 2 := by
  rw [← count 3 n 2 rfl, a]
  congr 1
  exact Nat.card_congr (Equiv.subtypeEquivRight (good_def n))

lemma A_dd (n : ℕ) : (A055790 (n + 1) : ℤ) = dd n 2 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [A055790, dd, Nat.factorial]
  | one => simp [A055790, dd, Nat.factorial]
  | more n h1 h2 =>
    have e : A055790 (n + 2 + 1) = (n + 1 + 2) * A055790 (n + 1 + 1) + (n + 1) * A055790 (n + 1) := by
      rw [show n + 2 + 1 = (n + 1) + 2 by omega, A055790]
    rw [e, dd_two, ← h2, ← h1]
    push_cast
    ring

theorem main_proof :
    (∀ n : ℕ, a n = (n + 3) * A055790 (n + 1)) ∧
    (∀ n : ℕ, (a n : ℤ) = ((n : ℤ) + 3) *
      ∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ j * (n.choose j : ℤ) * ((n - j + 2).factorial : ℤ)) := by
  refine ⟨fun n => ?_, fun n => ?_⟩
  · have h := a_dd n
    rw [← A_dd] at h
    exact_mod_cast h
  · rw [a_dd, dd_sum]
    push_cast
    rfl

end final

end OMA.P_oeis_a284844_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a284844_c2.main := OMA.P_oeis_a284844_c2.main_proof
