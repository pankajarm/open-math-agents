import OMAStatements.S_oeis_a209861_c2
import Mathlib

/-!
# A209861: proof of the completing edition

Part (i) is the proof file now on upstream main for oeis-a209861 (PR #28753 by @ryansolves),
copied with its namespace renamed to `RowReflectionP`; its final step is `parent_main` below.
Sequences and conjecture: Antti Karttunen, https://oeis.org/A209861.

The rest is in namespace `A209861c2`. `nv` is the binary value of a word, most significant digit
first, and is strictly monotone for the lexicographic order on words of equal length. The loop of
A209642 is followed digit by digit (`loop_row`), so A209642(2^k + x) is the value of treeCode of
the k low bits of x (`A209642_row`); these values have 2k+2 digits, so A209642 is injective
(`f_inj`). By the copied `fold_code`, a code is 1, then as many 1's as the input has 1's, then 0,
then a block 0 or 10 for each input digit; such words are balanced and avoid 011, and
`parse` reads every balanced word without 011 back in this form (`char`). The Scheme test is
matched with this condition through Nat.bits and the reversal of balanced words (`member_iff`).
Counting the terms below A209642(2^k + x) row by row gives A209861(2^k + x) = output x
(`rank_row`), and (i) turns into the commutation (`commute`); the remaining conjuncts come from
`Nat.nth` and `Nat.count` on the infinite set of terms.
-/

namespace RowReflectionP
open OMA.S_oeis_a209861_c2

-- Peel off the first zero after the initial run of ones. This makes the
-- remaining block map directly order reversing on words of equal length.
def rest : List Bool → List Bool
  | [] => []
  | true :: s => false :: rest s
  | false :: s => true :: false :: rest s

theorem fold_code (w s : List Bool) :
    w.foldl putBit s ++ [false] =
      List.replicate (w.count true) true ++ s ++ false :: rest w := by
  induction w generalizing s with
  | nil => simp [rest]
  | cons b w ih =>
    cases b <;> simp [List.foldl, ih, putBit, rest, List.replicate_succ', List.append_assoc]

theorem rest_order (u v : List Bool) (h : u.length = v.length) :
    rest u < rest v ↔ v < u := by
  induction u generalizing v with
  | nil => cases v <;> simp_all
  | cons b u ih =>
    cases v with
    | nil => simp at h
    | cons c v =>
      have he := ih v (by simpa using h)
      cases b <;> cases c <;> simp [rest,List.cons_lt_cons_iff,he]

theorem prefix_order (i j : ℕ) (s t : List Bool) :
    List.replicate i true ++ false :: s < List.replicate j true ++ false :: t ↔
      i < j ∨ i = j ∧ s < t := by
  induction i generalizing j with
  | zero => cases j <;> simp [List.replicate_succ, List.cons_lt_cons_iff]
  | succ i ih =>
    cases j with
    | zero => simp [List.replicate_succ, List.cons_lt_cons_iff]
    | succ j => simpa [List.replicate_succ, List.cons_lt_cons_iff] using ih j

theorem tree_order (u v : List Bool) (h : u.length = v.length) :
    treeCode u < treeCode v ↔
      u.count true < v.count true ∨ u.count true = v.count true ∧ v < u := by
  simp [treeCode,fold_code,List.cons_lt_cons_iff,prefix_order,rest_order u v h]

theorem neg_count (w : List Bool) :
    (w.map Bool.not).count true + w.count true = w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp_all <;> omega

theorem neg_order (u v : List Bool) (h : u.length = v.length) :
    u.map Bool.not < v.map Bool.not ↔ v < u := by
  induction u generalizing v with
  | nil => have : v = [] := List.length_eq_zero_iff.mp h.symm; subst v; simp
  | cons b u ih =>
    cases v with
    | nil => simp at h
    | cons c v =>
      have he := ih v (by simpa using h)
      cases b <;> cases c <;> simp_all [List.cons_lt_cons_iff]

theorem reverse_codes (u v : List Bool) (h : u.length = v.length) :
    treeCode (u.map Bool.not) < treeCode (v.map Bool.not) ↔ treeCode v < treeCode u := by
  rw [tree_order (u.map Bool.not) (v.map Bool.not) (by simpa using h),
    tree_order v u h.symm, neg_order v u h.symm]
  have hu := neg_count u
  have hv := neg_count v
  exact or_congr (by omega) (and_congr (by omega) Iff.rfl)

def code {k : ℕ} (f : Fin k → Bool) := treeCode (List.ofFn f)

theorem code_injective {k : ℕ} : Function.Injective (@code k) := by
  intro f g h
  apply List.ofFn_injective
  have len : (List.ofFn f).length = (List.ofFn g).length := by simp
  have a := tree_order _ _ len
  have b := tree_order _ _ len.symm
  unfold code at h
  rw [h] at a b
  simp only [lt_self_iff_false,false_iff,not_or] at a b
  have w := le_antisymm (le_of_not_gt b.1) (le_of_not_gt a.1)
  exact le_antisymm (le_of_not_gt fun h => a.2 ⟨w,h⟩) (le_of_not_gt fun h => b.2 ⟨w.symm,h⟩)

def flip {k : ℕ} : (Fin k → Bool) ≃ (Fin k → Bool) where
  toFun f i := !(f i)
  invFun f i := !(f i)
  left_inv f := by funext i; simp
  right_inv f := by funext i; simp

theorem flip_order {k : ℕ} (f g : Fin k → Bool) :
    code (flip f) < code (flip g) ↔ code g < code f := by
  simpa [code, List.map_ofFn, flip, Function.comp_def] using
    reverse_codes (List.ofFn f) (List.ofFn g) (by simp)

theorem rank_sum {k : ℕ} (f : Fin k → Bool) :
    rowRank f + rowRank (flip f) + 1 = 2 ^ k := by
  classical
  let s := Finset.univ.filter (fun g : Fin k → Bool => code g < code f)
  have he : Finset.univ.filter (fun g : Fin k → Bool => ¬ code f < code g) = insert f s := by
    ext g
    simp [s,le_iff_eq_or_lt,code_injective.eq_iff]
  have hc : (Finset.univ.filter (fun g : Fin k → Bool => code f < code g)).card = rowRank (flip f) :=
    Finset.card_equiv flip fun i => by
      change _ ↔ flip i ∈ Finset.univ.filter (fun g : Fin k → Bool => code g < code (flip f))
      simp [flip_order]
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun g : Fin k → Bool => code f < code g)
  rw [hc,he,Finset.card_insert_of_notMem (by simp [s])] at h
  change s.card + rowRank (flip f) + 1 = 2 ^ k
  simp only [Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at h
  omega

end RowReflectionP
namespace A209861c2
open OMA.S_oeis_a209861_c2

def nv (w : List Bool) : ℕ := w.foldl (fun a b => 2 * a + b.toNat) 0

theorem foldl_nv (w : List Bool) (a : ℕ) :
    w.foldl (fun a b => 2 * a + b.toNat) a = a * 2 ^ w.length + nv w := by
  induction w generalizing a with
  | nil => simp [nv]
  | cons b w ih =>
    simp only [List.foldl, nv] at ih ⊢
    rw [ih, ih (2 * 0 + b.toNat)]
    simp [pow_succ]
    ring

theorem nv_cons (b : Bool) (w : List Bool) : nv (b :: w) = b.toNat * 2 ^ w.length + nv w := by
  have := foldl_nv w (2 * 0 + b.toNat)
  simpa [nv] using this

theorem nv_append (w : List Bool) (b : Bool) : nv (w ++ [b]) = 2 * nv w + b.toNat := by
  simp [nv]

theorem nv_append_list (u w : List Bool) : nv (u ++ w) = nv u * 2 ^ w.length + nv w := by
  have := foldl_nv w (nv u)
  simpa [nv, List.foldl_append] using this

theorem nv_lt (w : List Bool) : nv w < 2 ^ w.length := by
  induction w with
  | nil => simp [nv]
  | cons b w ih =>
    rw [nv_cons, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

theorem nv_order (u v : List Bool) (h : u.length = v.length) : u < v ↔ nv u < nv v := by
  induction u generalizing v with
  | nil =>
    have : v = [] := List.length_eq_zero_iff.mp h.symm
    subst this; simp
  | cons b u ih =>
    cases v with
    | nil => simp at h
    | cons c v =>
      have hl : u.length = v.length := by simpa using h
      have he := ih v hl
      have hu := nv_lt u
      have hv := nv_lt v
      rw [List.cons_lt_cons_iff, nv_cons, nv_cons, hl]
      rw [hl] at hu
      cases b <;> cases c <;> simp [he]
      · omega
      · constructor
        · intro h; exact absurd h (by decide)
        · intro; omega

theorem nv_inj (u v : List Bool) (h : u.length = v.length) (e : nv u = nv v) : u = v := by
  rcases lt_trichotomy u v with c | c | c
  · exact absurd ((nv_order u v h).1 c) (by omega)
  · exact c
  · exact absurd ((nv_order v u h.symm).1 c) (by omega)

theorem nv_binaryWord (m : ℕ) : nv (binaryWord m) = m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with h0 | hp
    · subst h0; simp [binaryWord, nv]
    · rcases Nat.even_or_odd' m with ⟨q, hq | hq⟩
      · have hq0 : q ≠ 0 := by omega
        have := ih q (by omega)
        subst hq
        simp only [binaryWord, Nat.bit0_bits q hq0, List.reverse_cons, nv_append] at this ⊢
        simp [this]
      · have := ih q (by omega)
        subst hq
        simp only [binaryWord, Nat.bit1_bits, List.reverse_cons, nv_append] at this ⊢
        simp [this]

theorem binaryWord_nv (w : List Bool) (hw : w.head? = some true) : binaryWord (nv w) = w := by
  induction w using List.reverseRecOn with
  | nil => simp at hw
  | append_singleton w b ih =>
    rcases w with _ | ⟨c, w⟩
    · simp at hw; subst hw; simp [binaryWord, nv]
    · have hc : c = true := by simpa using hw
      subst hc
      have ih' := ih (by simp)
      have hpos : nv (true :: w) ≠ 0 := by rw [nv_cons]; simp
      rw [nv_append]
      cases b
      · simp only [Bool.toNat_false, add_zero, binaryWord]
        rw [Nat.bit0_bits _ hpos, List.reverse_cons]
        simp only [binaryWord] at ih'
        rw [ih']
      · simp only [Bool.toNat_true, binaryWord]
        rw [Nat.bit1_bits, List.reverse_cons]
        simp only [binaryWord] at ih'
        rw [ih']

end A209861c2
namespace A209861c2
open OMA.S_oeis_a209861_c2

theorem loop_eq (n s i : ℕ) : A209642loop n s i =
    if n = 0 then s else if n % 2 = 0 then A209642loop (n / 2) (4 * s + 1) (i * 4)
    else A209642loop ((n - 1) / 2) ((s + i) * 2) (i * 4) := by
  rw [A209642loop]

theorem putBit_len (L : List Bool) (b : Bool) : (putBit L b).length = L.length + 2 := by
  cases b <;> simp [putBit]

theorem putBit_nv (L : List Bool) (j : ℕ) (hL : L.length = 2 * j) (b : Bool) :
    nv (putBit L b) = if b then (nv L + 4 ^ j) * 2 else 4 * nv L + 1 := by
  cases b
  · simp only [putBit, Bool.false_eq_true, if_false]
    rw [nv_append_list]; simp [nv]; ring
  · simp only [putBit, if_true]
    rw [nv_cons, nv_append]
    simp [hL, pow_succ, pow_mul]; ring

theorem loop_row (k : ℕ) : ∀ x : ℕ, x < 2 ^ k → ∀ (L : List Bool) (j : ℕ), L.length = 2 * j →
    A209642loop (2 ^ k + x) (nv L) (4 ^ j) =
      nv (true :: ((List.ofFn (fun i : Fin k => x.testBit i)).foldl putBit L ++ [false])) := by
  induction k with
  | zero =>
    intro x hx L j hL
    have hx0 : x = 0 := by simpa using hx
    subst hx0
    rw [loop_eq]; simp only [pow_zero, add_zero, one_ne_zero, if_false, Nat.one_mod]
    simp only [Nat.sub_self, Nat.zero_div]
    rw [loop_eq]; simp only [if_true]
    rw [nv_cons, nv_append]
    simp [hL, pow_succ, pow_mul]; ring
  | succ k ih =>
    intro x hx L j hL
    have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
    have hx2 : x / 2 < 2 ^ k := by omega
    rw [List.ofFn_succ, List.foldl_cons]
    have hb : ∀ i : Fin k, x.testBit (i.succ : ℕ) = (x / 2).testBit i := by
      intro i; simp [Nat.testBit_div_two]
    simp only [hb]
    rw [loop_eq]
    simp only [show ¬ (2 ^ (k + 1) + x = 0) from by positivity, if_false]
    have hl := putBit_len L (x.testBit 0)
    rcases Nat.mod_two_eq_zero_or_one x with h0 | h1
    · have e1 : (2 ^ (k + 1) + x) % 2 = 0 := by omega
      have e2 : (2 ^ (k + 1) + x) / 2 = 2 ^ k + x / 2 := by omega
      have tb : x.testBit 0 = false := by simp [Nat.testBit_zero, h0]
      rw [if_pos e1, e2]
      have hn := putBit_nv L j hL (x.testBit 0)
      rw [tb] at hn hl
      simp only [Bool.false_eq_true, if_false] at hn
      rw [Fin.val_zero, tb, ← hn, show 4 ^ j * 4 = 4 ^ (j + 1) from by rw [pow_succ]]
      exact ih (x / 2) hx2 _ (j + 1) (by omega)
    · have e1 : ¬ (2 ^ (k + 1) + x) % 2 = 0 := by omega
      have e2 : (2 ^ (k + 1) + x - 1) / 2 = 2 ^ k + x / 2 := by omega
      have tb : x.testBit 0 = true := by simp [Nat.testBit_zero, h1]
      rw [if_neg e1, e2]
      have hn := putBit_nv L j hL (x.testBit 0)
      rw [tb] at hn hl
      simp only [if_true] at hn
      rw [Fin.val_zero, tb, ← hn, show 4 ^ j * 4 = 4 ^ (j + 1) from by rw [pow_succ]]
      exact ih (x / 2) hx2 _ (j + 1) (by omega)

theorem A209642_row {k : ℕ} (x : Fin (2 ^ k)) :
    A209642 (2 ^ k + x.val) = nv (treeCode (List.ofFn (bits x))) := by
  have := loop_row k x.val x.isLt [] 0 rfl
  have e : List.ofFn (bits x) = List.ofFn (fun i : Fin k => x.val.testBit i) := rfl
  rw [e, A209642, treeCode]
  simpa [nv] using this

theorem A209642_zero : A209642 0 = 0 := by
  rw [A209642, loop_eq]; simp

end A209861c2
namespace A209861c2
open OMA.S_oeis_a209861_c2
open RowReflectionP

def balAux : ℕ → List Bool → Prop
  | h, [] => h = 0
  | h, true :: w => balAux (h + 1) w
  | h, false :: w => h ≠ 0 ∧ balAux (h - 1) w

theorem bal_iff (w : List Bool) : ∀ h : ℕ, balAux h w ↔
    (w.count false = h + w.count true ∧ ∀ j : ℕ, (w.take j).count false ≤ h + (w.take j).count true) := by
  induction w with
  | nil => intro h; simp [balAux]; omega
  | cons b w ih =>
    intro h
    cases b
    · rw [balAux, ih]
      constructor
      · rintro ⟨h0, e, hj⟩
        refine ⟨by simp; omega, fun j => ?_⟩
        cases j with
        | zero => simp
        | succ j => have := hj j; simp; omega
      · rintro ⟨e, hj⟩
        have h1 := hj 1
        simp at h1
        refine ⟨by omega, by simp at e; omega, fun j => ?_⟩
        have := hj (j + 1); simp at this; omega
    · rw [balAux, ih]
      constructor
      · rintro ⟨e, hj⟩
        refine ⟨by simp; omega, fun j => ?_⟩
        cases j with
        | zero => simp
        | succ j => have := hj j; simp; omega
      · rintro ⟨e, hj⟩
        refine ⟨by simp at e; omega, fun j => ?_⟩
        have := hj (j + 1); simp at this; omega

theorem tb_iff (w : List Bool) : TotallyBalanced w ↔ balAux 0 w := by
  rw [bal_iff]; simp [TotallyBalanced]

theorem bal_rep (a : ℕ) (l : List Bool) : ∀ h, balAux h (List.replicate a true ++ l) ↔ balAux (h + a) l := by
  induction a with
  | zero => intro h; simp
  | succ a ih => intro h; rw [List.replicate_succ, List.cons_append, balAux, ih]; ring_nf

theorem bal_rest (w : List Bool) : ∀ h, balAux h (rest w) ↔ h = w.count true := by
  induction w with
  | nil => intro h; simp [rest, balAux]
  | cons b w ih =>
    intro h
    cases b
    · simp only [rest, balAux, ih]; simp
    · simp only [rest, balAux, ih]; simp; omega

theorem code_form (w : List Bool) :
    treeCode w = true :: (List.replicate (w.count true) true ++ false :: rest w) := by
  have := fold_code w []
  simp only [List.append_nil] at this
  rw [treeCode, this]

theorem code_bal (w : List Bool) : balAux 0 (treeCode w) := by
  rw [code_form, balAux, bal_rep, balAux]
  exact ⟨by omega, (bal_rest w _).2 (by simp)⟩

theorem rest_not_tt (w : List Bool) : ¬ [true, true] <+: rest w := by
  rcases w with _ | ⟨b, w⟩
  · simp [rest]
  · cases b <;> simp [rest]

theorem no011_rest (w : List Bool) :
    ¬ [false, true, true] <:+: false :: rest w ∧ ¬ [false, true, true] <:+: rest w := by
  induction w with
  | nil =>
    simp only [rest]
    exact ⟨fun h => by have := h.length_le; simp at this, fun h => by have := h.length_le; simp at this⟩
  | cons b w ih =>
    have ht := rest_not_tt w
    cases b
    · simp only [rest]
      refine ⟨?_, ?_⟩
      · rw [List.infix_cons_iff]; rintro (h | h)
        · simp at h
        · rw [List.infix_cons_iff] at h
          rcases h with h | h
          · simp at h
          · exact ih.1 h
      · rw [List.infix_cons_iff]; rintro (h | h)
        · simp at h
        · exact ih.1 h
    · simp only [rest]
      refine ⟨?_, ih.1⟩
      rw [List.infix_cons_iff]; rintro (h | h)
      · simp at h
      · exact ih.1 h

theorem no011_rep (a : ℕ) (l : List Bool) (hl : ¬ [false, true, true] <:+: l) :
    ¬ [false, true, true] <:+: List.replicate a true ++ l := by
  induction a with
  | zero => simpa using hl
  | succ a ih =>
    rw [List.replicate_succ, List.cons_append, List.infix_cons_iff]
    rintro (h | h)
    · simp at h
    · exact ih h

theorem code_no011 (w : List Bool) : ¬ [false, true, true] <:+: treeCode w := by
  rw [code_form, ← List.cons_append, ← List.replicate_succ]
  exact no011_rep _ _ (no011_rest w).1

theorem split_ones (l : List Bool) :
    ∃ a l2, l = List.replicate a true ++ l2 ∧ l2.head? ≠ some true := by
  induction l with
  | nil => exact ⟨0, [], by simp, by simp⟩
  | cons b l ih =>
    cases b
    · exact ⟨0, false :: l, by simp, by simp⟩
    · obtain ⟨a, l2, e, h⟩ := ih
      exact ⟨a + 1, l2, by simp [e, List.replicate_succ], h⟩

theorem parse (n : ℕ) : ∀ (l : List Bool) (h : ℕ), l.length = n → balAux h l →
    ¬ [false, true, true] <:+: false :: l → ∃ w, l = rest w ∧ w.count true = h := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l h hn hb hno
    rcases l with _ | ⟨b, l⟩
    · exact ⟨[], by simp [rest], by simp [balAux] at hb; simp [hb]⟩
    · cases b
      · obtain ⟨h0, hb'⟩ := hb
        have hno' : ¬ [false, true, true] <:+: false :: l := fun hh =>
          hno (List.infix_cons_iff.2 (Or.inr hh))
        obtain ⟨w, e, c⟩ := ih l.length (by simp at hn; omega) l (h - 1) rfl hb' hno'
        exact ⟨true :: w, by simp [rest, e], by simp; omega⟩
      · rcases l with _ | ⟨c, l⟩
        · simp [balAux] at hb
        · cases c
          · obtain ⟨-, hb'⟩ := hb
            simp only [Nat.add_sub_cancel] at hb'
            have hno' : ¬ [false, true, true] <:+: false :: l := fun hh =>
              hno (List.infix_cons_iff.2 (Or.inr (List.infix_cons_iff.2 (Or.inr hh))))
            obtain ⟨w, e, cw⟩ := ih l.length (by simp at hn; omega) l h rfl hb' hno'
            exact ⟨false :: w, by simp [rest, e], by simp [cw]⟩
          · exact absurd (List.infix_cons_iff.2 (Or.inl (by simp))) hno

end A209861c2
namespace A209861c2
open OMA.S_oeis_a209861_c2
open RowReflectionP

theorem foldl_len (w L : List Bool) : (w.foldl putBit L).length = L.length + 2 * w.length := by
  induction w generalizing L with
  | nil => simp
  | cons b w ih => rw [List.foldl_cons, ih, putBit_len]; simp; ring

theorem code_len (w : List Bool) : (treeCode w).length = 2 * w.length + 2 := by
  simp [treeCode, foldl_len]

theorem code_bounds (w : List Bool) :
    2 ^ (2 * w.length + 1) ≤ nv (treeCode w) ∧ nv (treeCode w) < 2 ^ (2 * w.length + 2) := by
  have hl := code_len w
  have h2 := nv_lt (treeCode w)
  rw [hl] at h2
  refine ⟨?_, h2⟩
  have : treeCode w = true :: (w.foldl putBit [] ++ [false]) := rfl
  have h3 := nv_cons true (w.foldl putBit [] ++ [false])
  rw [← this] at h3
  have hl2 : (w.foldl putBit [] ++ [false]).length = 2 * w.length + 1 := by
    simp [foldl_len]
  rw [h3, hl2]; simp

theorem bits_inj (k : ℕ) : Function.Injective (@bits k) := by
  intro x y h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < k
  · exact congrFun h ⟨i, hi⟩
  · have hx : x.val < 2 ^ i := lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hy : y.val < 2 ^ i := lt_of_lt_of_le y.isLt (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.testBit_eq_false_of_lt hx, Nat.testBit_eq_false_of_lt hy]

theorem bits_bij (k : ℕ) : Function.Bijective (@bits k) :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨bits_inj k, by simp⟩

/-- Row decomposition of a positive integer. -/
theorem row_of (m : ℕ) (hm : 1 ≤ m) :
    2 ^ Nat.log 2 m ≤ m ∧ m < 2 ^ Nat.log 2 m + 2 ^ Nat.log 2 m := by
  have h1 := Nat.pow_log_le_self 2 (show m ≠ 0 by omega)
  have h2 := Nat.lt_pow_succ_log_self (show 1 < 2 by norm_num) m
  rw [pow_succ] at h2
  omega

theorem log_row (k x : ℕ) (hx : x < 2 ^ k) : Nat.log 2 (2 ^ k + x) = k := by
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · omega
  · rw [pow_succ]; omega

theorem f_row (k x : ℕ) (hx : x < 2 ^ k) :
    2 ^ (2 * k + 1) ≤ A209642 (2 ^ k + x) ∧ A209642 (2 ^ k + x) < 2 ^ (2 * k + 2) := by
  have := A209642_row (⟨x, hx⟩ : Fin (2 ^ k))
  simp only at this
  rw [this]
  simpa using code_bounds (List.ofFn (bits (⟨x, hx⟩ : Fin (2 ^ k))))

theorem f_lt_of_lt (k m : ℕ) (hm : m < 2 ^ k) : A209642 m < 2 ^ (2 * k) := by
  rcases Nat.eq_zero_or_pos m with h0 | hp
  · subst h0; rw [A209642_zero]; positivity
  · have hr := row_of m hp
    have hlt : Nat.log 2 m < k := Nat.log_lt_of_lt_pow (by omega) hm
    have := (f_row (Nat.log 2 m) (m - 2 ^ Nat.log 2 m) (by omega)).2
    rw [show 2 ^ Nat.log 2 m + (m - 2 ^ Nat.log 2 m) = m by omega] at this
    exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem f_ge_of_ge (k m : ℕ) (hm : 2 ^ k ≤ m) : 2 ^ (2 * k + 1) ≤ A209642 m := by
  have hp : 1 ≤ m := le_trans (Nat.one_le_two_pow) hm
  have hr := row_of m hp
  have hle : k ≤ Nat.log 2 m := Nat.le_log_of_pow_le (by norm_num) hm
  have := (f_row (Nat.log 2 m) (m - 2 ^ Nat.log 2 m) (by omega)).1
  rw [show 2 ^ Nat.log 2 m + (m - 2 ^ Nat.log 2 m) = m by omega] at this
  exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) this

theorem f_inj : Function.Injective A209642 := by
  have key : ∀ k (x y : Fin (2 ^ k)), A209642 (2 ^ k + x.val) = A209642 (2 ^ k + y.val) → x = y := by
    intro k x y h
    rw [A209642_row, A209642_row] at h
    have e := nv_inj _ _ (by simp [code_len]) h
    exact bits_inj k (code_injective e)
  intro m m' h
  rcases Nat.eq_zero_or_pos m with h0 | hp <;> rcases Nat.eq_zero_or_pos m' with h0' | hp'
  · omega
  · subst h0; rw [A209642_zero] at h
    have := f_ge_of_ge 0 m' (by simp; omega); omega
  · subst h0'; rw [A209642_zero] at h
    have := f_ge_of_ge 0 m (by simp; omega); omega
  · have hr := row_of m hp
    have hr' := row_of m' hp'
    set k := Nat.log 2 m
    set k' := Nat.log 2 m'
    have hkk : k = k' := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with c | c
      · have a1 := f_lt_of_lt (k + 1) m (by rw [pow_succ]; omega)
        have a2 := f_ge_of_ge k' m' hr'.1
        have : 2 ^ (2 * (k + 1)) ≤ 2 ^ (2 * k' + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      · have a1 := f_lt_of_lt (k' + 1) m' (by rw [pow_succ]; omega)
        have a2 := f_ge_of_ge k m hr.1
        have : 2 ^ (2 * (k' + 1)) ≤ 2 ^ (2 * k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
    have hx := key k ⟨m - 2 ^ k, by omega⟩ ⟨m' - 2 ^ k, by rw [hkk]; omega⟩ (by
      simp only
      rw [show 2 ^ k + (m - 2 ^ k) = m by omega, show 2 ^ k + (m' - 2 ^ k) = m' by rw [hkk]; omega]
      exact h)
    have := congrArg Fin.val hx
    simp only at this
    rw [← hkk] at hr'
    omega

theorem char (m : ℕ) : IsA209641 m ↔ ∃ n, A209642 n = m := by
  constructor
  · rintro ⟨htb, hno⟩
    rcases Nat.eq_zero_or_pos m with h0 | hp
    · exact ⟨0, by rw [A209642_zero, h0]⟩
    · have hb := (tb_iff _).1 htb
      obtain ⟨a, l2, e, hh⟩ := split_ones (binaryWord m)
      rw [e, bal_rep] at hb
      rcases l2 with _ | ⟨b, l3⟩
      · simp [balAux] at hb
        subst hb
        have := nv_binaryWord m
        rw [e] at this; simp [nv] at this; omega
      · cases b
        · obtain ⟨ha, hb3⟩ := hb
          have hno3 : ¬ [false, true, true] <:+: false :: l3 := fun hh =>
            hno (by rw [e]; exact hh.trans (List.suffix_append _ _).isInfix)
          obtain ⟨w, ew, cw⟩ := parse l3.length l3 _ rfl (by simpa using hb3) hno3
          have hl : binaryWord m = treeCode w := by
            rw [e, code_form, ew, cw]
            obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
            simp [List.replicate_succ]
          obtain ⟨x, hx⟩ := (bits_bij w.length).2 (fun i => w[i])
          refine ⟨2 ^ w.length + x.val, ?_⟩
          have hof : List.ofFn (fun i : Fin w.length => w[i]) = w :=
            List.ext_getElem (by simp) (by simp)
          rw [A209642_row, hx, hof, ← hl, nv_binaryWord]
        · simp at hh
  · rintro ⟨n, rfl⟩
    rcases Nat.eq_zero_or_pos n with h0 | hp
    · subst h0
      rw [A209642_zero]
      refine ⟨?_, ?_⟩
      · simp [IsA014486, TotallyBalanced, binaryWord]
      · simp only [binaryWord, Nat.zero_bits, List.reverse_nil]
        intro h; have := h.length_le; simp at this
    · have hr := row_of n hp
      have e := A209642_row (⟨n - 2 ^ Nat.log 2 n, by omega⟩ : Fin (2 ^ Nat.log 2 n))
      simp only at e
      rw [show 2 ^ Nat.log 2 n + (n - 2 ^ Nat.log 2 n) = n by omega] at e
      have hw := binaryWord_nv (treeCode (List.ofFn (bits (⟨n - 2 ^ Nat.log 2 n, by omega⟩ : Fin (2 ^ Nat.log 2 n))))) rfl
      rw [← e] at hw
      refine ⟨?_, ?_⟩
      · rw [IsA014486, hw, tb_iff]; exact code_bal _
      · rw [hw]; exact code_no011 _

end A209861c2
namespace A209861c2
open OMA.S_oeis_a209861_c2
open RowReflectionP

/-- The parent's theorem, with the parent's proof. -/
theorem parent_main : ∀ k : ℕ, ∀ x : Fin (2^k),
    output x+output (reversed x) = 2^k+(2^(k+1)-1) := by
  intro k x
  have hf : bits (reversed x) = RowReflectionP.flip (bits x) := by
    funext i
    simpa [reversed, bits, RowReflectionP.flip, i.isLt] using
      Nat.testBit_two_pow_sub_succ x.isLt i.val
  have h := RowReflectionP.rank_sum (bits x)
  simp only [output, hf, pow_succ]
  omega

theorem order_row {k : ℕ} (x y : Fin (2 ^ k)) :
    A209642 (2 ^ k + y.val) < A209642 (2 ^ k + x.val) ↔
      treeCode (List.ofFn (bits y)) < treeCode (List.ofFn (bits x)) := by
  rw [A209642_row, A209642_row]
  exact (nv_order _ _ (by simp [code_len])).symm

theorem range_filter_fin (N : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ((Finset.range N).filter p).card = (Finset.univ.filter (fun y : Fin N => p y.val)).card := by
  refine Finset.card_bij (fun a ha => ⟨a, by simp at ha; exact ha.1⟩) ?_ ?_ ?_
  · intro a ha; simp at ha ⊢; exact ha.2
  · intro a _ b _ h; simpa using congrArg Fin.val h
  · intro y hy; refine ⟨y.val, by simp at hy ⊢; exact hy, rfl⟩

theorem rowRank_lt {k : ℕ} (f : Fin k → Bool) : rowRank f < 2 ^ k := by
  have : rowRank f < (Finset.univ : Finset (Fin k → Bool)).card := by
    apply Finset.card_lt_card
    exact Finset.filter_ssubset.2 ⟨f, Finset.mem_univ _, lt_irrefl _⟩
  simpa using this

open Classical in
theorem rank_row (k : ℕ) (x : Fin (2 ^ k)) : A209861 (2 ^ k + x.val) = output x := by
  set v := A209642 (2 ^ k + x.val) with hv
  have hPv : IsA209641 v := (char v).2 ⟨_, rfl⟩
  have h1 : A209861 (2 ^ k + x.val) = Nat.count IsA209641 v := by
    rw [A209861, A209640, if_pos hPv]
  have hset : (Finset.range v).filter IsA209641 =
      ((Finset.range (2 ^ (k + 1))).filter (fun m => A209642 m < v)).image A209642 := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hw, hP⟩
      obtain ⟨m, rfl⟩ := (char w).1 hP
      refine ⟨m, ⟨?_, hw⟩, rfl⟩
      by_contra hm
      have := f_ge_of_ge (k + 1) m (by omega)
      have := (f_row k x.val x.isLt).2
      have : 2 ^ (2 * k + 2) ≤ 2 ^ (2 * (k + 1) + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · rintro ⟨m, ⟨_, hm⟩, rfl⟩
      exact ⟨hm, (char _).2 ⟨m, rfl⟩⟩
  have h2 : Nat.count IsA209641 v = Nat.count (fun m => A209642 m < v) (2 ^ k + 2 ^ k) := by
    rw [Nat.count_eq_card_filter_range, hset, Finset.card_image_of_injective _ f_inj,
      Nat.count_eq_card_filter_range, pow_succ, mul_two]
  have h3 : Nat.count (fun m => A209642 m < v) (2 ^ k) = 2 ^ k := by
    rw [Nat.count_eq_card_filter_range, Finset.filter_true_of_mem, Finset.card_range]
    intro m hm
    have a1 := f_lt_of_lt k m (by simpa using hm)
    have a2 := (f_row k x.val x.isLt).1
    have : 2 ^ (2 * k) ≤ 2 ^ (2 * k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have h4 : Nat.count (fun y => A209642 (2 ^ k + y) < v) (2 ^ k) = rowRank (bits x) := by
    rw [Nat.count_eq_card_filter_range, range_filter_fin]
    rw [rowRank]
    refine Finset.card_equiv (Equiv.ofBijective _ (bits_bij k)) ?_
    intro y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.ofBijective_apply]
    exact order_row x y
  rw [h1, h2, Nat.count_add, h3, h4, output]

theorem R_row (k y : ℕ) (hy : y < 2 ^ k) : A054429 (2 ^ k + y) = 2 ^ k + (2 ^ k - 1 - y) := by
  rw [A054429, log_row k y hy]; omega

theorem R_pos (n : ℕ) (hn : 1 ≤ n) : 1 ≤ A054429 n := by
  have hr := row_of n hn
  rw [show n = 2 ^ Nat.log 2 n + (n - 2 ^ Nat.log 2 n) by omega, R_row _ _ (by omega)]
  have := Nat.one_le_two_pow (n := Nat.log 2 n); omega

theorem R_invol (n : ℕ) (hn : 1 ≤ n) : A054429 (A054429 n) = n := by
  have hr := row_of n hn
  set k := Nat.log 2 n
  rw [show n = 2 ^ k + (n - 2 ^ k) by omega, R_row _ _ (by omega), R_row _ _ (by omega)]
  omega

theorem pi_row (n : ℕ) (hn : 1 ≤ n) :
    ∃ k, ∃ x : Fin (2 ^ k), n = 2 ^ k + x.val := by
  have hr := row_of n hn
  exact ⟨Nat.log 2 n, ⟨n - 2 ^ Nat.log 2 n, by omega⟩, by simp only; omega⟩

theorem commute (n : ℕ) (hn : 1 ≤ n) : A209861 (A054429 n) = A054429 (A209861 n) := by
  obtain ⟨k, x, rfl⟩ := pi_row n hn
  have hrev : A054429 (2 ^ k + x.val) = 2 ^ k + (reversed x).val := by
    rw [R_row _ _ x.isLt]; simp [reversed]; omega
  rw [hrev, rank_row, rank_row]
  have h := parent_main k x
  have hr := rowRank_lt (bits x)
  unfold output at h ⊢
  rw [R_row _ _ (rowRank_lt _)]
  rw [pow_succ] at h
  omega

theorem pi_pos (n : ℕ) (hn : 1 ≤ n) : 1 ≤ A209861 n := by
  obtain ⟨k, x, rfl⟩ := pi_row n hn
  rw [rank_row, output]
  have := Nat.one_le_two_pow (n := k); omega

open Classical in
theorem pi_eq (n : ℕ) : A209861 n = Nat.count IsA209641 (A209642 n) := by
  rw [A209861, A209640, if_pos ((char _).2 ⟨n, rfl⟩)]

theorem infinite_P : {m | IsA209641 m}.Infinite := by
  have : {m | IsA209641 m} = Set.range A209642 := by
    ext m; simp [char, Set.mem_range]
  rw [this]
  exact Set.infinite_range_of_injective f_inj

theorem pi_inj : Function.Injective A209861 := by
  intro a b h
  classical
  rw [pi_eq, pi_eq] at h
  exact f_inj (Nat.count_injective ((char _).2 ⟨a, rfl⟩) ((char _).2 ⟨b, rfl⟩) h)

theorem f_A209862 (n : ℕ) : A209642 (A209862 n) = A209641 n := by
  rw [A209862]
  apply Function.invFun_eq
  exact (char _).1 (Nat.nth_mem_of_infinite infinite_P n)

theorem pi_A209862 (n : ℕ) : A209861 (A209862 n) = n := by
  classical
  rw [pi_eq, f_A209862, A209641, Nat.count_nth_of_infinite infinite_P]

theorem pi_zero : A209861 0 = 0 := by
  classical
  rw [pi_eq, A209642_zero, Nat.count_zero]

end A209861c2
namespace A209861c2
open OMA.S_oeis_a209861_c2

theorem mem_eq (n : ℕ) (lev : ℤ) : A209641member n lev =
    if n = 0 then decide (lev = 0)
    else if lev < 0 then false
    else if n % 2 = 0 then A209641member (n / 2) (lev + 1)
    else if (n - 1) / 2 % 2 = 1 ∧ ((n - 1) / 2 - 1) / 2 % 2 = 0 ∧ ((n - 1) / 2 - 1) / 2 ≠ 0 then false
    else A209641member ((n - 1) / 2) (lev - 1) := by
  rw [A209641member]

theorem mem_neg (n : ℕ) (lev : ℤ) (h : lev < 0) : A209641member n lev = false := by
  rw [mem_eq]
  by_cases h0 : n = 0
  · simp [h0]; omega
  · simp [h0, h]

def Sc : ℕ → List Bool → Prop
  | h, [] => h = 0
  | h, false :: t => Sc (h + 1) t
  | h, true :: t => h ≠ 0 ∧ ¬ (∃ r, t = true :: false :: r ∧ r ≠ []) ∧ Sc (h - 1) t

theorem bits_even (q : ℕ) (hq : q ≠ 0) : Nat.bits (2 * q) = false :: Nat.bits q := Nat.bit0_bits q hq
theorem bits_odd (q : ℕ) : Nat.bits (2 * q + 1) = true :: Nat.bits q := Nat.bit1_bits q

theorem bits_ne_nil (q : ℕ) (hq : q ≠ 0) : Nat.bits q ≠ [] := by
  rcases Nat.even_or_odd' q with ⟨r, rfl | rfl⟩
  · rw [bits_even r (by omega)]; simp
  · rw [bits_odd]; simp

theorem forbid_iff (q : ℕ) :
    (q % 2 = 1 ∧ (q - 1) / 2 % 2 = 0 ∧ (q - 1) / 2 ≠ 0) ↔
      ∃ r, Nat.bits q = true :: false :: r ∧ r ≠ [] := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨q1, rfl⟩ : ∃ q1, q = 2 * q1 + 1 := ⟨q / 2, by omega⟩
    have e1 : (2 * q1 + 1 - 1) / 2 = q1 := by omega
    rw [e1] at h2 h3
    obtain ⟨q2, rfl⟩ : ∃ q2, q1 = 2 * q2 := ⟨q1 / 2, by omega⟩
    refine ⟨Nat.bits q2, ?_, bits_ne_nil q2 (by omega)⟩
    rw [bits_odd, bits_even q2 (by omega)]
  · rintro ⟨r, e, hr⟩
    rcases Nat.even_or_odd' q with ⟨q1, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos q1 with h0 | hp
      · subst h0; simp at e
      · rw [bits_even q1 (by omega)] at e; simp at e
    · rw [bits_odd] at e
      simp only [List.cons.injEq, true_and] at e
      refine ⟨by omega, ?_⟩
      have e1 : (2 * q1 + 1 - 1) / 2 = q1 := by omega
      rw [e1]
      rcases Nat.even_or_odd' q1 with ⟨q2, rfl | rfl⟩
      · rcases Nat.eq_zero_or_pos q2 with h0 | hp
        · subst h0; simp_all
        · exact ⟨by omega, by omega⟩
      · rw [bits_odd] at e; simp at e

theorem mem_Sc (n : ℕ) : ∀ h : ℕ, A209641member n h = true ↔ Sc h (Nat.bits n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro h
    rcases Nat.eq_zero_or_pos n with h0 | hp
    · subst h0; rw [mem_eq]; simp [Sc]
    · rcases Nat.even_or_odd' n with ⟨q, rfl | rfl⟩
      · have hq : q ≠ 0 := by omega
        rw [mem_eq, bits_even q hq, Sc]
        simp only [show 2 * q ≠ 0 by omega, if_false, show ¬ ((h : ℤ) < 0) by omega,
          show 2 * q % 2 = 0 by omega, if_true, show 2 * q / 2 = q by omega]
        have := ih q (by omega) (h + 1)
        simpa using this
      · rw [mem_eq, bits_odd, Sc]
        simp only [show 2 * q + 1 ≠ 0 by omega, if_false, show ¬ ((h : ℤ) < 0) by omega,
          show ¬ (2 * q + 1) % 2 = 0 by omega, show (2 * q + 1 - 1) / 2 = q by omega]
        rw [← forbid_iff]
        by_cases hf : q % 2 = 1 ∧ (q - 1) / 2 % 2 = 0 ∧ (q - 1) / 2 ≠ 0
        · rw [if_pos hf]; simp [hf]
        · rw [if_neg hf]
          rcases Nat.eq_zero_or_pos h with h0 | hh
          · subst h0
            simp only [Nat.cast_zero, zero_sub]
            rw [mem_neg _ _ (by norm_num)]; simp
          · have := ih q (by omega) (h - 1)
            rw [show ((h - 1 : ℕ) : ℤ) = (h : ℤ) - 1 by omega] at this
            rw [this]; simp only [hf, not_false_eq_true, true_and]
            exact ⟨fun hs => ⟨by omega, hs⟩, fun hs => hs.2⟩

end A209861c2
namespace A209861c2
open OMA.S_oeis_a209861_c2

def Fb (l : List Bool) : Prop := ∃ s r, l = s ++ true :: true :: false :: r ∧ r ≠ []

theorem Fb_cons (b : Bool) (t : List Bool) :
    Fb (b :: t) ↔ (b = true ∧ ∃ r, t = true :: false :: r ∧ r ≠ []) ∨ Fb t := by
  constructor
  · rintro ⟨s, r, e, hr⟩
    rcases s with _ | ⟨c, s⟩
    · simp at e; exact Or.inl ⟨e.1, r, e.2, hr⟩
    · simp at e; exact Or.inr ⟨s, r, e.2, hr⟩
  · rintro (⟨rfl, r, rfl, hr⟩ | ⟨s, r, rfl, hr⟩)
    · exact ⟨[], r, by simp, hr⟩
    · exact ⟨b :: s, r, by simp, hr⟩

theorem Sc_iff (l : List Bool) : ∀ h, Sc h l ↔ balAux h (l.map not) ∧ ¬ Fb l := by
  induction l with
  | nil =>
    intro h
    simp only [Sc, List.map_nil, balAux]
    refine ⟨fun e => ⟨e, ?_⟩, fun e => e.1⟩
    rintro ⟨s, r, e, -⟩
    have := congrArg List.length e; simp at this
  | cons b t ih =>
    intro h
    cases b
    · rw [Sc, ih, Fb_cons]; simp [balAux]
    · rw [Sc, ih, Fb_cons]; simp [balAux]; tauto

theorem count_not (w : List Bool) (b : Bool) : (w.map not).count b = w.count (!b) := by
  induction w with
  | nil => simp
  | cons c w ih => cases b <;> cases c <;> simp [ih]

theorem bal_rev (w : List Bool) (hw : balAux 0 w) : balAux 0 (w.reverse.map not) := by
  rw [bal_iff] at hw ⊢
  obtain ⟨e, hj⟩ := hw
  simp only [zero_add] at e hj ⊢
  refine ⟨?_, fun j => ?_⟩
  · rw [count_not, count_not]; simp [List.count_reverse]; omega
  · rw [← List.map_take, count_not, count_not]
    simp only [Bool.not_false, Bool.not_true]
    rw [List.take_reverse]
    simp only [List.count_reverse]
    have h1 : w.count true = (w.take (w.length - j)).count true + (w.drop (w.length - j)).count true := by
      rw [← List.count_append, List.take_append_drop]
    have h2 : w.count false = (w.take (w.length - j)).count false + (w.drop (w.length - j)).count false := by
      rw [← List.count_append, List.take_append_drop]
    have := hj (w.length - j)
    omega

theorem bal_rev_iff (l : List Bool) : balAux 0 (l.map not) ↔ balAux 0 l.reverse := by
  constructor
  · intro h
    have := bal_rev _ h
    simpa [List.map_reverse, List.map_map, Function.comp_def] using this
  · intro h
    have := bal_rev _ h
    simpa using this

theorem bits_last (n : ℕ) : ∀ s : List Bool, Nat.bits n ≠ s ++ [false] := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s e
    rcases Nat.eq_zero_or_pos n with h0 | hp
    · subst h0; simp at e
    · rcases Nat.even_or_odd' n with ⟨q, rfl | rfl⟩
      · rw [bits_even q (by omega)] at e
        rcases s with _ | ⟨c, s⟩
        · simp at e; exact bits_ne_nil q (by omega) e
        · simp at e; exact ih q (by omega) s e.2
      · rw [bits_odd] at e
        rcases s with _ | ⟨c, s⟩
        · simp at e
        · simp at e; exact ih q (by omega) s e.2

theorem Fb_iff (n : ℕ) : Fb (Nat.bits n) ↔ [false, true, true] <:+: binaryWord n := by
  rw [binaryWord, show [false, true, true] = [true, true, false].reverse from rfl, List.reverse_infix]
  constructor
  · rintro ⟨s, r, e, -⟩
    exact ⟨s, r, by rw [e]; simp⟩
  · rintro ⟨s, r, e⟩
    rcases r.eq_nil_or_concat with rfl | ⟨r', b, rfl⟩
    · exact absurd e.symm (by simpa using bits_last n (s ++ [true, true]))
    · exact ⟨s, r' ++ [b], by rw [← e]; simp, by simp⟩

theorem member_iff (m : ℕ) : IsA209641 m ↔ A209641member m 0 = true := by
  have := mem_Sc m 0
  simp only [Nat.cast_zero] at this
  rw [this, Sc_iff, bal_rev_iff, Fb_iff, IsA209641, IsA014486, tb_iff, binaryWord]

end A209861c2
namespace A209861c2
open OMA.S_oeis_a209861_c2

theorem main_c2 :
    (∀ k : ℕ, ∀ x : Fin (2^k),
      output x+output (reversed x) = 2^k+(2^(k+1)-1)) ∧
    (∀ m : ℕ, IsA209641 m ↔ A209641member m 0 = true) ∧
    (∀ m : ℕ, IsA209641 m ↔ ∃ n, A209642 n = m) ∧
    Function.Bijective A209861 ∧
    (∀ n : ℕ, A209641 (A209861 n) = A209642 n) ∧
    (∀ n : ℕ, A209642 (A209862 n) = A209641 n) ∧
    (∀ n : ℕ, A209861 (A209862 n) = n ∧ A209862 (A209861 n) = n) ∧
    (∀ n : ℕ, 1 ≤ n → A209861 (A054429 n) = A054429 (A209861 n)) ∧
    (∀ n : ℕ, 1 ≤ n → A209862 (A054429 n) = A054429 (A209862 n)) ∧
    (∀ n : ℕ, 1 ≤ n → (A209861 n = n ↔ A209861 (A054429 n) = A054429 n)) := by
  classical
  have inv2 : ∀ n, A209862 (A209861 n) = n := fun n => pi_inj (pi_A209862 _)
  have pos2 : ∀ n, 1 ≤ n → 1 ≤ A209862 n := by
    intro n hn
    by_contra h0
    have : A209862 n = 0 := by omega
    have := pi_A209862 n
    rw [‹A209862 n = 0›, pi_zero] at this
    omega
  refine ⟨parent_main, member_iff, char, ⟨pi_inj, fun m => ⟨A209862 m, pi_A209862 m⟩⟩, ?_, f_A209862,
    fun n => ⟨pi_A209862 n, inv2 n⟩, commute, ?_, ?_⟩
  · intro n
    rw [pi_eq, A209641, Nat.nth_count ((char _).2 ⟨n, rfl⟩)]
  · intro n hn
    have h := commute (A209862 n) (pos2 n hn)
    rw [pi_A209862] at h
    rw [← h, inv2]
  · intro n hn
    constructor
    · intro h
      rw [commute n hn, h]
    · intro h
      rw [commute n hn] at h
      have := congrArg A054429 h
      rwa [R_invol _ (pi_pos n hn), R_invol _ hn] at this

end A209861c2

theorem OMA.solution : type_of% @OMA.S_oeis_a209861_c2.main := A209861c2.main_c2
