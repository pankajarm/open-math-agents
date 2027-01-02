import OMAStatements.S_oeis_a112849_c2
import Mathlib

-- Proof of the A112849 edition (oeis-a112849-c2).
-- Part (i) is @caa1982's merged proof of oeis-a112849 (PR #32618), copied unchanged as
-- `parent_main`. Parts (ii) and (iii), the count of congruence classes of the even cycle, are new
-- here (namespace `OMA.A112849c2Proof`).

namespace OMA.A112849c2Proof

open OMA.S_oeis_a112849_c2

theorem parent_main : ∀ a : ℕ → ℚ, a 1 = 1 →
      (∀ n : ℕ, 2 ≤ n → a n = 1 + (1 / 2) * ((2 * n - 1).choose (n - 1) : ℚ) +
        (1 / 2) * ((2 * n - 1).choose n : ℚ)) →
      ∀ n : ℕ, 4 ≤ n →
        (n : ℚ) * (3 * (n : ℚ) - 5) * a n + (-15 * (n : ℚ) ^ 2 + 31 * (n : ℚ) - 12) * a (n - 1) +
          2 * (3 * (n : ℚ) - 2) * (2 * (n : ℚ) - 3) * a (n - 2) = 0 := by
  intro a _ h n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [h _ (by omega), h _ (by omega), h _ (by omega)]
  simp (disch := omega) [mul_add, add_assoc, Nat.cast_choose ℚ,
    show ∀ m c, m ≤ c → 2*k+c-(k+m) = k+(c-m) by omega, show ∀ c, 2*k+c-k = k+c by omega,
    Nat.factorial_succ]
  field_simp
  ring

section Count

open Finset SimpleGraph

variable {m : ℕ}

/-- vertex with ℕ index, mod N. -/
def vx (m : ℕ) (i : ℕ) : Fin (m + 2) := ⟨i % (m + 2), Nat.mod_lt _ (by omega)⟩

lemma vx_succ (i : ℕ) : vx m (i + 1) = vx m i + 1 := by
  ext
  simp only [vx, Fin.val_add, Fin.val_one']
  rw [Nat.mod_eq_of_lt (show 1 < m + 2 by omega), Nat.mod_add_mod]

lemma vx_val (x : Fin (m + 2)) : vx m x.val = x := by
  ext; simp [vx, Nat.mod_eq_of_lt x.isLt]

lemma vx_N : vx m (m + 2) = 0 := by ext; simp [vx]

/-- `x = y + 1` in `Fin (m+2)` iff the values are congruent. -/
lemma eq_add_one_iff (x y : Fin (m + 2)) :
    x = y + 1 ↔ (x.val : ℤ) ≡ y.val + 1 [ZMOD (m + 2)] := by
  rw [Fin.ext_iff, Fin.val_add, Fin.val_one']
  rw [Nat.add_mod_mod, Int.ModEq]
  have hx : (x.val : ℤ) % (m + 2) = x.val := Int.emod_eq_of_lt (by positivity) (by omega)
  rw [hx]
  constructor
  · intro h; rw [h]; push_cast; rfl
  · intro h
    have : ((x.val : ℕ) : ℤ) = (((y.val + 1) % (m + 2) : ℕ) : ℤ) := by push_cast; exact h
    exact_mod_cast this

lemma adj_iff (x y : Fin (m + 2)) :
    (cycleGraph (m + 2)).Adj x y ↔ x = y + 1 ∨ y = x + 1 := by
  rw [cycleGraph_adj, sub_eq_iff_eq_add, sub_eq_iff_eq_add, add_comm y, add_comm x]



abbrev Z (m : ℕ) := ZMod (m + 2)

lemma val_cast_inj (x y : Fin (m + 2)) :
    (((x.val : ℤ)) : Z m) = ((y.val : ℤ) : Z m) ↔ x = y := by
  rw [ZMod.intCast_eq_intCast_iff, Int.ModEq,
    Int.emod_eq_of_lt (by positivity) (by omega), Int.emod_eq_of_lt (by positivity) (by omega),
    Fin.ext_iff]
  exact_mod_cast Iff.rfl

lemma eq_add_one_iff' (x y : Fin (m + 2)) :
    x = y + 1 ↔ ((x.val : ℤ) : Z m) = ((y.val : ℤ) : Z m) + 1 := by
  rw [eq_add_one_iff, show ((m : ℤ) + 2) = ((m + 2 : ℕ) : ℤ) by push_cast; ring,
    ← ZMod.intCast_eq_intCast_iff]
  push_cast; rfl

/-- The sign of step `i`: `+1` for `i ∈ A`, `-1` otherwise. -/
def sgn (A : Finset ℕ) (i : ℕ) : ℤ := if i ∈ A then 1 else -1

/-- The height after `k` steps. -/
def H (A : Finset ℕ) (k : ℕ) : ℤ := ∑ i ∈ range k, sgn A i

lemma H_zero (A : Finset ℕ) : H A 0 = 0 := by simp [H]

lemma H_succ (A : Finset ℕ) (k : ℕ) : H A (k + 1) = H A k + sgn A k := by
  simp [H, sum_range_succ]

lemma sgn_sq (A : Finset ℕ) (i : ℕ) : sgn A i = 1 ∨ sgn A i = -1 := by
  unfold sgn; split_ifs <;> simp

lemma H_full (A : Finset ℕ) (N : ℕ) (hA : A ⊆ range N) :
    H A N = 2 * (A.card : ℤ) - N := by
  unfold H sgn
  rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_neg, mul_one]
  have h1 : (range N).filter (· ∈ A) = A := by
    ext i; simp only [mem_filter, mem_range]; constructor
    · exact fun h => h.2
    · exact fun h => ⟨mem_range.mp (hA h), h⟩
  have h2 := card_filter_add_card_filter_not (s := range N) (fun i => i ∈ A)
  rw [h1, card_range] at h2
  rw [h1]
  have : ((((range N).filter (fun i => ¬ i ∈ A)).card : ℕ) : ℤ) = N - A.card := by
    have := congrArg (Nat.cast : ℕ → ℤ) h2; push_cast at this; linarith
  rw [this]; ring

lemma abs_sum_sgn (A : Finset ℕ) (s : Finset ℕ) : |∑ i ∈ s, sgn A i| ≤ s.card := by
  calc |∑ i ∈ s, sgn A i| ≤ ∑ i ∈ s, |sgn A i| := abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ s, (1 : ℤ) := sum_congr rfl fun i _ => by
        rcases sgn_sq A i with h | h <;> simp [h]
    _ = s.card := by simp

lemma H_sub (A : Finset ℕ) {x y : ℕ} (hxy : x ≤ y) : H A y - H A x = ∑ i ∈ Ico x y, sgn A i := by
  unfold H; rw [← sum_range_add_sum_Ico _ hxy]; ring

lemma bound_le (A : Finset ℕ) (N : ℕ) (hA : A ⊆ range N) (hc : 2 * A.card = N)
    {x y : ℕ} (hxy : x ≤ y) (hy : y ≤ N) : 2 * |H A y - H A x| ≤ N := by
  have hN : H A N = 0 := by rw [H_full A N hA]; push_cast [← hc]; ring
  have h1 : |H A y - H A x| ≤ (y - x : ℕ) := by
    rw [H_sub A hxy]; simpa using abs_sum_sgn A (Ico x y)
  have h2 : |H A y - H A x| ≤ ((N - y : ℕ) : ℤ) + x := by
    have e : H A y - H A x = -(H A N - H A y) - (H A x - H A 0) := by rw [hN, H_zero]; ring
    rw [e, H_sub A hy, H_sub A (Nat.zero_le x)]
    calc |-(∑ i ∈ Ico y N, sgn A i) - ∑ i ∈ Ico 0 x, sgn A i|
        ≤ |∑ i ∈ Ico y N, sgn A i| + |∑ i ∈ Ico 0 x, sgn A i| := by
          rw [sub_eq_add_neg]; exact (abs_add_le _ _).trans (by rw [abs_neg, abs_neg])
      _ ≤ _ := by
          have := abs_sum_sgn A (Ico y N); have := abs_sum_sgn A (Ico 0 x)
          simp only [Nat.card_Ico, Nat.sub_zero] at *; linarith
  have : ((y - x : ℕ) : ℤ) + ((N - y : ℕ) : ℤ) + x = N := by
    push_cast [Nat.cast_sub hxy, Nat.cast_sub hy]; ring
  linarith

lemma eq_of_zmod (A : Finset ℕ) (hA : A ⊆ range (m + 2)) (hc : 2 * A.card = m + 2)
    {x y : ℕ} (hx : x ≤ m + 2) (hy : y ≤ m + 2)
    (h : ((H A x : ℤ) : Z m) = ((H A y : ℤ) : Z m)) : H A x = H A y := by
  rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd] at h
  have hb : 2 * |H A y - H A x| ≤ (m + 2 : ℕ) := by
    rcases le_total x y with hxy | hxy
    · exact bound_le A _ hA hc hxy hy
    · rw [abs_sub_comm]; exact bound_le A _ hA hc hxy hx
  have := Int.eq_zero_of_abs_lt_dvd h (by push_cast at hb ⊢; linarith [abs_nonneg (H A y - H A x)])
  linarith

/-! ### From an endomorphism to its walk -/

abbrev G (m : ℕ) := cycleGraph (m + 2)

lemma adj_vx (i : ℕ) : (G m).Adj (vx m (i + 1)) (vx m i) := (adj_iff _ _).2 (Or.inl (vx_succ i))

/-- The up-steps of an endomorphism. -/
def Af (f : G m →g G m) : Finset ℕ :=
  (range (m + 2)).filter (fun i => f (vx m (i + 1)) = f (vx m i) + 1)

/-- The position `f(i)` as a residue. -/
def gv (f : G m →g G m) (i : ℕ) : Z m := (((f (vx m i)).val : ℤ) : Z m)

lemma step (f : G m →g G m) (i : ℕ) (hi : i < m + 2) :
    gv f (i + 1) = gv f i + ((sgn (Af f) i : ℤ) : Z m) := by
  have h := f.map_adj (adj_vx (m := m) i)
  rw [adj_iff] at h
  unfold gv sgn
  by_cases hA : i ∈ Af f
  · have h1 : f (vx m (i + 1)) = f (vx m i) + 1 := (mem_filter.mp hA).2
    rw [if_pos hA, (eq_add_one_iff' _ _).1 h1, Int.cast_one]
  · have hn : ¬ f (vx m (i + 1)) = f (vx m i) + 1 := fun h' =>
      hA (mem_filter.mpr ⟨mem_range.mpr hi, h'⟩)
    have h2 := (eq_add_one_iff' _ _).1 (h.resolve_left hn)
    rw [if_neg hA, Int.cast_neg, Int.cast_one]; linear_combination -h2

lemma walk (f : G m →g G m) : ∀ k ≤ m + 2, gv f k = gv f 0 + ((H (Af f) k : ℤ) : Z m) := by
  intro k hk
  induction k with
  | zero => simp [H_zero]
  | succ k ih =>
    rw [step f k (by omega), ih (by omega), H_succ]; push_cast; ring

lemma Af_sub (f : G m →g G m) : Af f ⊆ range (m + 2) := filter_subset _ _

lemma closed (f : G m →g G m) : ((H (Af f) (m + 2) : ℤ) : Z m) = 0 := by
  have h := walk f (m + 2) le_rfl
  have h0 : gv f (m + 2) = gv f 0 := by
    unfold gv; rw [vx_N, show vx m 0 = 0 by ext; simp [vx]]
  rw [h0] at h
  linear_combination -h

lemma card_cases (f : G m →g G m) :
    (Af f).card = 0 ∨ 2 * (Af f).card = m + 2 ∨ (Af f).card = m + 2 := by
  have h := closed f
  rw [H_full _ _ (Af_sub f)] at h
  have h' : ((2 * ((Af f).card : ℤ) - ((m + 2 : ℕ) : ℤ) : ℤ) : ZMod (m + 2)) = 0 := by
    push_cast at h ⊢; exact h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h'
  obtain ⟨t, ht⟩ := h'
  have hc : (Af f).card ≤ m + 2 := by
    have := card_le_card (Af_sub f); rwa [card_range] at this
  have hc' : (((Af f).card : ℕ) : ℤ) ≤ m + 2 := by exact_mod_cast hc
  push_cast at ht
  have h1 : -1 ≤ t := by nlinarith
  have h2 : t ≤ 1 := by nlinarith
  interval_cases t
  · left; omega
  · right; left; omega
  · right; right; omega

lemma ker_iff (f : G m →g G m) (x y : Fin (m + 2)) :
    f x = f y ↔ ((H (Af f) x.val : ℤ) : Z m) = ((H (Af f) y.val : ℤ) : Z m) := by
  have hx := walk f x.val (by omega)
  have hy := walk f y.val (by omega)
  unfold gv at hx hy
  rw [vx_val] at hx hy
  rw [← val_cast_inj, hx, hy, add_right_inj]

/-- The level-set partition of the walk of `A`. -/
def kerH (m : ℕ) (A : Finset ℕ) : Setoid (Fin (m + 2)) := Setoid.ker (fun x : Fin (m + 2) => H A x.val)

lemma H_const (A : Finset ℕ) (s : ℤ) (N : ℕ) (h : ∀ i < N, sgn A i = s) :
    ∀ k ≤ N, H A k = s * k := by
  intro k hk
  induction k with
  | zero => simp [H_zero]
  | succ k ih => rw [H_succ, ih (by omega), h k (by omega)]; push_cast; ring

lemma ker_bot_of_const (f : G m →g G m) (s : ℤ) (hs : s * s = 1)
    (h : ∀ i < m + 2, sgn (Af f) i = s) : Setoid.ker f = ⊥ := by
  ext x y
  rw [Setoid.ker_def, Setoid.bot_def, ker_iff, H_const _ s _ h _ (by omega),
    H_const _ s _ h _ (by omega)]
  constructor
  · intro hxy
    have : (((s * x.val : ℤ) : Z m)) * (s : Z m) = ((s * y.val : ℤ) : Z m) * (s : Z m) := by
      rw [hxy]
    have hs' : ((s : ℤ) : Z m) * (s : Z m) = 1 := by rw [← Int.cast_mul, hs, Int.cast_one]
    have : ((x.val : ℤ) : Z m) = ((y.val : ℤ) : Z m) := by
      push_cast at this hs' ⊢; linear_combination this - ((x.val : Z m) - (y.val : Z m)) * hs'
    exact (val_cast_inj x y).1 this
  · rintro rfl; rfl

lemma ker_cases (f : G m →g G m) :
    Setoid.ker f = ⊥ ∨ (2 * (Af f).card = m + 2 ∧ Setoid.ker f = kerH m (Af f)) := by
  rcases card_cases f with h | h | h
  · left
    apply ker_bot_of_const f (-1) (by norm_num)
    intro i _
    have : Af f = ∅ := card_eq_zero.mp h
    simp [sgn, this]
  · right
    refine ⟨h, ?_⟩
    ext x y
    rw [Setoid.ker_def, kerH, Setoid.ker_def, ker_iff]
    constructor
    · exact eq_of_zmod _ (Af_sub f) h (by omega) (by omega)
    · intro e; rw [e]
  · left
    apply ker_bot_of_const f 1 (by norm_num)
    intro i hi
    have : Af f = range (m + 2) :=
      eq_of_subset_of_card_le (Af_sub f) (by rw [card_range, h])
    simp [sgn, this, hi]

/-! ### From a balanced walk to an endomorphism -/

/-- A residue as a vertex. -/
def fz (m : ℕ) (z : ℤ) : Fin (m + 2) := (z : ZMod (m + 2))

lemma fz_cast (z : ℤ) : (((fz m z).val : ℤ) : Z m) = (z : Z m) := by
  rw [Int.cast_natCast]; exact ZMod.natCast_zmod_val (z : ZMod (m + 2))

lemma H_N_zero (A : Finset ℕ) (hA : A ⊆ range (m + 2)) (hc : 2 * A.card = m + 2) :
    H A (m + 2) = 0 := by
  rw [H_full A _ hA]; push_cast [← hc]; ring

lemma H_fin_succ (A : Finset ℕ) (hA : A ⊆ range (m + 2)) (hc : 2 * A.card = m + 2)
    (y : Fin (m + 2)) : H A (y + 1).val = H A y.val + sgn A y.val := by
  rw [Fin.val_add_one]
  split_ifs with h
  · have hy : y.val = m + 1 := by rw [h]; simp
    rw [H_zero, ← H_succ, hy, H_N_zero A hA hc]
  · have : y.val ≠ m + 1 := fun h' => h (Fin.ext (by simp [h']))
    rw [H_succ]

lemma sgn_cast (A : Finset ℕ) (i : ℕ) :
    ((sgn A i : ℤ) : Z m) = 1 ∨ ((sgn A i : ℤ) : Z m) = -1 := by
  rcases sgn_sq A i with h | h <;> simp [h]

lemma fz_step (A : Finset ℕ) (hA : A ⊆ range (m + 2)) (hc : 2 * A.card = m + 2)
    (y : Fin (m + 2)) :
    fz m (H A (y + 1).val) = fz m (H A y.val) + 1 ∨ fz m (H A y.val) = fz m (H A (y + 1).val) + 1 := by
  rw [eq_add_one_iff', eq_add_one_iff', fz_cast, fz_cast, H_fin_succ A hA hc, Int.cast_add]
  rcases sgn_cast (m := m) A y.val with h | h
  · left; rw [h]
  · right; rw [h]; ring

/-- The endomorphism of a balanced walk. -/
def fA (A : Finset ℕ) (hA : A ⊆ range (m + 2)) (hc : 2 * A.card = m + 2) : G m →g G m where
  toFun x := fz m (H A x.val)
  map_rel' {x y} hxy := by
    rw [adj_iff] at hxy ⊢
    rcases hxy with rfl | rfl
    · exact fz_step A hA hc y
    · exact (fz_step A hA hc x).symm

lemma ker_fA (A : Finset ℕ) (hA : A ⊆ range (m + 2)) (hc : 2 * A.card = m + 2) :
    Setoid.ker (fA A hA hc) = kerH m A := by
  ext x y
  rw [Setoid.ker_def, kerH, Setoid.ker_def]
  change fz m _ = fz m _ ↔ _
  rw [← val_cast_inj, fz_cast, fz_cast]
  constructor
  · exact eq_of_zmod A hA hc (by omega) (by omega)
  · intro e; rw [e]

/-! ### The partitions of balanced walks -/

lemma H_vx (A : Finset ℕ) (hA : A ⊆ range (m + 2)) (hc : 2 * A.card = m + 2) {k : ℕ}
    (hk : k ≤ m + 2) : H A (vx m k).val = H A k := by
  rcases lt_or_eq_of_le hk with h | rfl
  · simp [vx, Nat.mod_eq_of_lt h]
  · rw [vx_N, H_N_zero A hA hc]; simp [H_zero]

lemma sgn_eq_one (A : Finset ℕ) (i : ℕ) : sgn A i = 1 ↔ i ∈ A := by
  unfold sgn; split_ifs with h <;> simp [h]

lemma kerH_vx_iff (A : Finset ℕ) (hA : A ⊆ range (m + 2)) (hc : 2 * A.card = m + 2) {i : ℕ}
    (hi : i + 2 ≤ m + 2) :
    kerH m A (vx m i) (vx m (i + 2)) ↔ ¬ sgn A i = sgn A (i + 1) := by
  rw [kerH, Setoid.ker_def, H_vx A hA hc (by omega), H_vx A hA hc hi, H_succ, H_succ]
  rcases sgn_sq A i with h1 | h1 <;> rcases sgn_sq A (i + 1) with h2 | h2 <;>
    simp [h1, h2] <;> omega

lemma sgn_ne_all (A : Finset ℕ) (hA : A ⊆ range (m + 2)) (hc : 2 * A.card = m + 2) :
    ∃ i, i + 2 ≤ m + 2 ∧ ¬ sgn A i = sgn A (i + 1) := by
  by_contra hne
  push Not at hne
  have hconst : ∀ i < m + 2, sgn A i = sgn A 0 := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih => rw [← hne i (by omega), ih (by omega)]
  rcases sgn_sq A 0 with h0 | h0
  · have : A = range (m + 2) := by
      ext i; constructor
      · exact fun h => hA h
      · intro hi; rw [← sgn_eq_one, hconst i (mem_range.mp hi), h0]
    rw [this, card_range] at hc; omega
  · have : A = ∅ := by
      ext i; simp only [Finset.notMem_empty, iff_false]
      intro hi
      have h2 := hconst i (mem_range.mp (hA hi))
      rw [h0] at h2
      have h1 := (sgn_eq_one A i).2 hi
      rw [h2] at h1; norm_num at h1
    rw [this, card_empty] at hc; omega

lemma kerH_ne_bot (hm : 2 ≤ m) (A : Finset ℕ) (hA : A ⊆ range (m + 2)) (hc : 2 * A.card = m + 2) :
    kerH m A ≠ ⊥ := by
  intro hbot
  obtain ⟨i, hi, hne⟩ := sgn_ne_all A hA hc
  have h := (kerH_vx_iff A hA hc hi).2 hne
  rw [hbot, Setoid.bot_def] at h
  have := congrArg Fin.val h
  simp only [vx] at this
  rcases lt_or_eq_of_le hi with h' | h'
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h'] at this; omega
  · rw [Nat.mod_eq_of_lt (by omega), h', Nat.mod_self] at this; omega

lemma H_compl (A : Finset ℕ) {k : ℕ} (hk : k ≤ m + 2) :
    H (range (m + 2) \ A) k = - H A k := by
  induction k with
  | zero => simp [H_zero]
  | succ k ih =>
    rw [H_succ, H_succ, ih (by omega)]
    have hk' : k ∈ range (m + 2) := mem_range.mpr (by omega)
    unfold sgn
    by_cases h : k ∈ A <;> simp [h, hk'] <;> ring

lemma kerH_compl (A : Finset ℕ) : kerH m (range (m + 2) \ A) = kerH m A := by
  ext x y
  rw [kerH, kerH, Setoid.ker_def, Setoid.ker_def, H_compl A (by omega), H_compl A (by omega), neg_inj]

lemma sgn_mul (A : Finset ℕ) (i : ℕ) : sgn A i * sgn A i = 1 := by
  rcases sgn_sq A i with h | h <;> simp [h]

lemma kerH_inj (A B : Finset ℕ) (hA : A ⊆ range (m + 2)) (hcA : 2 * A.card = m + 2)
    (hB : B ⊆ range (m + 2)) (hcB : 2 * B.card = m + 2) (h : kerH m A = kerH m B) :
    B = A ∨ B = range (m + 2) \ A := by
  have hpat : ∀ i, i + 2 ≤ m + 2 → (sgn A i = sgn A (i + 1) ↔ sgn B i = sgn B (i + 1)) := by
    intro i hi
    have := (kerH_vx_iff A hA hcA hi).symm.trans (h ▸ kerH_vx_iff B hB hcB hi)
    exact not_iff_not.mp this
  have hP : ∀ i < m + 2, sgn A i * sgn B i = sgn A 0 * sgn B 0 := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [← ih (by omega)]
      have hp := hpat i (by omega)
      rcases sgn_sq A i with a1 | a1 <;> rcases sgn_sq A (i + 1) with a2 | a2 <;>
        rcases sgn_sq B i with b1 | b1 <;> rcases sgn_sq B (i + 1) with b2 | b2 <;>
        simp_all
  have hmemA : ∀ i, i ∈ A → i < m + 2 := fun i hi => mem_range.mp (hA hi)
  have hmemB : ∀ i, i ∈ B → i < m + 2 := fun i hi => mem_range.mp (hB hi)
  rcases sgn_sq A 0 with a0 | a0 <;> rcases sgn_sq B 0 with b0 | b0
  rotate_right
  -- the four cases: product 1 gives B = A, product -1 gives the complement
  all_goals first
    | (left
       ext i
       by_cases hi : i < m + 2
       · have := hP i hi
         rw [a0, b0] at this
         rw [← sgn_eq_one, ← sgn_eq_one]
         rcases sgn_sq A i with x | x <;> rcases sgn_sq B i with y | y <;> simp_all
       · exact ⟨fun h => absurd (hmemB i h) hi, fun h => absurd (hmemA i h) hi⟩
       )
    | (right
       ext i
       rw [mem_sdiff, mem_range]
       by_cases hi : i < m + 2
       · have := hP i hi
         rw [a0, b0] at this
         rw [← sgn_eq_one, ← sgn_eq_one]
         rcases sgn_sq A i with x | x <;> rcases sgn_sq B i with y | y <;> simp_all
       · exact ⟨fun h => absurd (hmemB i h) hi, fun h => absurd h.1 hi⟩
       )

/-! ### Counting -/

open Classical in
/-- The partitions of the balanced walks. -/
noncomputable def img (m n : ℕ) : Finset (Setoid (Fin (m + 2))) :=
  ((range (m + 2)).powersetCard n).image (kerH m)

lemma mem_bal {n : ℕ} {A : Finset ℕ} :
    A ∈ (range (m + 2)).powersetCard n ↔ A ⊆ range (m + 2) ∧ A.card = n := mem_powersetCard

open Classical in
lemma range_eq (n : ℕ) (hn : m + 2 = 2 * n) :
    Set.range (fun f : G m →g G m => Setoid.ker f) = ↑(insert ⊥ (img m n)) := by
  classical
  ext K
  simp only [Set.mem_range, coe_insert, Set.mem_insert_iff, mem_coe, img, mem_image]
  constructor
  · rintro ⟨f, rfl⟩
    rcases ker_cases f with h | ⟨hc, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨Af f, mem_bal.2 ⟨Af_sub f, by omega⟩, h.symm⟩
  · rintro (rfl | ⟨A, hA, rfl⟩)
    · refine ⟨SimpleGraph.Hom.id, ?_⟩
      ext x y
      rw [Setoid.ker_def, Setoid.bot_def]
      rfl
    · obtain ⟨hA1, hA2⟩ := mem_bal.1 hA
      exact ⟨fA A hA1 (by omega), ker_fA A hA1 (by omega)⟩

open Classical in
lemma bot_notMem (hm : 2 ≤ m) (n : ℕ) (hn : m + 2 = 2 * n) : (⊥ : Setoid (Fin (m + 2))) ∉ img m n := by
  classical
  simp only [img, mem_image, not_exists, not_and]
  intro A hA h
  obtain ⟨hA1, hA2⟩ := mem_bal.1 hA
  exact kerH_ne_bot hm A hA1 (by omega) h

lemma compl_bal {n : ℕ} (hn : m + 2 = 2 * n) {A : Finset ℕ}
    (hA : A ∈ (range (m + 2)).powersetCard n) : range (m + 2) \ A ∈ (range (m + 2)).powersetCard n := by
  obtain ⟨hA1, hA2⟩ := mem_bal.1 hA
  refine mem_bal.2 ⟨sdiff_subset, ?_⟩
  rw [card_sdiff_of_subset hA1, card_range]; omega

lemma two_card_img (n : ℕ) (hn : m + 2 = 2 * n) :
    2 * (img m n).card = (m + 2).choose n := by
  classical
  have h := card_eq_sum_card_image (kerH m) ((range (m + 2)).powersetCard n)
  rw [card_powersetCard, card_range] at h
  rw [h, img]
  rw [sum_congr rfl (g := fun _ => 2), sum_const, smul_eq_mul, mul_comm]
  intro K hK
  obtain ⟨A0, hA0, rfl⟩ := mem_image.1 hK
  obtain ⟨hA1, hA2⟩ := mem_bal.1 hA0
  have hfib : ((range (m + 2)).powersetCard n).filter (fun A => kerH m A = kerH m A0) =
      {A0, range (m + 2) \ A0} := by
    ext B
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hB, e⟩
      obtain ⟨hB1, hB2⟩ := mem_bal.1 hB
      exact kerH_inj A0 B hA1 (by omega) hB1 (by omega) e.symm
    · rintro (rfl | rfl)
      · exact ⟨hA0, rfl⟩
      · exact ⟨compl_bal hn hA0, kerH_compl A0⟩
  rw [hfib, card_pair]
  intro e
  have : A0 = ∅ := by
    ext i; simp only [Finset.notMem_empty, iff_false]; intro hi
    have := e ▸ hi
    exact (mem_sdiff.1 this).2 hi
  rw [this, card_empty] at hA2; omega

open Classical in
theorem count (hm : 2 ≤ m) (n : ℕ) (hn : m + 2 = 2 * n) :
    2 * Nat.card (Set.range (fun f : G m →g G m => Setoid.ker f)) = (m + 2).choose n + 2 := by
  classical
  rw [range_eq n hn, Nat.card_coe_set_eq, Set.ncard_coe_finset, card_insert_of_notMem (bot_notMem hm n hn),
    mul_add, two_card_img n hn]

theorem count_one : Nat.card (Set.range (fun f : G 0 →g G 0 => Setoid.ker f)) = 1 := by
  have key : ∀ x y : Fin (0 + 2), x ≠ y → x = y + 1 ∨ y = x + 1 := by decide
  have hall : ∀ f : G 0 →g G 0, Setoid.ker f = ⊥ := by
    intro f
    ext x y
    rw [Setoid.ker_def, Setoid.bot_def]
    constructor
    · intro hxy
      by_contra hne
      have hadj : (G 0).Adj x y := by
        rw [adj_iff]; exact key x y hne
      have := f.map_adj hadj
      rw [hxy] at this
      exact SimpleGraph.irrefl _ this
    · rintro rfl; rfl
  have : Set.range (fun f : G 0 →g G 0 => Setoid.ker f) = {⊥} := by
    ext K
    simp only [Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨f, rfl⟩; exact hall f
    · rintro rfl; exact ⟨SimpleGraph.Hom.id, hall _⟩
  rw [this, Nat.card_unique]



end Count

open SimpleGraph in
theorem closed_form (n : ℕ) (hn : 2 ≤ n) :
    (congruenceClasses n : ℚ) = 1 + (1 / 2) * ((2 * n - 1).choose (n - 1) : ℚ) +
      (1 / 2) * ((2 * n - 1).choose n : ℚ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have h : 2 * congruenceClasses (k + 2) = (2 * (k + 2)).choose (k + 2) + 2 :=
    count (m := 2 * k + 2) (by omega) (k + 2) (by ring)
  have hc : (2 * (k + 2)).choose (k + 2) = (2 * (k + 2) - 1).choose (k + 2 - 1) +
      (2 * (k + 2) - 1).choose (k + 2) := by
    rw [show 2 * (k + 2) = (2 * k + 3) + 1 by ring, show k + 2 = (k + 1) + 1 by ring,
      Nat.choose_succ_succ]
    simp
  rw [hc] at h
  simp only [show k + 2 - 1 = k + 1 by omega, show 2 * (k + 2) - 1 = 2 * k + 3 by omega] at h ⊢
  have h' := congrArg (Nat.cast : ℕ → ℚ) h
  push_cast at h'
  linarith

theorem added : (congruenceClasses 1 = 1 ∧
      ∀ n : ℕ, 2 ≤ n → (congruenceClasses n : ℚ) = 1 + (1 / 2) * ((2 * n - 1).choose (n - 1) : ℚ) +
        (1 / 2) * ((2 * n - 1).choose n : ℚ)) ∧
    (∀ n : ℕ, 4 ≤ n →
      (n : ℚ) * (3 * (n : ℚ) - 5) * (congruenceClasses n : ℚ) +
        (-15 * (n : ℚ) ^ 2 + 31 * (n : ℚ) - 12) * (congruenceClasses (n - 1) : ℚ) +
        2 * (3 * (n : ℚ) - 2) * (2 * (n : ℚ) - 3) * (congruenceClasses (n - 2) : ℚ) = 0) := by
  have h1 : congruenceClasses 1 = 1 := count_one
  refine ⟨⟨h1, closed_form⟩, ?_⟩
  exact parent_main (fun n => (congruenceClasses n : ℚ)) (by simp [h1]) closed_form

end OMA.A112849c2Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a112849_c2.main :=
  ⟨OMA.A112849c2Proof.parent_main, OMA.A112849c2Proof.added⟩
