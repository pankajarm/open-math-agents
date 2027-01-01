import OMAStatements.S_oeis_a108430_c2
import Mathlib

/-!
Proof of conjunct (i) by the cycle lemma. Heights: u = +1, U = +2, d = -1. A path `w` of the
entry with q steps U has n - q steps u, n + q steps d and 2n + q steps, and `w ++ [d]` is a
good word (height change -1, every proper prefix of height change >= 0) with those letter
counts; conversely every good word ends with d. Among the rotations of a word of height change
-1, exactly one is good (the one starting right after the first point where the prefix height
reaches its minimum over positions 1, ..., L), so L times the number of good words with given
letter counts is the multinomial number of all words with those counts. Hence the paths with q
steps U number (2n+q)!/((n-q)! q! (n+q+1)!), each with n + q steps d, which is the q-th term of
the entry's formula (k = n + q).

Conjunct (ii): the recurrence for the formula is the former edition's proof on upstream main
(proofs/oeis-a108430.lean, by @JeremyDevs, shortened by @MrBill700), copied below with only the
namespace of `a` changed; it is then transferred to the count by (i).
-/

namespace OMA.P_oeis_a108430_c2

open OMA.S_oeis_a108430_c2 Finset

/-- The height change of a list of steps. -/
def S (w : List Step) : ℤ := (w.map Step.dy).sum

/-- A word whose height change is -1 and whose proper prefixes all have height change >= 0. -/
def Good (g : List Step) : Prop := S g = -1 ∧ ∀ k, k < g.length → 0 ≤ S (g.take k)

instance (g : List Step) : Decidable (Good g) := by unfold Good; infer_instance

lemma S_append (a b : List Step) : S (a ++ b) = S a + S b := by simp [S]

lemma S_rotate (g : List Step) (i : ℕ) : S (g.rotate i) = S g := by
  unfold S; exact ((g.rotate_perm i).map _).sum_eq

lemma good_rotate_iff (g : List Step) (j : ℕ) (hj1 : 1 ≤ j) (hjL : j ≤ g.length)
    (hS : S g = -1) :
    Good (g.rotate j) ↔ (∀ m, j ≤ m → m ≤ g.length → S (g.take j) ≤ S (g.take m)) ∧
      (∀ m, 1 ≤ m → m < j → S (g.take j) < S (g.take m)) := by
  rw [List.rotate_eq_drop_append_take hjL]
  have hlen : (g.drop j ++ g.take j).length = g.length := by simp; omega
  have hsplit : S g = S (g.take j) + S (g.drop j) := by rw [← S_append, List.take_append_drop]
  have hdl : (g.drop j).length = g.length - j := by simp
  constructor
  · rintro ⟨-, h⟩
    refine ⟨fun m hjm hmL => ?_, fun m h1m hmj => ?_⟩
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hjm
      have := h k (by omega)
      rw [List.take_append_of_le_length (by omega)] at this
      rw [List.take_add, S_append]; linarith
    · have := h ((g.drop j).length + m) (by omega)
      rw [List.take_length_add_append, S_append, List.take_take, min_eq_left hmj.le] at this
      linarith
  · rintro ⟨h1, h2⟩
    refine ⟨by rw [S_append, add_comm, ← S_append, List.take_append_drop]; exact hS, fun k hk => ?_⟩
    rw [hlen] at hk
    by_cases hkj : k ≤ g.length - j
    · rw [List.take_append_of_le_length (by omega)]
      have := h1 (j + k) (by omega) (by omega)
      rw [List.take_add, S_append] at this; linarith
    · obtain ⟨t, rfl⟩ : ∃ t, k = (g.drop j).length + t := ⟨k - (g.length - j), by omega⟩
      rw [List.take_length_add_append, S_append, List.take_take, min_eq_left (by omega)]
      have := h2 t (by omega) (by omega)
      linarith

/-- The cycle lemma for height change -1: exactly one rotation by 0, ..., L - 1 is good. -/
lemma cycle_card (g : List Step) (hL : 1 ≤ g.length) (hS : S g = -1) :
    ((range g.length).filter (fun i => Good (g.rotate i))).card = 1 := by
  classical
  set L := g.length with hLdef
  set P : ℕ → ℤ := fun j => S (g.take j) with hP
  have hne : (Icc 1 L).Nonempty := ⟨1, by simp; omega⟩
  obtain ⟨j0, hj0, hmin⟩ := (Icc 1 L).exists_min_image P hne
  have hex : ∃ j, 1 ≤ j ∧ j ≤ L ∧ P j = P j0 := ⟨j0, (mem_Icc.1 hj0).1, (mem_Icc.1 hj0).2, rfl⟩
  set js := Nat.find hex with hjs
  obtain ⟨hjs1, hjsL, hjsP⟩ := Nat.find_spec hex
  have Qjs : Good (g.rotate js) := by
    rw [good_rotate_iff g js hjs1 hjsL hS]
    refine ⟨fun m hm1 hm2 => ?_, fun m hm1 hm2 => ?_⟩
    · show P js ≤ P m
      rw [hjsP]; exact hmin m (mem_Icc.2 ⟨by omega, hm2⟩)
    · show P js < P m
      have h1 : P j0 ≤ P m := hmin m (mem_Icc.2 ⟨hm1, by omega⟩)
      have h2 : ¬ (1 ≤ m ∧ m ≤ L ∧ P m = P j0) := Nat.find_min hex hm2
      have : P m ≠ P j0 := fun h => h2 ⟨hm1, by omega, h⟩
      rw [hjsP]; exact lt_of_le_of_ne h1 (Ne.symm this)
  have uniq : ∀ j, 1 ≤ j → j ≤ L → Good (g.rotate j) → j = js := by
    intro j hj1 hjL hG
    have A := (good_rotate_iff g j hj1 hjL hS).1 hG
    have B := (good_rotate_iff g js hjs1 hjsL hS).1 Qjs
    by_contra hne'
    rcases lt_or_gt_of_ne hne' with h | h
    · have := A.1 js h.le hjsL
      have := B.2 j hj1 h
      change P j ≤ P js at *; linarith
    · have := B.1 j h.le hjL
      have := A.2 js hjs1 h
      change P js ≤ P j at *; linarith
  rw [card_eq_one]
  refine ⟨js % L, ?_⟩
  ext i
  simp only [mem_filter, mem_range, mem_singleton]
  constructor
  · rintro ⟨hi, hG⟩
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [List.rotate_zero, ← List.rotate_length g] at hG
      have := uniq L hL le_rfl (by rwa [hLdef])
      rw [← this, Nat.mod_self]
    · have := uniq i hi0 hi.le hG
      rw [← this, Nat.mod_eq_of_lt hi]
  · rintro rfl
    refine ⟨Nat.mod_lt _ (by omega), ?_⟩
    rw [List.rotate_mod]; exact Qjs


instance : Fintype Step := ⟨{Step.u, Step.U, Step.d}, fun x => by cases x <;> simp⟩

lemma sum_step {M : Type*} [AddCommMonoid M] (f : Step → M) :
    ∑ s : Step, f s = f Step.u + f Step.U + f Step.d := by
  show ∑ s ∈ ({Step.u, Step.U, Step.d} : Finset Step), f s = _
  rw [sum_insert (by decide), sum_insert (by decide), sum_singleton, add_assoc]

/-- Putting a step in front of a word. -/
def consEmb : Step × List Step ↪ List Step :=
  ⟨fun p => p.1 :: p.2, fun p q h => by
    simp only [List.cons.injEq] at h; exact Prod.ext h.1 h.2⟩

lemma consEmb_apply (p : Step × List Step) : consEmb p = p.1 :: p.2 := rfl

/-- The words of length L. -/
def words : ℕ → Finset (List Step)
  | 0 => {[]}
  | L + 1 => ((univ : Finset Step) ×ˢ words L).map consEmb

lemma mem_words (L : ℕ) (w : List Step) : w ∈ words L ↔ w.length = L := by
  induction L generalizing w with
  | zero => simp [words]
  | succ L ih =>
    cases w with
    | nil => simp [words, consEmb_apply]
    | cons s w => simp [words, consEmb_apply, ih]

lemma sum_words_succ {M : Type*} [AddCommMonoid M] (L : ℕ) (f : List Step → M) :
    ∑ w ∈ words (L + 1), f w =
      ∑ w ∈ words L, (f (Step.u :: w) + f (Step.U :: w) + f (Step.d :: w)) := by
  rw [words, sum_map, sum_product, sum_comm]
  exact sum_congr rfl fun w _ => sum_step (fun s => f (s :: w))

lemma map_sum_eq (f : Step → ℤ) (w : List Step) :
    (w.map f).sum = (w.count Step.u : ℤ) * f Step.u + (w.count Step.U : ℤ) * f Step.U
      + (w.count Step.d : ℤ) * f Step.d := by
  induction w with
  | nil => simp
  | cons s w ih => cases s <;> simp [List.count_cons, ih] <;> ring

lemma length_eq_counts (w : List Step) :
    w.count Step.u + w.count Step.U + w.count Step.d = w.length := by
  induction w with
  | nil => simp
  | cons s w ih => cases s <;> simp [List.count_cons] <;> omega

lemma S_rotate' (w : List Step) (i : ℕ) : Good (w.rotate i) → S w = -1 := by
  rintro ⟨h, -⟩; rwa [S_rotate] at h

/-- Double counting with the cycle lemma, for a weight that rotations do not change. -/
lemma double_count (L : ℕ) (F : List Step → ℕ) (hF : ∀ w i, F (w.rotate i) = F w) :
    ∑ w ∈ words L, (if S w = -1 then F w else 0) =
      L * ∑ g ∈ words L, (if Good g then F g else 0) := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp [words, S]
  have step1 : ∀ w ∈ words L, (if S w = -1 then F w else 0) =
      ∑ i ∈ range L, (if Good (w.rotate i) then F w else 0) := by
    intro w hw
    rw [mem_words] at hw
    rw [← sum_filter, sum_const, smul_eq_mul]
    split_ifs with hS
    · rw [← hw, cycle_card w (by omega) hS, one_mul]
    · rw [filter_false_of_mem (fun i _ hG => hS (S_rotate' w i hG)), card_empty, zero_mul]
  rw [sum_congr rfl step1, sum_comm, ← card_range L, ← smul_eq_mul, ← sum_const, card_range]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  refine sum_nbij' (fun w => w.rotate i) (fun w => w.rotate (L - i)) ?_ ?_ ?_ ?_ ?_
  · intro w hw; simp only [mem_words, List.length_rotate] at hw ⊢; exact hw
  · intro w hw; simp only [mem_words, List.length_rotate] at hw ⊢; exact hw
  · intro w hw
    rw [mem_words] at hw
    subst hw
    rw [List.rotate_rotate, show i + (w.length - i) = w.length by omega, List.rotate_length]
  · intro w hw
    rw [mem_words] at hw
    subst hw
    rw [List.rotate_rotate, show w.length - i + i = w.length by omega, List.rotate_length]
  · intro w _; simp only [hF]

/-- The number of words of length L with a letters u and b letters U. -/
def C (L a b : ℕ) : ℕ :=
  ∑ w ∈ words L, (if w.count Step.u = a ∧ w.count Step.U = b then 1 else 0)

lemma C_zero_of_lt (L a b : ℕ) (h : L < a + b) : C L a b = 0 := by
  unfold C
  refine sum_eq_zero fun w hw => ?_
  rw [mem_words] at hw
  have := length_eq_counts w
  rw [if_neg]; omega

lemma C_succ (L a b : ℕ) : C (L + 1) a b =
    (if a = 0 then 0 else C L (a - 1) b) + (if b = 0 then 0 else C L a (b - 1)) + C L a b := by
  unfold C
  rw [sum_words_succ, sum_add_distrib, sum_add_distrib]
  congr 1
  congr 1
  · split_ifs with ha
    · refine sum_eq_zero fun w _ => ?_
      simp [List.count_cons, ha]
    · refine sum_congr rfl fun w _ => ?_
      simp only [List.count_cons]
      simp
      congr 1
      apply propext; omega
  · split_ifs with hb
    · refine sum_eq_zero fun w _ => ?_
      simp [List.count_cons, hb]
    · refine sum_congr rfl fun w _ => ?_
      simp only [List.count_cons]
      simp
      congr 1
      apply propext; omega

lemma C_formula (L : ℕ) : ∀ a b, a + b ≤ L →
    C L a b * (a.factorial * b.factorial * (L - a - b).factorial) = L.factorial := by
  induction L with
  | zero =>
    intro a b h
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
    decide
  | succ L ih =>
    intro a b h
    rw [C_succ]
    have T1 : (if a = 0 then 0 else C L (a - 1) b) *
        (a.factorial * b.factorial * (L + 1 - a - b).factorial) = a * L.factorial := by
      split_ifs with ha
      · simp [ha]
      · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
        have := ih a' b (by omega)
        rw [show L + 1 - (a' + 1) - b = L - a' - b by omega, Nat.factorial_succ, ← this,
          show a' + 1 - 1 = a' by omega]
        ring
    have T2 : (if b = 0 then 0 else C L a (b - 1)) *
        (a.factorial * b.factorial * (L + 1 - a - b).factorial) = b * L.factorial := by
      split_ifs with hb
      · simp [hb]
      · obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
        have := ih a b' (by omega)
        rw [show L + 1 - a - (b' + 1) = L - a - b' by omega, Nat.factorial_succ, ← this,
          show b' + 1 - 1 = b' by omega]
        ring
    have T3 : C L a b * (a.factorial * b.factorial * (L + 1 - a - b).factorial) =
        (L + 1 - a - b) * L.factorial := by
      rcases Nat.lt_or_ge L (a + b) with hl | hl
      · rw [C_zero_of_lt L a b hl, show L + 1 - a - b = 0 by omega]; simp
      · have := ih a b hl
        rw [show L + 1 - a - b = (L - a - b) + 1 by omega, Nat.factorial_succ, ← this]
        ring
    rw [add_mul, add_mul, T1, T2, T3, Nat.factorial_succ]
    have : a + b + (L + 1 - a - b) = L + 1 := by omega
    rw [← add_mul, ← add_mul, this]


instance (n : ℕ) (w : List Step) : Decidable (IsPath n w) := by unfold IsPath; infer_instance

lemma S_eq (w : List Step) : S w =
    (w.count Step.u : ℤ) + 2 * (w.count Step.U : ℤ) - (w.count Step.d : ℤ) := by
  unfold S; rw [map_sum_eq]; simp [Step.dy]; ring

lemma dx_eq (w : List Step) : (w.map Step.dx).sum =
    2 * (w.count Step.u : ℤ) + (w.count Step.U : ℤ) + (w.count Step.d : ℤ) := by
  rw [map_sum_eq]; simp [Step.dx]; ring

lemma path_props (n : ℕ) (w : List Step) (h : IsPath n w) :
    w.count Step.U ≤ n ∧ w.length = 2 * n + w.count Step.U ∧
      w.count Step.d = n + w.count Step.U ∧ w.count Step.u = n - w.count Step.U := by
  obtain ⟨h1, h2, -⟩ := h
  rw [dx_eq] at h1
  have h2' := h2
  change S w = 0 at h2'
  rw [S_eq] at h2'
  have hl := length_eq_counts w
  omega

lemma isPath_iff (n q : ℕ) (hq : q ≤ n) (w : List Step) (hw : w.length = 2 * n + q) :
    IsPath n w ↔
      Good (w ++ [Step.d]) ∧ w.count Step.u = n - q ∧ w.count Step.U = q := by
  constructor
  · intro h
    obtain ⟨p1, p2, p3, p4⟩ := path_props n w h
    have hU : w.count Step.U = q := by omega
    refine ⟨⟨?_, fun k hk => ?_⟩, by omega, hU⟩
    · rw [S_append, show S w = 0 from h.2.1]; simp [S, Step.dy]
    · simp only [List.length_append, List.length_singleton] at hk
      rw [List.take_append_of_le_length (by omega)]
      exact h.2.2 k (by omega)
  · rintro ⟨⟨hS, hpre⟩, hu, hU⟩
    have hSw : S w = 0 := by
      rw [S_append] at hS; simp [S, Step.dy] at hS; unfold S; linarith
    have hl := length_eq_counts w
    have hSw' := hSw
    rw [S_eq] at hSw'
    refine ⟨?_, hSw, fun k hk => ?_⟩
    · rw [dx_eq]; omega
    · have := hpre k (by simp; omega)
      rwa [List.take_append_of_le_length (by omega)] at this

lemma good_last (g : List Step) (hne : g ≠ []) (hG : Good g) : g.dropLast ++ [Step.d] = g := by
  have e := List.dropLast_append_getLast hne
  have hpre := hG.2 (g.length - 1) (by
    have : g.length ≠ 0 := by simpa using hne
    omega)
  rw [← List.dropLast_eq_take] at hpre
  have hS := hG.1
  rw [← e, S_append] at hS
  have key : S [g.getLast hne] ≤ -1 := by linarith
  have hlast : g.getLast hne = Step.d := by
    revert key; generalize g.getLast hne = x; cases x <;> simp [S, Step.dy]
  rw [← hlast]; exact e

/-- The number of good words with n - q letters u and q letters U, of length 2n + q + 1. -/
def G (n q : ℕ) : ℕ :=
  ∑ g ∈ words (2 * n + q + 1),
    (if Good g then (if g.count Step.u = n - q ∧ g.count Step.U = q then 1 else 0) else 0)

lemma G_mul (n q : ℕ) (hq : q ≤ n) :
    (2 * n + q + 1) * G n q = C (2 * n + q + 1) (n - q) q := by
  unfold G C
  rw [← double_count (2 * n + q + 1)
    (fun g => if g.count Step.u = n - q ∧ g.count Step.U = q then 1 else 0)]
  · refine sum_congr rfl fun w hw => ?_
    rw [mem_words] at hw
    split_ifs with h1 h2 h2 <;> try rfl
    exfalso; apply h1
    rw [S_eq]
    have hl := length_eq_counts w
    omega
  · intro w i
    simp only [(w.rotate_perm i).count_eq]

lemma paths_card (n q : ℕ) (hq : q ≤ n) :
    ((words (2 * n + q)).filter (IsPath n)).card =
      ((words (2 * n + q + 1)).filter
        (fun g => Good g ∧ g.count Step.u = n - q ∧ g.count Step.U = q)).card := by
  classical
  refine card_nbij' (fun w => w ++ [Step.d]) List.dropLast ?_ ?_ ?_ ?_
  · intro w hw
    simp only [coe_filter, Set.mem_ofPred_eq, mem_words] at hw ⊢
    have := (isPath_iff n q hq w hw.1).1 hw.2
    refine ⟨by simp [hw.1], this.1, ?_, ?_⟩
    · simp [List.count_append, this.2.1]
    · simp [List.count_append, this.2.2]
  · intro g hg
    simp only [coe_filter, Set.mem_ofPred_eq, mem_words] at hg ⊢
    have hne : g ≠ [] := by intro h; simp [h] at hg
    have e := good_last g hne hg.2.1
    have hlen : g.dropLast.length = 2 * n + q := by simp [hg.1]
    refine ⟨hlen, (isPath_iff n q hq _ hlen).2 ⟨by rw [e]; exact hg.2.1, ?_, ?_⟩⟩
    · obtain ⟨-, -, hu, -⟩ := hg
      rw [← e] at hu; simpa [List.count_append] using hu
    · obtain ⟨-, -, -, hU⟩ := hg
      rw [← e] at hU; simpa [List.count_append] using hU
  · intro w _; simp
  · intro g hg
    simp only [coe_filter, Set.mem_ofPred_eq, mem_words] at hg
    have hne : g ≠ [] := by intro h; simp [h] at hg
    exact good_last g hne hg.2.1


lemma G_eq_card (n q : ℕ) : G n q = ((words (2 * n + q + 1)).filter
    (fun g => Good g ∧ g.count Step.u = n - q ∧ g.count Step.U = q)).card := by
  unfold G
  simp only [← ite_and]
  rw [sum_boole, Nat.cast_id]

lemma dCount_eq (n : ℕ) : dCount n = ∑ q ∈ range (n + 1), (n + q) * G n q := by
  have hset : {w : List Step | IsPath n w} =
      ↑(((range (n + 1)).biUnion fun q => words (2 * n + q)).filter (IsPath n)) := by
    ext w
    simp only [Set.mem_ofPred_eq, coe_filter, mem_biUnion, mem_range, mem_words]
    constructor
    · intro h
      obtain ⟨p1, p2, -, -⟩ := path_props n w h
      exact ⟨⟨w.count Step.U, by omega, p2⟩, h⟩
    · exact fun h => h.2
  unfold dCount
  rw [hset, finsum_mem_coe_finset, sum_filter, sum_biUnion]
  · refine sum_congr rfl fun q hq => ?_
    rw [mem_range] at hq
    have e1 : ∀ w ∈ words (2 * n + q), (if IsPath n w then w.count Step.d else 0) =
        (n + q) * (if IsPath n w then 1 else 0) := by
      intro w hw
      rw [mem_words] at hw
      split_ifs with h
      · obtain ⟨-, p2, p3, -⟩ := path_props n w h
        omega
      · simp
    rw [sum_congr rfl e1, ← mul_sum, sum_boole, paths_card n q (by omega), G_eq_card]
    simp
  · intro q1 _ q2 _ hne
    simp only [Function.onFun]
    rw [disjoint_left]
    intro w h1 h2
    rw [mem_words] at h1 h2
    omega

lemma G_fact (n q : ℕ) (hq : q ≤ n) :
    G n q * ((n - q).factorial * q.factorial * (n + q + 1).factorial) =
      (2 * n + q).factorial := by
  have h1 := G_mul n q hq
  have h2 := C_formula (2 * n + q + 1) (n - q) q (by omega)
  rw [← h1, show 2 * n + q + 1 - (n - q) - q = n + q + 1 by omega,
    Nat.factorial_succ (2 * n + q)] at h2
  have : (2 * n + q + 1) * (G n q * ((n - q).factorial * q.factorial * (n + q + 1).factorial)) =
      (2 * n + q + 1) * (2 * n + q).factorial := by rw [← h2]; ring
  exact Nat.eq_of_mul_eq_mul_left (by omega) this

lemma count_eq_formula (n : ℕ) : (dCount n : ℚ) = a n := by
  rw [dCount_eq]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [a]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold a
  rw [sum_Ico_eq_sum_range, show 2 * (m + 1) + 1 - (m + 1) = m + 1 + 1 by omega, mul_sum]
  push_cast
  refine sum_congr rfl fun q hq => ?_
  rw [mem_range] at hq
  have hG := G_fact (m + 1) q (by omega)
  have hG' : (G (m + 1) q : ℚ) * (((m + 1 - q).factorial : ℚ) * (q.factorial : ℚ) *
      ((m + 1 + q + 1).factorial : ℚ)) = ((2 * (m + 1) + q).factorial : ℚ) := by
    exact_mod_cast hG
  rw [show 2 * (m + 1) - (m + 1 + q) = m + 1 - q by omega,
    show m + 1 + (m + 1 + q) = 2 * (m + 1) + q by omega,
    Nat.cast_choose ℚ (show m + 1 - q ≤ m + 1 by omega),
    Nat.cast_choose ℚ (show m ≤ 2 * (m + 1) + q by omega),
    show m + 1 - (m + 1 - q) = q by omega,
    show 2 * (m + 1) + q - m = m + 1 + q + 1 by omega]
  rw [← hG', Nat.factorial_succ m]
  have f1 : ((m + 1 - q).factorial : ℚ) ≠ 0 := by positivity
  have f2 : (q.factorial : ℚ) ≠ 0 := by positivity
  have f3 : ((m + 1 + q + 1).factorial : ℚ) ≠ 0 := by positivity
  have f4 : (m.factorial : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp

end OMA.P_oeis_a108430_c2


namespace A108430Aux
open Finset

theorem ldown (N k M : ℕ) (h : N + 1 = M) :
    (N.choose k : ℚ) * (M : ℚ) = (M.choose k : ℚ) * ((M : ℚ) - k) := by
  subst h
  by_cases hk : k ≤ N + 1
  swap
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]; simp
  have h := Nat.choose_mul_succ_eq N k
  have h' : ((N.choose k * (N + 1) : ℕ) : ℚ) = (((N + 1).choose k * (N + 1 - k) : ℕ) : ℚ) := by
    rw [h]
  push_cast [Nat.cast_sub hk] at h' ⊢
  linarith

theorem lup (N k M : ℕ) (h : N + 1 = M) :
    (M : ℚ) * (N.choose k : ℚ) = (M.choose (k + 1) : ℚ) * ((k : ℚ) + 1) := by
  subst h
  exact_mod_cast Nat.add_one_mul_choose_eq N k

theorem lright (N k : ℕ) (hk : k ≤ N) :
    (N.choose (k + 1) : ℚ) * (k + 1 : ℚ) = (N.choose k : ℚ) * (N - k : ℚ) := by
  have h := Nat.choose_succ_right_eq N k
  have h' : ((N.choose (k + 1) * (k + 1) : ℕ) : ℚ) = ((N.choose k * (N - k) : ℕ) : ℚ) := by rw [h]
  push_cast [Nat.cast_sub hk] at h'
  linarith

/-- F n j = C(n,j) C(2n+j, n-1). -/
def F (n j : ℕ) : ℚ := (n.choose j : ℚ) * ((2 * n + j).choose (n - 1) : ℚ)

def Pol (n j : ℚ) : ℚ :=
  55*j^2*n^3 + 213*j^2*n^2 + 257*j^2*n + 90*j^2 + 205*j*n^4 + 933*j*n^3 + 1541*j*n^2 + 1083*j*n +
    270*j + 145*n^5 + 897*n^4 + 2077*n^3 + 2208*n^2 + 1054*n + 180

def G (n j : ℕ) : ℚ :=
  (j : ℚ) * Pol n j * ((n + 2).choose j : ℚ) * ((2 * n + j).choose (n - 1) : ℚ) /
    ((n : ℚ) * (n + 2 : ℚ) * (j + n + 2 : ℚ))

def P0 (n : ℚ) : ℚ := (n + 1) * (2 * n + 1) * (5 * n + 8)
def P1 (n : ℚ) : ℚ := 110 * (n + 2) ^ 3 - 264 * (n + 2) ^ 2 + 181 * (n + 2) - 36
def P2 (n : ℚ) : ℚ := -(n + 1) * (2 * n + 5) * (5 * n + 3)

theorem cert (m j : ℕ) (hj : j ≤ m + 3) :
    P0 (m + 1) * F (m + 1) j + P1 (m + 1) * F (m + 2) j + P2 (m + 1) * F (m + 3) j =
      G (m + 1) (j + 1) - G (m + 1) j := by
  set X : ℚ := ((m + 3).choose j : ℚ)
  set Z : ℚ := ((2 * m + j + 2).choose m : ℚ)
  -- first binomials
  have e2 := ldown (m + 2) j (m + 3) rfl
  have e1 := ldown (m + 1) j (m + 2) rfl
  have e3 := lright (m + 3) j hj
  push_cast at e1 e2 e3
  have z1 := lup (2 * m + j + 2) m (2 * m + j + 3) rfl
  have z2 := ldown (2 * m + j + 3) (m + 1) (2 * m + j + 4) rfl
  have z3 := lup (2 * m + j + 4) (m + 1) (2 * m + j + 5) rfl
  have z4 := ldown (2 * m + j + 5) (m + 2) (2 * m + j + 6) rfl
  have z5 := ldown (2 * m + j + 2) m (2 * m + j + 3) rfl
  push_cast at z1 z2 z3 z4 z5
  unfold F G
  simp only [show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega,
    show m + 3 - 1 = m + 2 by omega, show 2 * (m + 1) + j = 2 * m + j + 2 by omega,
    show 2 * (m + 2) + j = 2 * m + j + 4 by omega, show 2 * (m + 3) + j = 2 * m + j + 6 by omega,
    show 2 * (m + 1) + (j + 1) = 2 * m + j + 3 by omega, show m + 1 + 2 = m + 3 by omega]
  rw [show m + 1 + 1 = m + 2 by omega] at z3
  have q2 : ((m + 2).choose j : ℚ) = X * (m + 3 - j : ℚ) / (m + 3 : ℚ) := by
    field_simp; linarith
  have q1 : ((m + 1).choose j : ℚ) = ((m + 2).choose j : ℚ) * (m + 2 - j : ℚ) / (m + 2 : ℚ) := by
    field_simp; linarith
  have q3 : ((m + 3).choose (j + 1) : ℚ) = X * (m + 3 - j : ℚ) / (j + 1 : ℚ) := by
    field_simp; linarith
  have w1 : ((2 * m + j + 3).choose (m + 1) : ℚ) = Z * (2 * (m : ℚ) + j + 3) / (m + 1 : ℚ) := by
    field_simp; linarith
  have w2 : ((2 * m + j + 4).choose (m + 1) : ℚ) =
      ((2 * m + j + 3).choose (m + 1) : ℚ) * (2 * (m : ℚ) + j + 4) / (m + j + 3 : ℚ) := by
    field_simp; linarith
  have w3 : ((2 * m + j + 5).choose (m + 2) : ℚ) =
      ((2 * m + j + 4).choose (m + 1) : ℚ) * (2 * (m : ℚ) + j + 5) / (m + 2 : ℚ) := by
    field_simp; linarith
  have w4 : ((2 * m + j + 6).choose (m + 2) : ℚ) =
      ((2 * m + j + 5).choose (m + 2) : ℚ) * (2 * (m : ℚ) + j + 6) / (m + j + 4 : ℚ) := by
    field_simp; linarith
  have w5 : ((2 * m + j + 3).choose m : ℚ) = Z * (2 * (m : ℚ) + j + 3) / (m + j + 3 : ℚ) := by
    field_simp; linarith
  rw [q1, q2, q3, w4, w3, w2, w1, w5]
  unfold Pol P0 P1 P2
  push_cast
  field_simp
  ring


def H (n j : ℕ) : ℚ :=
  -((j : ℚ) * (5 * j * n + 3 * j + 13 * n ^ 2 + 13 * n + 3) * ((n + 1).choose j : ℚ) *
    ((2 * n + j).choose (n - 1) : ℚ)) / (n : ℚ)

theorem cert2 (m j : ℕ) :
    (2 * (5 * (m + 1 : ℚ) + 3) * ((m : ℚ) + 1 + 1 + j) - (4 * (m + 1 : ℚ) + 3) ^ 2) * F (m + 2) j
      - (m + 1 + 1 : ℚ) * (2 * (m + 1 : ℚ) + 1) * F (m + 1) j = H (m + 1) (j + 1) - H (m + 1) j := by
  set X : ℚ := ((m + 2).choose j : ℚ)
  set Z : ℚ := ((2 * m + j + 2).choose m : ℚ)
  have e1 := ldown (m + 1) j (m + 2) rfl
  have z1 := lup (2 * m + j + 2) m (2 * m + j + 3) rfl
  have z2 := ldown (2 * m + j + 3) (m + 1) (2 * m + j + 4) rfl
  have z5 := ldown (2 * m + j + 2) m (2 * m + j + 3) rfl
  push_cast at e1 z1 z2 z5
  by_cases hj : j ≤ m + 2
  swap
  · have h0 : ∀ i, m + 2 < i → ((m + 2).choose i : ℚ) = 0 := fun i hi => by
      rw [Nat.choose_eq_zero_of_lt hi]; simp
    have h1 : ((m + 1).choose j : ℚ) = 0 := by rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    unfold F H
    simp only [show m + 1 + 1 = m + 2 by omega, h0 j (by omega), h0 (j + 1) (by omega), h1]
    simp
  have e3 := lright (m + 2) j hj
  push_cast at e3
  unfold F H
  simp only [show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega,
    show 2 * (m + 1) + j = 2 * m + j + 2 by omega,
    show 2 * (m + 2) + j = 2 * m + j + 4 by omega,
    show 2 * (m + 1) + (j + 1) = 2 * m + j + 3 by omega, show m + 1 + 1 = m + 2 by omega]
  have q1 : ((m + 1).choose j : ℚ) = X * (m + 2 - j : ℚ) / (m + 2 : ℚ) := by
    field_simp; linarith
  have q3 : ((m + 2).choose (j + 1) : ℚ) = X * (m + 2 - j : ℚ) / (j + 1 : ℚ) := by
    field_simp; linarith
  have w1 : ((2 * m + j + 3).choose (m + 1) : ℚ) = Z * (2 * (m : ℚ) + j + 3) / (m + 1 : ℚ) := by
    field_simp; linarith
  have w2 : ((2 * m + j + 4).choose (m + 1) : ℚ) =
      ((2 * m + j + 3).choose (m + 1) : ℚ) * (2 * (m : ℚ) + j + 4) / (m + j + 3 : ℚ) := by
    field_simp; linarith
  have w5 : ((2 * m + j + 3).choose m : ℚ) = Z * (2 * (m : ℚ) + j + 3) / (m + j + 3 : ℚ) := by
    field_simp; linarith
  rw [q1, q3, w2, w1, w5]
  push_cast
  field_simp
  ring

def u (n : ℕ) : ℚ := ∑ j ∈ range (n + 1), F n j

def s (n : ℕ) : ℚ := ∑ j ∈ range (n + 1), (n + j : ℚ) * F n j

theorem F_zero (n j : ℕ) (h : n < j) : F n j = 0 := by
  simp [F, Nat.choose_eq_zero_of_lt h]

theorem u_ext (n e : ℕ) : ∑ j ∈ range (n + 1 + e), F n j = u n := by
  induction e with
  | zero => rfl
  | succ e ih => rw [← add_assoc, sum_range_succ, ih, F_zero n _ (by omega), add_zero]

theorem u_rec (m : ℕ) :
    P0 (m + 1) * u (m + 1) + P1 (m + 1) * u (m + 2) + P2 (m + 1) * u (m + 3) = 0 := by
  have h := sum_range_sub (fun j => G (m + 1) j) (m + 4)
  rw [← sum_congr rfl (fun j hj => cert m j (by simp at hj; omega))] at h
  simp only [sum_add_distrib, ← mul_sum] at h
  rw [show m + 4 = m + 1 + 1 + 2 by omega, u_ext, show m + 1 + 1 + 2 = m + 2 + 1 + 1 by omega,
    u_ext, show m + 2 + 1 + 1 = m + 3 + 1 + 0 by omega, u_ext] at h
  rw [h]
  simp [G]

theorem s_rel (m : ℕ) :
    2 * (5 * (m + 1 : ℚ) + 3) * s (m + 2) =
      (4 * (m + 1 : ℚ) + 3) ^ 2 * u (m + 2) + (m + 1 + 1 : ℚ) * (2 * (m + 1 : ℚ) + 1) * u (m + 1) := by
  have h := sum_range_sub (fun j => H (m + 1) j) (m + 3)
  rw [← sum_congr rfl (fun j _ => cert2 m j)] at h
  have hu1 : ∑ j ∈ range (m + 3), F (m + 1) j = u (m + 1) := u_ext (m + 1) 1
  have key : ∑ j ∈ range (m + 3),
      ((2 * (5 * (m + 1 : ℚ) + 3) * ((m : ℚ) + 1 + 1 + j) - (4 * (m + 1 : ℚ) + 3) ^ 2) * F (m + 2) j
        - (m + 1 + 1 : ℚ) * (2 * (m + 1 : ℚ) + 1) * F (m + 1) j) =
      2 * (5 * (m + 1 : ℚ) + 3) * s (m + 2) - (4 * (m + 1 : ℚ) + 3) ^ 2 * u (m + 2) -
        (m + 1 + 1 : ℚ) * (2 * (m + 1 : ℚ) + 1) * u (m + 1) := by
    rw [← hu1]
    unfold s u
    simp only [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    push_cast; ring
  have h0 : H (m + 1) (m + 3) - H (m + 1) 0 = 0 := by
    simp [H]
  rw [key, h0] at h
  linarith


theorem a_eq (n : ℕ) (hn : 1 ≤ n) : (n : ℚ) * OMA.S_oeis_a108430_c2.a n = s n := by
  unfold OMA.S_oeis_a108430_c2.a s
  have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [← mul_assoc, mul_one_div_cancel hn', one_mul, sum_Ico_eq_sum_range,
    show 2 * n + 1 - n = n + 1 by omega]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j ≤ n := by simp at hj; omega
  unfold F
  rw [show 2 * n - (n + j) = n - j by omega, Nat.choose_symm hj', show n + (n + j) = 2 * n + j by omega]
  push_cast; ring

def v (n : ℕ) : ℚ := if n = 0 then 0 else u n

theorem u1 : u 1 = 2 := by
  norm_num [u, F, sum_range_succ, Nat.choose]

theorem u2 : u 2 = 20 := by
  norm_num [u, F, sum_range_succ, Nat.choose]

theorem s1 : s 1 = 3 := by
  norm_num [s, F, sum_range_succ, Nat.choose]

theorem E_lem (t : ℕ) :
    (-((t + 2 : ℚ) - 1) * (2 * (t + 2 : ℚ) + 1) * (5 * (t + 2 : ℚ) - 7)) * v (t + 2) +
      (110 * (t + 2 : ℚ) ^ 3 - 264 * (t + 2 : ℚ) ^ 2 + 181 * (t + 2 : ℚ) - 36) * v (t + 1) +
      (((t + 2 : ℚ) - 1) * (2 * (t + 2 : ℚ) - 3) * (5 * (t + 2 : ℚ) - 2)) * v t = 0 := by
  rcases t with _ | t
  · norm_num [v, u1, u2]
  · have h := u_rec t
    simp only [v, show t + 1 + 2 = t + 3 by omega, show t + 1 + 1 = t + 2 by omega, if_neg (by omega : t + 3 ≠ 0),
      if_neg (by omega : t + 2 ≠ 0), if_neg (by omega : t + 1 ≠ 0)]
    unfold P0 P1 P2 at h
    push_cast
    linear_combination h

theorem HS_lem (t : ℕ) :
    2 * (t + 1 : ℚ) * (5 * (t + 1 : ℚ) - 2) * OMA.S_oeis_a108430_c2.a (t + 1) -
      (4 * (t + 1 : ℚ) - 1) ^ 2 * v (t + 1) - (t + 1 : ℚ) * (2 * (t + 1 : ℚ) - 1) * v t = 0 := by
  have ha := a_eq (t + 1) (by omega)
  push_cast at ha
  rcases t with _ | t
  · norm_num [v, u1, s1] at ha ⊢
    linear_combination 6 * ha
  · have h := s_rel t
    simp only [v, show t + 1 + 1 = t + 2 by omega, if_neg (by omega : t + 2 ≠ 0),
      if_neg (by omega : t + 1 ≠ 0)] at ha ⊢
    push_cast at ha h ⊢
    linear_combination 2 * (5 * (t + 1 : ℚ) + 3) * ha + h

end A108430Aux

open A108430Aux in
theorem OMA.P_oeis_a108430_c2.formula_rec : ∀ n : ℕ, 4 ≤ n →
    (n : ℚ) * (2 * (n : ℚ) + 1) * (23982 * (n : ℚ) - 28681) * OMA.S_oeis_a108430_c2.a n
      + (-640736 * (n : ℚ) ^ 3 + 1168048 * (n : ℚ) ^ 2 - 901220 * (n : ℚ) + 247035)
        * OMA.S_oeis_a108430_c2.a (n - 1)
      + (1196488 * (n : ℚ) ^ 3 - 6448608 * (n : ℚ) ^ 2 + 10992587 * (n : ℚ) - 5911365)
        * OMA.S_oeis_a108430_c2.a (n - 2)
      + 2 * (2 * (n : ℚ) - 5) * (28283 * (n : ℚ) - 6993) * ((n : ℚ) - 3)
        * OMA.S_oeis_a108430_c2.a (n - 3) = 0 := by
  intro n hn
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 4 := ⟨n - 4, by omega⟩
  simp only [show t + 4 - 1 = t + 3 by omega, show t + 4 - 2 = t + 2 by omega,
    show t + 4 - 3 = t + 1 by omega]
  have hs0 := HS_lem (t + 3)
  have hs1 := HS_lem (t + 2)
  have hs2 := HS_lem (t + 1)
  have hs3 := HS_lem t
  have e0 := E_lem (t + 2)
  have e1 := E_lem (t + 1)
  have e2 := E_lem t
  simp only [show t + 3 + 1 = t + 4 by omega, show t + 2 + 1 = t + 3 by omega,
    show t + 1 + 1 = t + 2 by omega] at hs0 hs1 hs2 hs3 e0 e1 e2
  push_cast at hs0 hs1 hs2 hs3 e0 e1 e2 ⊢
  apply mul_left_cancel₀ (show 2*((t:ℚ) + 2)*((t:ℚ) + 3)*(5*(t:ℚ) + 3)*(5*(t:ℚ) + 8)*(5*(t:ℚ) + 13)*(5*(t:ℚ) + 18) ≠ 0 by positivity)
  generalize (t:ℚ) = T at hs0 hs1 hs2 hs3 e0 e1 e2 ⊢
  linear_combination
    ((T + 2)*(T + 3)*(2*T + 9)*(5*T + 3)*(5*T + 8)*(5*T + 13)*(23982*T + 67247)) * hs0
    + (-(T + 2)*(5*T + 3)*(5*T + 8)*(5*T + 18)*(640736*T^3 + 6520784*T^2 + 22312164*T + 25676181)) * hs1
    + ((T + 3)*(5*T + 3)*(5*T + 13)*(5*T + 18)*(1196488*T^3 + 7909248*T^2 + 16835147*T + 11456487)) * hs2
    + (2*(T + 2)*(T + 3)*(2*T + 3)*(5*T + 8)*(5*T + 13)*(5*T + 18)*(28283*T + 106139)) * hs3
    + (-(T + 2)*(4*T + 15)^2*(5*T + 3)*(5*T + 8)*(23982*T + 67247)) * e0
    + ((T + 3)*(5*T + 3)*(5*T + 18)*(857092*T^3 + 5164864*T^2 + 9845203*T + 5937259)) * e1
    + (2*(T + 2)*(T + 3)*(2*T + 3)*(5*T + 13)*(5*T + 18)*(28283*T + 106139)) * e2

open OMA.P_oeis_a108430_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a108430_c2.main := by
  refine ⟨count_eq_formula, fun n hn => ?_⟩
  simp only [count_eq_formula]
  exact formula_rec n hn
