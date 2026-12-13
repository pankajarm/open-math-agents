import OMAStatements.S_mo_88569
import Mathlib
-- Credit: @pankajarm

namespace OMA.P88569

open OMA.S_mo_88569

theorem anti {f : ℕ → ℕ} (hm : ∀ i : ℕ, f (i + 1) ≤ f i) {i j : ℕ} (h : i ≤ j) : f j ≤ f i := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact (hm _).trans ih

theorem D1 (g : ℕ → ℕ) (n : ℕ) : durfeeUpTo g n ≤ n := by
  induction n with
  | zero => simp [durfeeUpTo]
  | succ n ih => simp only [durfeeUpTo]; split_ifs <;> omega

theorem D2 (g : ℕ → ℕ) (n : ℕ) : durfeeUpTo g n = 0 ∨ durfeeUpTo g n ≤ g (durfeeUpTo g n - 1) := by
  induction n with
  | zero => simp [durfeeUpTo]
  | succ n ih =>
    simp only [durfeeUpTo]
    split_ifs with h
    · right; simpa using h
    · exact ih

theorem D3 (g : ℕ → ℕ) (n : ℕ) : ∀ k, durfeeUpTo g n < k → k ≤ n → g (k - 1) < k := by
  induction n with
  | zero => intro k h1 h2; omega
  | succ n ih =>
    intro k h1 h2
    simp only [durfeeUpTo] at h1
    split_ifs at h1 with h
    · omega
    · rcases Nat.lt_or_ge k (n + 1) with hk | hk
      · exact ih k h1 (by omega)
      · have : k = n + 1 := by omega
        subst this; simp only [Nat.add_sub_cancel]; omega

theorem durfee_eq (g : ℕ → ℕ) (n d : ℕ) (h1 : d ≤ n) (h2 : d = 0 ∨ d ≤ g (d - 1))
    (h3 : ∀ k, d < k → k ≤ n → g (k - 1) < k) : durfeeUpTo g n = d := by
  rcases lt_trichotomy (durfeeUpTo g n) d with h | h | h
  · have := D3 g n d h h1; omega
  · exact h
  · have := h3 _ h (D1 g n)
    rcases D2 g n with h' | h' <;> omega

theorem P1 {f : ℕ → ℕ} {N : ℕ} (hf : IsPartition f N) :
    ∀ i, i < durfeeUpTo f N → durfeeUpTo f N ≤ f i := by
  intro i hi
  rcases D2 f N with h | h
  · omega
  · exact h.trans (anti hf.1 (by omega))

theorem P2 {f : ℕ → ℕ} {N : ℕ} (hf : IsPartition f N) : f (durfeeUpTo f N) ≤ durfeeUpTo f N := by
  rcases Nat.lt_or_ge (durfeeUpTo f N) N with h | h
  · have := D3 f N (durfeeUpTo f N + 1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at this; omega
  · have := D1 f N
    rw [hf.2 _ h]; omega

theorem uniq {f : ℕ → ℕ} (p : ℕ) (hp1 : ∀ i, i < p → p ≤ f i) (hp2 : f p ≤ p)
    (q : ℕ) (hq1 : ∀ i, i < q → q ≤ f i) (hq2 : f q ≤ q) : q = p := by
  rcases lt_trichotomy q p with h | h | h
  · have := hp1 q h; omega
  · exact h
  · have := hq1 p h; omega

theorem plus_part {f : ℕ → ℕ} {N p : ℕ} (hf : IsPartition f N) (hpN : p ≤ N)
    (hp1 : ∀ i, i < p → p ≤ f i) (hp2 : f p ≤ p) : IsPartition (lamPlusParts f p) (N + 1) := by
  constructor
  · intro i
    have := hf.1 i
    by_cases h1 : i + 1 < p
    · simp only [lamPlusParts, if_pos h1, if_pos (show i < p by omega)]; omega
    by_cases h2 : i + 1 = p
    · simp only [lamPlusParts, if_neg h1, if_pos h2, if_pos (show i < p by omega)]
      have := hp1 i (by omega); omega
    by_cases h3 : i = p
    · subst h3
      simp only [lamPlusParts, if_neg h1, if_neg h2, lt_irrefl, if_false, if_true,
        Nat.add_sub_cancel]
      omega
    · simp only [lamPlusParts, if_neg h1, if_neg h2, if_neg h3, Nat.add_sub_cancel,
        if_neg (show ¬ i < p by omega)]
      have := hf.1 (i - 1)
      rw [show i - 1 + 1 = i by omega] at this; exact this
  · intro i hi
    unfold lamPlusParts
    split_ifs <;> try omega
    exact hf.2 _ (by omega)

theorem plus_cell (f : ℕ → ℕ) (p i j : ℕ) : InDiag (lamPlusParts f p) i j ↔
    (i < p ∧ (j = 0 ∨ InDiag f i (j - 1))) ∨ (i = p ∧ j ≤ p) ∨ (p < i ∧ InDiag f (i - 1) j) := by
  unfold InDiag lamPlusParts
  split_ifs <;> omega

theorem plus_durfee {f : ℕ → ℕ} {N p : ℕ} (hf : IsPartition f N) (hpN : p ≤ N)
    (hp2 : f p ≤ p) : durfeeUpTo (lamPlusParts f p) (N + 1) = p + 1 := by
  apply durfee_eq _ _ _ (by omega)
  · right; simp [lamPlusParts]
  · intro k hk1 hk2
    unfold lamPlusParts
    split_ifs <;> try omega
    have := anti hf.1 (show p ≤ k - 1 - 1 by omega)
    omega

theorem plus_sum_lo (f : ℕ → ℕ) (p : ℕ) : ∀ n, n ≤ p →
    sumUpTo (lamPlusParts f p) n = sumUpTo f n + n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    simp only [sumUpTo]
    rw [ih (by omega)]
    simp only [lamPlusParts, if_pos (show n < p by omega)]
    omega

theorem plus_sum_hi (f : ℕ → ℕ) (p : ℕ) : ∀ n, p ≤ n →
    sumUpTo (lamPlusParts f p) (n + 1) = sumUpTo f n + 2 * p + 1 := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [sumUpTo]
    rw [plus_sum_lo f p p le_rfl]
    simp [lamPlusParts]; omega
  | succ n hn ih =>
    rw [sumUpTo, ih, sumUpTo]
    simp only [lamPlusParts, if_neg (show ¬ n + 1 < p by omega),
      if_neg (show ¬ n + 1 = p by omega), Nat.add_sub_cancel]
    omega

theorem part1 (f : ℕ → ℕ) (N : ℕ) (hf : IsPartition f N) :
    let p := durfeeUpTo f N
    ((∀ i : Nat, i < p → p ≤ f i) ∧ f p ≤ p) ∧
      (∀ q : Nat, (∀ i : Nat, i < q → q ≤ f i) ∧ f q ≤ q → q = p) ∧
      IsPartition (lamPlusParts f p) (N + 1) ∧
      (∀ i j : Nat, InDiag (lamPlusParts f p) i j ↔
        (i < p ∧ (j = 0 ∨ InDiag f i (j - 1))) ∨
        (i = p ∧ j ≤ p) ∨
        (p < i ∧ InDiag f (i - 1) j)) ∧
      durfeeUpTo (lamPlusParts f p) (N + 1) = p + 1 ∧
      sumUpTo (lamPlusParts f p) (N + 1) = sumUpTo f N + 2 * p + 1 := by
  intro p
  have hp1 : ∀ i, i < p → p ≤ f i := P1 hf
  have hp2 : f p ≤ p := P2 hf
  have hpN : p ≤ N := D1 f N
  refine ⟨⟨hp1, hp2⟩, fun q hq => uniq p hp1 hp2 q hq.1 hq.2, plus_part hf hpN hp1 hp2,
    plus_cell f p, plus_durfee hf hpN hp2, plus_sum_hi f p N hpN⟩

end OMA.P88569

namespace OMA.P88569

open OMA.S_mo_88569

theorem eq_of_lt_iff {a b : ℕ} (h : ∀ i, i < a ↔ i < b) : a = b := by
  rcases lt_trichotomy a b with h1 | h1 | h1
  · have := (h a).mpr h1; omega
  · exact h1
  · have := (h b).mp h1; omega

theorem conj_cell_gen {f : ℕ → ℕ} (hm : ∀ i : ℕ, f (i + 1) ≤ f i) (j : ℕ) :
    ∀ n i, i < conjParts f n j ↔ i < n ∧ j < f i := by
  intro n
  induction n with
  | zero => intro i; simp [conjParts]
  | succ n ih =>
    intro i
    simp only [conjParts]
    by_cases hj : j < f n
    · rw [if_pos hj]
      have hc : conjParts f n j = n := by
        apply eq_of_lt_iff
        intro i'
        rw [ih]
        constructor
        · exact fun h => h.1
        · intro h; exact ⟨h, lt_of_lt_of_le hj (anti hm h.le)⟩
      rw [hc]
      constructor
      · intro h
        exact ⟨h, lt_of_lt_of_le hj (anti hm (by omega))⟩
      · intro h; exact h.1
    · rw [if_neg hj, add_zero, ih]
      constructor
      · intro h; exact ⟨by omega, h.2⟩
      · intro h
        refine ⟨?_, h.2⟩
        rcases Nat.lt_or_ge i n with h' | h'
        · exact h'
        · have : i = n := by omega
          subst this; exact absurd h.2 hj

theorem conj_cell {f : ℕ → ℕ} {N : ℕ} (hf : IsPartition f N) (i j : ℕ) :
    i < conjParts f N j ↔ j < f i := by
  rw [conj_cell_gen hf.1 j N i]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    by_contra hc
    rw [hf.2 i (by omega)] at h; omega

theorem conj_part {f : ℕ → ℕ} {N : ℕ} (hf : IsPartition f N) :
    IsPartition (conjParts f N) (f 0) := by
  constructor
  · intro j
    apply Nat.le_of_not_lt
    intro h
    have h1 := (conj_cell hf (conjParts f N j) (j + 1)).mp h
    have h2 := (conj_cell hf (conjParts f N j) j).mpr (by omega)
    omega
  · intro j hj
    apply Nat.eq_zero_of_not_pos
    intro h
    have := (conj_cell hf 0 j).mp h
    omega

theorem conj_durfee {f : ℕ → ℕ} {N : ℕ} (hf : IsPartition f N) :
    durfeeUpTo (conjParts f N) (f 0) = durfeeUpTo f N := by
  have hp1 := P1 hf
  have hp2 := P2 hf
  set p := durfeeUpTo f N
  apply durfee_eq
  · rcases Nat.eq_zero_or_pos p with h | h
    · omega
    · have := hp1 (p - 1) (by omega)
      have := anti hf.1 (Nat.zero_le (p - 1))
      omega
  · rcases Nat.eq_zero_or_pos p with h | h
    · left; exact h
    · right
      have := hp1 (p - 1) (by omega)
      have := (conj_cell hf (p - 1) (p - 1)).mpr (by omega)
      omega
  · intro k hk1 hk2
    apply Nat.lt_of_not_le
    intro h
    have := (conj_cell hf (k - 1) (k - 1)).mp (by omega)
    have := anti hf.1 (show p ≤ k - 1 by omega)
    omega

theorem conj_plus {f : ℕ → ℕ} {N : ℕ} (hf : IsPartition f N) (j : ℕ) :
    lamPlusParts (conjParts f N) (durfeeUpTo f N) j =
      conjParts (lamPlusParts f (durfeeUpTo f N)) (N + 1) j := by
  have hp1 := P1 hf
  have hp2 := P2 hf
  have hpN := D1 f N
  set p := durfeeUpTo f N
  have hP := plus_part hf hpN hp1 hp2
  apply eq_of_lt_iff
  intro i
  rw [conj_cell hP i j]
  have hc := fun a b => conj_cell hf a b
  unfold lamPlusParts
  by_cases hj1 : j < p
  · rw [if_pos hj1]
    by_cases hi1 : i < p
    · rw [if_pos hi1]
      have := hp1 i hi1
      have := hp1 j hj1
      rcases Nat.eq_zero_or_pos i with h | h
      · subst h; omega
      · have := hc (i - 1) j
        have := hp1 (i - 1) (by omega)
        omega
    by_cases hi2 : i = p
    · rw [if_neg hi1, if_pos hi2]
      have := hp1 j hj1
      have := hc (i - 1) j
      have := hp1 (i - 1) (by omega)
      omega
    · rw [if_neg hi1, if_neg hi2]
      have := hc (i - 1) j
      omega
  by_cases hj2 : j = p
  · rw [if_neg hj1, if_pos hj2]
    by_cases hi1 : i < p
    · rw [if_pos hi1]
      have := hp1 i hi1
      omega
    by_cases hi2 : i = p
    · rw [if_neg hi1, if_pos hi2]; omega
    · rw [if_neg hi1, if_neg hi2]
      have := anti hf.1 (show p ≤ i - 1 by omega)
      omega
  · rw [if_neg hj1, if_neg hj2]
    have := hc i (j - 1)
    by_cases hi1 : i < p
    · rw [if_pos hi1]; omega
    by_cases hi2 : i = p
    · rw [if_neg hi1, if_pos hi2]
      subst hi2
      omega
    · rw [if_neg hi1, if_neg hi2]
      have := anti hf.1 (show p ≤ i - 1 by omega)
      have := anti hf.1 (show p ≤ i by omega)
      omega

end OMA.P88569

namespace OMA.P88569

open OMA.S_mo_88569

theorem inner_part {f : ℕ → ℕ} {N : ℕ} (hf : IsPartition f N) :
    IsPartition (lamInnerParts f) (N + 1) := by
  constructor
  · intro i
    have h0 := hf.1 i
    unfold lamInnerParts
    simp only [Nat.add_sub_cancel, Nat.add_one_ne_zero, if_false]
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h; simp only [if_true]; split_ifs <;> omega
    · rw [if_neg (by omega : i ≠ 0)]
      have := hf.1 (i - 1)
      rw [show i - 1 + 1 = i by omega] at this
      split_ifs <;> omega
  · intro i hi
    unfold lamInnerParts
    rw [if_neg (by omega : i ≠ 0), hf.2 i (by omega), hf.2 (i - 1) (by omega)]
    simp

theorem le_inner (f : ℕ → ℕ) (i : ℕ) : f i ≤ lamInnerParts f i := by
  unfold lamInnerParts
  split_ifs with h <;> try omega
  subst h; omega

theorem le_plus {f : ℕ → ℕ} {N : ℕ} (hf : IsPartition f N) (i : ℕ) :
    f i ≤ lamPlusParts f (durfeeUpTo f N) i := by
  have hp2 := P2 hf
  unfold lamPlusParts
  split_ifs with h1 h2
  · omega
  · subst h2; omega
  · have := anti hf.1 (show i - 1 ≤ i by omega); omega

theorem inner_le_plus {f : ℕ → ℕ} {N : ℕ} (hf : IsPartition f N) :
    SubDiag (lamInnerParts f) (lamPlusParts f (durfeeUpTo f N)) := by
  intro i
  have hp1 := P1 hf
  have hp2 := P2 hf
  set p := durfeeUpTo f N
  unfold lamInnerParts lamPlusParts
  by_cases hi0 : i = 0
  · subst hi0
    simp only [if_true]
    by_cases hp : 0 < p
    · rw [if_pos hp]
    · rw [if_neg hp, if_pos (by omega)]
      have : p = 0 := by omega
      rw [this] at hp2 ⊢; omega
  · rw [if_neg hi0]
    have := anti hf.1 (show i - 1 ≤ i by omega)
    by_cases hi1 : i < p
    · rw [if_pos hi1]; split_ifs <;> omega
    by_cases hi2 : i = p
    · rw [if_neg hi1, if_pos hi2]; subst hi2; split_ifs <;> omega
    · rw [if_neg hi1, if_neg hi2]; split_ifs <;> omega

theorem sum_le1 {f g : ℕ → ℕ} (hle : ∀ i, f i ≤ g i) :
    ∀ n i, i < n → sumUpTo f n + (g i - f i) ≤ sumUpTo g n := by
  intro n
  induction n with
  | zero => intro i h; omega
  | succ n ih =>
    intro i hi
    simp only [sumUpTo]
    have := hle n
    rcases Nat.lt_or_ge i n with h | h
    · have := ih i h; omega
    · have : i = n := by omega
      subst this
      have := sum_mono hle i
      omega
where
  sum_mono {f g : ℕ → ℕ} (hle : ∀ i, f i ≤ g i) : ∀ n, sumUpTo f n ≤ sumUpTo g n := by
    intro n
    induction n with
    | zero => simp [sumUpTo]
    | succ n ih => simp only [sumUpTo]; have := hle n; omega

theorem sum_le2 {f g : ℕ → ℕ} (hle : ∀ i, f i ≤ g i) :
    ∀ n i i', i < n → i' < n → i ≠ i' →
      sumUpTo f n + (g i - f i) + (g i' - f i') ≤ sumUpTo g n := by
  intro n
  induction n with
  | zero => intro i i' h; omega
  | succ n ih =>
    intro i i' hi hi' hne
    simp only [sumUpTo]
    have := hle n
    rcases Nat.lt_or_ge i n with h | h
    · rcases Nat.lt_or_ge i' n with h' | h'
      · have := ih i i' h h' hne; omega
      · have : i' = n := by omega
        subst this
        have := sum_le1 hle i' i h; omega
    · have : i = n := by omega
      subst this
      have := sum_le1 hle i i' (by omega); omega

theorem pieri {f : ℕ → ℕ} {N : ℕ} (hf : IsPartition f N) (g : ℕ → ℕ)
    (hg : IsPartition g (N + 1)) (hs : StrictSubDiag f g)
    (hsum : sumUpTo g (N + 1) = sumUpTo f N + 1) :
    SubDiag g (lamInnerParts f) ∧ SubDiag g (lamPlusParts f (durfeeUpTo f N)) := by
  obtain ⟨hle, r, hr⟩ := hs
  have hfN : sumUpTo f (N + 1) = sumUpTo f N := by
    simp only [sumUpTo]; rw [hf.2 N le_rfl]; rfl
  have hrN : r < N + 1 := by
    by_contra h; rw [hg.2 r (by omega)] at hr; omega
  have hgr : g r = f r + 1 := by
    have := sum_le1 hle (N + 1) r hrN; omega
  have hother : ∀ i, i ≠ r → g i = f i := by
    intro i hi
    have := hle i
    rcases Nat.lt_or_ge i (N + 1) with h | h
    · have := sum_le2 hle (N + 1) r i hrN h (Ne.symm hi); omega
    · rw [hg.2 i h, hf.2 i (by omega)]
  have hin : SubDiag g (lamInnerParts f) := by
    intro i
    by_cases hi : i = r
    · subst hi
      unfold lamInnerParts
      by_cases h0 : i = 0
      · rw [if_pos h0]; subst h0; omega
      · rw [if_neg h0]
        have h1 := hg.1 (i - 1)
        rw [show i - 1 + 1 = i by omega, hother (i - 1) (by omega)] at h1
        rw [if_pos (by omega)]; omega
    · rw [hother i hi]; exact le_inner f i
  exact ⟨hin, fun i => (hin i).trans (inner_le_plus hf i)⟩

theorem strict_at {f : ℕ → ℕ} {N : ℕ} (hf : IsPartition f N) :
    f (durfeeUpTo f N) < lamPlusParts f (durfeeUpTo f N) (durfeeUpTo f N) := by
  have := P2 hf
  rw [lamPlusParts, if_neg (lt_irrefl _), if_pos rfl]
  omega

theorem part3 (f : ℕ → ℕ) (N : ℕ) (hf : IsPartition f N) :
    let p := durfeeUpTo f N
    IsPartition (lamInnerParts f) (N + 1) ∧
      StrictSubDiag f (lamPlusParts f p) ∧
      SubDiag (lamInnerParts f) (lamPlusParts f p) ∧
      (∀ g : Nat → Nat, IsPartition g (N + 1) →
        StrictSubDiag f g →
        sumUpTo g (N + 1) = sumUpTo f N + 1 →
        SubDiag g (lamInnerParts f) ∧ SubDiag g (lamPlusParts f p)) := by
  intro p
  refine ⟨inner_part hf, ⟨le_plus hf, durfeeUpTo f N, ?_⟩, inner_le_plus hf,
    fun g hg hs hsum => pieri hf g hg hs hsum⟩
  exact strict_at hf

theorem part2 (f : ℕ → ℕ) (N : ℕ) (hf : IsPartition f N) :
    let p := durfeeUpTo f N
    IsPartition (conjParts f N) (f 0) ∧
      (∀ i j : Nat, InDiag (conjParts f N) j i ↔ InDiag f i j) ∧
      durfeeUpTo (conjParts f N) (f 0) = p ∧
      (∀ j : Nat, lamPlusParts (conjParts f N) p j =
        conjParts (lamPlusParts f p) (N + 1) j) := by
  intro p
  exact ⟨conj_part hf, fun i j => conj_cell hf i j, conj_durfee hf, conj_plus hf⟩

theorem part4 :
    (∀ k : Nat, 1 ≤ k →
        durfeeUpTo (singleRow k) 1 = 1 ∧
        (∀ i : Nat, lamPlusParts (singleRow k) 1 i = twoRow (k + 1) 2 i) ∧
        (∀ i : Nat, lamInnerParts (singleRow k) i = twoRow (k + 1) 1 i) ∧
        StrictSubDiag (lamInnerParts (singleRow k)) (lamPlusParts (singleRow k) 1)) ∧
     (durfeeUpTo ex311 3 = 1 ∧
        ∀ i : Nat, lamPlusParts ex311 1 i = fourRow 4 2 1 1 i) ∧
     (durfeeUpTo ex331 3 = 2 ∧
        (∀ i : Nat, lamPlusParts ex331 2 i = fourRow 4 4 3 1 i) ∧
        (∀ i : Nat, lamInnerParts ex331 i = fourRow 4 3 2 1 i) ∧
        StrictSubDiag (lamInnerParts ex331) (lamPlusParts ex331 2)) := by
  refine ⟨?_, ⟨by decide, ?_⟩, ⟨by decide, ?_, ?_, ?_⟩⟩
  · intro k hk
    have hp : ∀ i : Nat, lamPlusParts (singleRow k) 1 i = twoRow (k + 1) 2 i := by
      intro i
      rcases i with _ | _ | i <;> simp [lamPlusParts, singleRow, twoRow]
    have hi : ∀ i : Nat, lamInnerParts (singleRow k) i = twoRow (k + 1) 1 i := by
      intro i
      rcases i with _ | _ | i <;> simp [lamInnerParts, singleRow, twoRow] <;> omega
    refine ⟨?_, hp, hi, ?_, 1, ?_⟩
    · simp [durfeeUpTo, singleRow]; omega
    · intro i; rw [hp, hi]
      rcases i with _ | _ | i <;> simp [twoRow]
    · rw [hp, hi]; simp [twoRow]
  · intro i
    rcases i with _ | _ | _ | _ | i <;> simp [lamPlusParts, ex311, fourRow]
  · intro i
    rcases i with _ | _ | _ | _ | i <;> simp [lamPlusParts, ex331, fourRow]
  · intro i
    rcases i with _ | _ | _ | _ | i <;> simp [lamInnerParts, ex331, fourRow]
  · refine ⟨?_, 1, by decide⟩
    intro i
    rcases i with _ | _ | _ | _ | i <;> simp [lamInnerParts, lamPlusParts, ex331]

end OMA.P88569

open OMA.P88569 in
theorem OMA.solution : type_of% @OMA.S_mo_88569.main :=
  ⟨part1, part2, part3, part4⟩
