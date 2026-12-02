import OMAStatements.S_mo_372973
import Mathlib

namespace OMA.W214

open OMA.S_mo_372973

theorem upper {m : ℕ} (w : Fin m → Bool) (V n k : ℕ)
    (h : 1 ≤ n ∧ n ≤ V ∧ 1 ≤ k ∧ ∀ i : Fin m, (k + (i : ℕ) ∣ n ↔ w i = true)) : N w ≤ V :=
  (Nat.sInf_le (show n ∈ {n : ℕ | 1 ≤ n ∧ Occurs w n} from ⟨h.1, k, h.2.2.1, h.2.2.2⟩)).trans h.2.1

theorem lower {m : ℕ} (w : Fin m → Bool) (i0 : Fin m) (hi : w i0 = true) (V : ℕ)
    (h : ∀ k < V, ∀ j < V / (k + (i0 : ℕ)) + 1, ¬ (1 ≤ k ∧ j * (k + (i0 : ℕ)) < V ∧
      ∀ i : Fin m, (k + (i : ℕ) ∣ j * (k + (i0 : ℕ)) ↔ w i = true)))
    (hne : ∃ n, 1 ≤ n ∧ Occurs w n) : V ≤ N w := by
  obtain ⟨n0, hn0⟩ := hne
  refine le_csInf ⟨n0, hn0⟩ ?_
  rintro n ⟨hn1, k, hk1, hk⟩
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨j, hj⟩ := (hk i0).mpr hi
  have hpos : 0 < k + (i0 : ℕ) := by omega
  have hj0 : 0 < j := by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · rw [h0, Nat.mul_zero] at hj; omega
    · exact h0
  have hle : k + (i0 : ℕ) ≤ n := by
    rw [hj]; exact Nat.le_mul_of_pos_right _ hj0
  have hjle : j ≤ V / (k + (i0 : ℕ)) := by
    rw [Nat.le_div_iff_mul_le hpos, Nat.mul_comm, ← hj]; exact hlt.le
  have hn' : n = j * (k + (i0 : ℕ)) := by rw [hj, Nat.mul_comm]
  refine h k (by omega) j (by omega) ⟨hk1, by rw [← hn']; exact hlt, ?_⟩
  intro i
  rw [← hn']
  exact hk i

def T1 : List (ℕ × ℕ) := [(1, 2), (1, 1)]

theorem up1 : ∀ w : Fin 1 → Bool, ∃ p ∈ T1, (1 ≤ p.1 ∧ p.1 ≤ 1 ∧ 1 ≤ p.2 ∧
    ∀ i : Fin 1, (p.2 + (i : ℕ) ∣ p.1 ↔ w i = true)) := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem lo1 : ∀ k < 1, ∀ j < 1 / (k + 0) + 1, ¬ (1 ≤ k ∧ j * (k + 0) < 1 ∧
      ∀ i : Fin 1, (k + (i : ℕ) ∣ j * (k + 0) ↔ (![true] : Fin 1 → Bool) i = true)) := by
  decide +kernel

theorem max1 : maxN 1 = 1 := by
  apply le_antisymm
  · refine Finset.sup_le fun w _ => ?_
    obtain ⟨p, -, hp⟩ := up1 w
    exact upper w 1 p.1 p.2 hp
  · have h : 1 ≤ N (![true] : Fin 1 → Bool) :=
      lower _ (0 : Fin 1) (by decide) 1 lo1 ⟨1, by decide, 1, by decide⟩
    exact h.trans (Finset.le_sup (f := fun w : Fin 1 → Bool => N w) (Finset.mem_univ _))

def T2 : List (ℕ × ℕ) := [(1, 2), (3, 2), (1, 1), (2, 1)]

theorem up2 : ∀ w : Fin 2 → Bool, ∃ p ∈ T2, (1 ≤ p.1 ∧ p.1 ≤ 3 ∧ 1 ≤ p.2 ∧
    ∀ i : Fin 2, (p.2 + (i : ℕ) ∣ p.1 ↔ w i = true)) := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem lo2 : ∀ k < 3, ∀ j < 3 / (k + 1) + 1, ¬ (1 ≤ k ∧ j * (k + 1) < 3 ∧
      ∀ i : Fin 2, (k + (i : ℕ) ∣ j * (k + 1) ↔ (![false, true] : Fin 2 → Bool) i = true)) := by
  decide +kernel

theorem max2 : maxN 2 = 3 := by
  apply le_antisymm
  · refine Finset.sup_le fun w _ => ?_
    obtain ⟨p, -, hp⟩ := up2 w
    exact upper w 3 p.1 p.2 hp
  · have h : 3 ≤ N (![false, true] : Fin 2 → Bool) :=
      lower _ (1 : Fin 2) (by decide) 3 lo2 ⟨3, by decide, 2, by decide⟩
    exact h.trans (Finset.le_sup (f := fun w : Fin 2 → Bool => N w) (Finset.mem_univ _))

def T3 : List (ℕ × ℕ) := [(1, 2), (5, 3), (3, 2), (20, 3), (1, 1), (3, 1), (2, 1), (6, 1)]

theorem up3 : ∀ w : Fin 3 → Bool, ∃ p ∈ T3, (1 ≤ p.1 ∧ p.1 ≤ 20 ∧ 1 ≤ p.2 ∧
    ∀ i : Fin 3, (p.2 + (i : ℕ) ∣ p.1 ↔ w i = true)) := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem lo3 : ∀ k < 20, ∀ j < 20 / (k + 1) + 1, ¬ (1 ≤ k ∧ j * (k + 1) < 20 ∧
      ∀ i : Fin 3, (k + (i : ℕ) ∣ j * (k + 1) ↔ (![false, true, true] : Fin 3 → Bool) i = true)) := by
  decide +kernel

theorem max3 : maxN 3 = 20 := by
  apply le_antisymm
  · refine Finset.sup_le fun w _ => ?_
    obtain ⟨p, -, hp⟩ := up3 w
    exact upper w 20 p.1 p.2 hp
  · have h : 20 ≤ N (![false, true, true] : Fin 3 → Bool) :=
      lower _ (1 : Fin 3) (by decide) 20 lo3 ⟨20, by decide, 3, by decide⟩
    exact h.trans (Finset.le_sup (f := fun w : Fin 3 → Bool => N w) (Finset.mem_univ _))

def T4 : List (ℕ × ℕ) := [(1, 2), (5, 2), (5, 3), (42, 4), (3, 2), (15, 2), (20, 3), (168, 5), (1, 1), (6, 3), (3, 1), (20, 2), (2, 1), (4, 1), (6, 1), (12, 1)]

theorem up4 : ∀ w : Fin 4 → Bool, ∃ p ∈ T4, (1 ≤ p.1 ∧ p.1 ≤ 168 ∧ 1 ≤ p.2 ∧
    ∀ i : Fin 4, (p.2 + (i : ℕ) ∣ p.1 ↔ w i = true)) := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem lo4 : ∀ k < 168, ∀ j < 168 / (k + 1) + 1, ¬ (1 ≤ k ∧ j * (k + 1) < 168 ∧
      ∀ i : Fin 4, (k + (i : ℕ) ∣ j * (k + 1) ↔ (![false, true, true, true] : Fin 4 → Bool) i = true)) := by
  decide +kernel

theorem max4 : maxN 4 = 168 := by
  apply le_antisymm
  · refine Finset.sup_le fun w _ => ?_
    obtain ⟨p, -, hp⟩ := up4 w
    exact upper w 168 p.1 p.2 hp
  · have h : 168 ≤ N (![false, true, true, true] : Fin 4 → Bool) :=
      lower _ (1 : Fin 4) (by decide) 168 lo4 ⟨168, by decide, 5, by decide⟩
    exact h.trans (Finset.le_sup (f := fun w : Fin 4 → Bool => N w) (Finset.mem_univ _))

def T5 : List (ℕ × ℕ) := [(1, 2), (7, 3), (5, 2), (110, 7), (5, 3), (35, 3), (42, 4), (660, 8), (3, 2), (18, 5), (15, 2), (72, 5), (20, 3), (126, 5), (168, 5), (504, 5), (1, 1), (5, 1), (6, 3), (42, 3), (3, 1), (15, 1), (20, 2), (168, 4), (2, 1), (6, 2), (4, 1), (20, 1), (6, 1), (12, 2), (12, 1), (60, 1)]

theorem up5 : ∀ w : Fin 5 → Bool, ∃ p ∈ T5, (1 ≤ p.1 ∧ p.1 ≤ 660 ∧ 1 ≤ p.2 ∧
    ∀ i : Fin 5, (p.2 + (i : ℕ) ∣ p.1 ↔ w i = true)) := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem lo5 : ∀ k < 660, ∀ j < 660 / (k + 2) + 1, ¬ (1 ≤ k ∧ j * (k + 2) < 660 ∧
      ∀ i : Fin 5, (k + (i : ℕ) ∣ j * (k + 2) ↔ (![false, false, true, true, true] : Fin 5 → Bool) i = true)) := by
  decide +kernel

theorem max5 : maxN 5 = 660 := by
  apply le_antisymm
  · refine Finset.sup_le fun w _ => ?_
    obtain ⟨p, -, hp⟩ := up5 w
    exact upper w 660 p.1 p.2 hp
  · have h : 660 ≤ N (![false, false, true, true, true] : Fin 5 → Bool) :=
      lower _ (2 : Fin 5) (by decide) 660 lo5 ⟨660, by decide, 8, by decide⟩
    exact h.trans (Finset.le_sup (f := fun w : Fin 5 → Bool => N w) (Finset.mem_univ _))

def T6 : List (ℕ × ℕ) := [(1, 2), (7, 2), (7, 3), (110, 6), (5, 2), (35, 2), (110, 7), (660, 7), (5, 3), (18, 4), (35, 3), (396, 7), (42, 4), (126, 4), (660, 8), (1980, 7), (3, 2), (8, 3), (18, 5), (56, 3), (15, 2), (105, 2), (72, 5), (1320, 7), (20, 3), (40, 3), (126, 5), (280, 3), (168, 5), (360, 7), (504, 5), (3960, 7), (1, 1), (10, 5), (5, 1), (210, 10), (6, 3), (40, 5), (42, 3), (990, 6), (3, 1), (28, 2), (15, 1), (72, 4), (20, 2), (140, 2), (168, 4), (504, 4), (2, 1), (30, 5), (6, 2), (42, 2), (4, 1), (24, 3), (20, 1), (168, 3), (60, 4), (6, 1), (12, 2), (30, 1), (60, 3), (12, 1), (60, 2), (60, 1)]

theorem up6 : ∀ w : Fin 6 → Bool, ∃ p ∈ T6, (1 ≤ p.1 ∧ p.1 ≤ 3960 ∧ 1 ≤ p.2 ∧
    ∀ i : Fin 6, (p.2 + (i : ℕ) ∣ p.1 ↔ w i = true)) := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem lo6 : ∀ k < 3960, ∀ j < 3960 / (k + 1) + 1, ¬ (1 ≤ k ∧ j * (k + 1) < 3960 ∧
      ∀ i : Fin 6, (k + (i : ℕ) ∣ j * (k + 1) ↔ (![false, true, true, true, true, true] : Fin 6 → Bool) i = true)) := by
  decide +kernel

theorem max6 : maxN 6 = 3960 := by
  apply le_antisymm
  · refine Finset.sup_le fun w _ => ?_
    obtain ⟨p, -, hp⟩ := up6 w
    exact upper w 3960 p.1 p.2 hp
  · have h : 3960 ≤ N (![false, true, true, true, true, true] : Fin 6 → Bool) :=
      lower _ (1 : Fin 6) (by decide) 3960 lo6 ⟨3960, by decide, 7, by decide⟩
    exact h.trans (Finset.le_sup (f := fun w : Fin 6 → Bool => N w) (Finset.mem_univ _))

end OMA.W214

theorem OMA.solution : type_of% @OMA.S_mo_372973.main :=
  ⟨OMA.W214.max1, OMA.W214.max2, OMA.W214.max3, OMA.W214.max4, OMA.W214.max5, OMA.W214.max6⟩
