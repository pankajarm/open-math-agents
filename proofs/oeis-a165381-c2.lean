import OMAStatements.S_oeis_a165381_c2
import Mathlib

/-!
Proof of the corrected edition of A165381.

Plan. The cells of the slanted array are numbered in reading order, four per row, after one
extra row of four cells with colours 4, 5, 6, 7 that match nothing. Cell t is next to t + 1
(unless t ends a row) and to t + 3 (the cell below it, unless t starts a row). The cells are
added one at a time. What the next cells need to know of the cells before them is the state:
the colours of the last three cells, which of these three are joined by a chain of equal
neighbours, which colours are closed (used before and absent from the last three cells), and
for each of the three cells whether its left and upper neighbours share its colour.
(1) Part A proves, for any colouring of the cells, how connections, the prefix condition
(any two cells of one colour are joined, or both are joined to the last three cells) and the
neighbour rule change when one cell is added. (2) Part B turns this into a computable step on
states. (3) Part C relates arrays to colourings of the cells. (4) Part D counts: the number of
arrays is a number of walks in a table of 183 states, which is checked by evaluation, and
the third difference of the walk counts vanishes from length 8 on, for every state.
-/

namespace OMA.P_oeis_a165381_c2

open OMA.S_oeis_a165381_c2 Finset

/-! ### Part A: adding one cell -/

/-- Forward edges: `t` and `t + 1` in a row, `t` and `t + 3` in a column. -/
def E (t u : ℕ) : Prop := (u = t + 1 ∧ t % 4 ≠ 3) ∨ (u = t + 3 ∧ t % 4 ≠ 0)

/-- Neighbours of equal colour among the first `m` cells. -/
def R (m : ℕ) (y : ℕ → ℕ) (p q : ℕ) : Prop := p < m ∧ q < m ∧ (E p q ∨ E q p) ∧ y p = y q

/-- Joined by a chain of equal neighbours among the first `m` cells. -/
abbrev C (m : ℕ) (y : ℕ → ℕ) : ℕ → ℕ → Prop := Relation.ReflTransGen (R m y)

theorem R_symm {m : ℕ} {y : ℕ → ℕ} {p q : ℕ} (h : R m y p q) : R m y q p := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h2, h1, h3.symm, h4.symm⟩

theorem C_symm {m : ℕ} {y : ℕ → ℕ} {p q : ℕ} (h : C m y p q) : C m y q p := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (R_symm hbc) ih

theorem C_mono {m : ℕ} {y : ℕ → ℕ} {p q : ℕ} (h : C m y p q) : C (m + 1) y p q := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    obtain ⟨h1, h2, h3, h4⟩ := hbc
    exact Relation.ReflTransGen.tail ih ⟨by omega, by omega, h3, h4⟩

theorem C_col {m : ℕ} {y : ℕ → ℕ} {p q : ℕ} (h : C m y p q) : y p = y q := by
  induction h with
  | refl => rfl
  | tail _ hbc ih =>
    obtain ⟨_, _, _, h4⟩ := hbc
    exact ih.trans h4

/-- `u` is an earlier neighbour of the new cell `m` with its colour. -/
def NS (m : ℕ) (y : ℕ → ℕ) (u : ℕ) : Prop := u < m ∧ E u m ∧ y u = y m

theorem R_new {m : ℕ} {y : ℕ → ℕ} {b : ℕ} (hb : b < m) (h : R (m + 1) y b m) : NS m y b := by
  obtain ⟨_, _, he, hc⟩ := h
  refine ⟨hb, ?_, hc⟩
  rcases he with he | he
  · exact he
  · unfold E at he; omega

theorem NS_edge {m : ℕ} {y : ℕ → ℕ} {u : ℕ} (h : NS m y u) : R (m + 1) y u m := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by omega, by omega, Or.inl h2, h3⟩

theorem NS_win {m : ℕ} {y : ℕ → ℕ} {u : ℕ} (h : NS m y u) : u < m ∧ m ≤ u + 3 := by
  obtain ⟨h1, h2, _⟩ := h
  unfold E at h2
  omega

/-- Joined before, or joined through the new cell. -/
def J (m : ℕ) (y : ℕ → ℕ) (p w : ℕ) : Prop :=
  C m y p w ∨ ∃ u v, NS m y u ∧ NS m y v ∧ C m y p u ∧ C m y v w

theorem X0 {m : ℕ} {y : ℕ → ℕ} {p w : ℕ} (hp : p < m) (h : C (m + 1) y p w) :
    (w < m ∧ J m y p w) ∨ (w = m ∧ ∃ u, NS m y u ∧ C m y p u) := by
  induction h with
  | refl => exact Or.inl ⟨hp, Or.inl Relation.ReflTransGen.refl⟩
  | @tail b c _ hbc ih =>
    have hc : c < m + 1 := hbc.2.1
    rcases ih with ⟨hb, hJ⟩ | ⟨hbm, u, hu, hpu⟩
    · rcases Nat.lt_or_ge c m with hcm | hcm
      · have hR : R m y b c := by
          obtain ⟨_, _, h3, h4⟩ := hbc
          exact ⟨hb, hcm, h3, h4⟩
        refine Or.inl ⟨hcm, ?_⟩
        rcases hJ with hJ | ⟨u, v, hu, hv, h1, h2⟩
        · exact Or.inl (Relation.ReflTransGen.tail hJ hR)
        · exact Or.inr ⟨u, v, hu, hv, h1, Relation.ReflTransGen.tail h2 hR⟩
      · have hcm' : c = m := by omega
        rw [hcm'] at hbc
        have hN := R_new hb hbc
        refine Or.inr ⟨hcm', ?_⟩
        rcases hJ with hJ | ⟨u, v, hu, hv, h1, h2⟩
        · exact ⟨b, hN, hJ⟩
        · exact ⟨u, hu, h1⟩
    · rw [hbm] at hbc
      have hcm : c < m := by
        obtain ⟨_, _, he, _⟩ := hbc
        unfold E at he
        omega
      have hN : NS m y c := R_new hcm (R_symm hbc)
      exact Or.inl ⟨hcm, Or.inr ⟨u, c, hu, hN, hpu, Relation.ReflTransGen.refl⟩⟩

theorem X1 {m : ℕ} {y : ℕ → ℕ} {p w : ℕ} (h : J m y p w) : C (m + 1) y p w := by
  rcases h with h | ⟨u, v, hu, hv, h1, h2⟩
  · exact C_mono h
  · exact Relation.ReflTransGen.trans (Relation.ReflTransGen.tail (C_mono h1) (NS_edge hu))
      (Relation.ReflTransGen.head (R_symm (NS_edge hv)) (C_mono h2))

theorem X2 {m : ℕ} {y : ℕ → ℕ} {p u : ℕ} (hu : NS m y u) (h : C m y p u) : C (m + 1) y p m :=
  Relation.ReflTransGen.tail (C_mono h) (NS_edge hu)

/-- The new cell matches the cell before it in the row. -/
def e1 (m : ℕ) (y : ℕ → ℕ) : Prop := m % 4 ≠ 0 ∧ y (m - 1) = y m

/-- The new cell matches the cell above it. -/
def e3 (m : ℕ) (y : ℕ → ℕ) : Prop := m % 4 ≠ 3 ∧ y (m - 3) = y m

theorem NS_iff {m : ℕ} {y : ℕ → ℕ} {u : ℕ} (hm : 3 ≤ m) :
    NS m y u ↔ (u = m - 1 ∧ e1 m y) ∨ (u = m - 3 ∧ e3 m y) := by
  unfold NS E e1 e3
  constructor
  · rintro ⟨h1, h2 | h2, h3⟩
    · obtain ⟨h2, h4⟩ := h2
      have hu : u = m - 1 := by omega
      rw [hu] at h3
      exact Or.inl ⟨hu, by omega, h3⟩
    · obtain ⟨h2, h4⟩ := h2
      have hu : u = m - 3 := by omega
      rw [hu] at h3
      exact Or.inr ⟨hu, by omega, h3⟩
  · rintro (⟨hu, h1, h2⟩ | ⟨hu, h1, h2⟩)
    · rw [hu]; exact ⟨by omega, Or.inl ⟨by omega, by omega⟩, h2⟩
    · rw [hu]; exact ⟨by omega, Or.inr ⟨by omega, by omega⟩, h2⟩

theorem Cnew {m : ℕ} {y : ℕ → ℕ} {p : ℕ} (hm : 3 ≤ m) (hp : p < m) :
    C (m + 1) y p m ↔ (e1 m y ∧ C m y p (m - 1)) ∨ (e3 m y ∧ C m y p (m - 3)) := by
  constructor
  · intro h
    rcases X0 hp h with ⟨h1, _⟩ | ⟨_, u, hu, hpu⟩
    · omega
    · rcases (NS_iff hm).mp hu with ⟨rfl, he⟩ | ⟨rfl, he⟩
      · exact Or.inl ⟨he, hpu⟩
      · exact Or.inr ⟨he, hpu⟩
  · rintro (⟨he, h⟩ | ⟨he, h⟩)
    · exact X2 ((NS_iff hm).mpr (Or.inl ⟨rfl, he⟩)) h
    · exact X2 ((NS_iff hm).mpr (Or.inr ⟨rfl, he⟩)) h

theorem Cold {m : ℕ} {y : ℕ → ℕ} {p w : ℕ} (hp : p < m) (hw : w < m) :
    C (m + 1) y p w ↔ J m y p w := by
  constructor
  · intro h
    rcases X0 hp h with ⟨_, h1⟩ | ⟨h1, _⟩
    · exact h1
    · omega
  · exact X1

theorem new_k01 {m : ℕ} {y : ℕ → ℕ} (hm : 3 ≤ m) :
    C (m + 1) y (m - 2) (m - 1) ↔
      C m y (m - 2) (m - 1) ∨ (e1 m y ∧ e3 m y ∧ C m y (m - 3) (m - 2)) := by
  rw [Cold (by omega) (by omega)]
  constructor
  · rintro (h | ⟨u, v, hu, hv, h1, h2⟩)
    · exact Or.inl h
    · rcases (NS_iff hm).mp hu with ⟨rfl, he⟩ | ⟨rfl, he⟩
      · exact Or.inl h1
      · rcases (NS_iff hm).mp hv with ⟨rfl, he'⟩ | ⟨rfl, he'⟩
        · exact Or.inr ⟨he', he, C_symm h1⟩
        · exact Or.inl (Relation.ReflTransGen.trans h1 h2)
  · rintro (h | ⟨h1, h3, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨m - 3, m - 1, (NS_iff hm).mpr (Or.inr ⟨rfl, h3⟩),
        (NS_iff hm).mpr (Or.inl ⟨rfl, h1⟩), C_symm h, Relation.ReflTransGen.refl⟩

theorem new_k02 {m : ℕ} {y : ℕ → ℕ} (hm : 3 ≤ m) :
    C (m + 1) y (m - 2) m ↔
      (e1 m y ∧ C m y (m - 2) (m - 1)) ∨ (e3 m y ∧ C m y (m - 3) (m - 2)) := by
  rw [Cnew hm (by omega)]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, C_symm h2⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, C_symm h2⟩

theorem new_k12 {m : ℕ} {y : ℕ → ℕ} (hm : 3 ≤ m) :
    C (m + 1) y (m - 1) m ↔ e1 m y ∨ (e3 m y ∧ C m y (m - 3) (m - 1)) := by
  rw [Cnew hm (by omega)]
  constructor
  · rintro (⟨h1, _⟩ | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, C_symm h2⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl ⟨h, Relation.ReflTransGen.refl⟩
    · exact Or.inr ⟨h1, C_symm h2⟩

/-- Joined to one of the last three cells. -/
def T (m : ℕ) (y : ℕ → ℕ) (p : ℕ) : Prop := ∃ t, t < m ∧ m ≤ t + 3 ∧ C m y p t

/-- The prefix condition: two cells of one colour are joined, or both reach the last three. -/
def P (m : ℕ) (y : ℕ → ℕ) : Prop :=
  ∀ p q, p < m → q < m → y p = y q → C m y p q ∨ (T m y p ∧ T m y q)

/-- The colour `d` is closed: used, and absent from the last three cells. -/
def Z (m : ℕ) (y : ℕ → ℕ) (d : ℕ) : Prop :=
  (∃ t, t < m ∧ y t = d) ∧ y (m - 3) ≠ d ∧ y (m - 2) ≠ d ∧ y (m - 1) ≠ d

/-- The oldest of the last three cells is still joined to the others or to the new cell. -/
def L (m : ℕ) (y : ℕ → ℕ) : Prop :=
  C m y (m - 3) (m - 2) ∨ C m y (m - 3) (m - 1) ∨ e3 m y

theorem T_old {m : ℕ} {y : ℕ → ℕ} {p : ℕ} (hp : p < m) (h : T (m + 1) y p) : T m y p := by
  obtain ⟨t, ht, ht3, h⟩ := h
  rcases X0 hp h with ⟨hw, hJ | ⟨u, v, hu, _, h1, _⟩⟩ | ⟨_, u, hu, h1⟩
  · exact ⟨t, hw, by omega, hJ⟩
  · exact ⟨u, (NS_win hu).1, (NS_win hu).2, h1⟩
  · exact ⟨u, (NS_win hu).1, (NS_win hu).2, h1⟩

theorem T_L {m : ℕ} {y : ℕ → ℕ} (hm : 3 ≤ m) (h : T (m + 1) y (m - 3)) : L m y := by
  obtain ⟨t, ht, ht3, h⟩ := h
  rcases Nat.lt_or_ge t m with htm | htm
  · rcases (Cold (by omega) htm).mp h with hJ | ⟨u, v, hu, _, h1, _⟩
    · have ht' : t = m - 2 ∨ t = m - 1 := by omega
      rcases ht' with rfl | rfl
      · exact Or.inl hJ
      · exact Or.inr (Or.inl hJ)
    · rcases (NS_iff hm).mp hu with ⟨rfl, _⟩ | ⟨_, he⟩
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr he)
  · have ht' : t = m := by omega
    rw [ht'] at h
    rcases (Cnew hm (by omega)).mp h with ⟨_, h1⟩ | ⟨he, _⟩
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr he)

theorem L_T {m : ℕ} {y : ℕ → ℕ} (hm : 3 ≤ m) (h : L m y) : T (m + 1) y (m - 3) := by
  rcases h with h | h | h
  · exact ⟨m - 2, by omega, by omega, C_mono h⟩
  · exact ⟨m - 1, by omega, by omega, C_mono h⟩
  · exact ⟨m, by omega, by omega,
      X2 ((NS_iff hm).mpr (Or.inr ⟨rfl, h⟩)) Relation.ReflTransGen.refl⟩

theorem T_up {m : ℕ} {y : ℕ → ℕ} {p : ℕ} (hm : 3 ≤ m) (h : T m y p)
    (hL : L m y ∨ y p ≠ y (m - 3)) : T (m + 1) y p := by
  obtain ⟨s, hs, hs3, h⟩ := h
  by_cases hs' : s = m - 3
  · rcases hL with hL | hL
    · obtain ⟨t, ht, ht3, h'⟩ := L_T hm hL
      rw [hs'] at h
      exact ⟨t, ht, ht3, Relation.ReflTransGen.trans (C_mono h) h'⟩
    · rw [hs'] at h
      exact absurd (C_col h) hL
  · exact ⟨s, by omega, by omega, C_mono h⟩

theorem T_of_P {m : ℕ} {y : ℕ → ℕ} {p t : ℕ} (hP : P m y) (hp : p < m) (ht : t < m)
    (ht3 : m ≤ t + 3) (hc : y p = y t) : T m y p := by
  rcases hP p t hp ht hc with h | ⟨h, _⟩
  · exact ⟨t, ht, ht3, h⟩
  · exact h

theorem P_step {m : ℕ} {y : ℕ → ℕ} (hm : 3 ≤ m) :
    P (m + 1) y ↔ P m y ∧ ¬ Z m y (y m) ∧
      (L m y ∨ (y (m - 3) ≠ y (m - 2) ∧ y (m - 3) ≠ y (m - 1) ∧ y (m - 3) ≠ y m)) := by
  constructor
  · intro H
    refine ⟨?_, ?_, ?_⟩
    · intro p q hp hq hc
      rcases H p q (by omega) (by omega) hc with h | ⟨h1, h2⟩
      · rcases (Cold hp hq).mp h with hJ | ⟨u, v, hu, hv, h1, h2⟩
        · exact Or.inl hJ
        · exact Or.inr ⟨⟨u, (NS_win hu).1, (NS_win hu).2, h1⟩,
            ⟨v, (NS_win hv).1, (NS_win hv).2, C_symm h2⟩⟩
      · exact Or.inr ⟨T_old hp h1, T_old hq h2⟩
    · rintro ⟨⟨t, ht, hty⟩, n0, n1, n2⟩
      have hT : T m y t := by
        rcases H t m (by omega) (by omega) hty with h | ⟨h, _⟩
        · rcases (Cnew hm ht).mp h with ⟨he, h1⟩ | ⟨he, h1⟩
          · exact ⟨m - 1, by omega, by omega, h1⟩
          · exact ⟨m - 3, by omega, by omega, h1⟩
        · exact T_old ht h
      obtain ⟨s, hs, hs3, h⟩ := hT
      have hys : y s = y m := (C_col h).symm.trans hty
      have hs' : s = m - 3 ∨ s = m - 2 ∨ s = m - 1 := by omega
      rcases hs' with rfl | rfl | rfl
      · exact n0 hys
      · exact n1 hys
      · exact n2 hys
    · by_cases hL : L m y
      · exact Or.inl hL
      · refine Or.inr ⟨?_, ?_, ?_⟩
        · intro hc
          rcases H (m - 3) (m - 2) (by omega) (by omega) hc with h | ⟨h, _⟩
          · exact hL (T_L hm ⟨m - 2, by omega, by omega, h⟩)
          · exact hL (T_L hm h)
        · intro hc
          rcases H (m - 3) (m - 1) (by omega) (by omega) hc with h | ⟨h, _⟩
          · exact hL (T_L hm ⟨m - 1, by omega, by omega, h⟩)
          · exact hL (T_L hm h)
        · intro hc
          rcases H (m - 3) m (by omega) (by omega) hc with h | ⟨h, _⟩
          · exact hL (T_L hm ⟨m, by omega, by omega, h⟩)
          · exact hL (T_L hm h)
  · rintro ⟨hP, hZ, hOK⟩
    have Tm : T (m + 1) y m := ⟨m, by omega, by omega, Relation.ReflTransGen.refl⟩
    have key : ∀ p, p < m → y p = y m → T (m + 1) y p := by
      intro p hp hc
      have hw : y (m - 3) = y m ∨ y (m - 2) = y m ∨ y (m - 1) = y m := by
        by_contra hcon
        push Not at hcon
        exact hZ ⟨⟨p, hp, hc⟩, hcon.1, hcon.2.1, hcon.2.2⟩
      have hT : T m y p := by
        rcases hw with hw | hw | hw
        · exact T_of_P hP hp (by omega) (by omega) (hc.trans hw.symm)
        · exact T_of_P hP hp (by omega) (by omega) (hc.trans hw.symm)
        · exact T_of_P hP hp (by omega) (by omega) (hc.trans hw.symm)
      refine T_up hm hT ?_
      rcases hOK with hL | ⟨_, _, h3⟩
      · exact Or.inl hL
      · exact Or.inr fun h => h3 (h.symm.trans hc)
    intro p q hp hq hc
    rcases Nat.lt_or_ge p m with hpm | hpm
    · rcases Nat.lt_or_ge q m with hqm | hqm
      · rcases hP p q hpm hqm hc with h | ⟨h1, h2⟩
        · exact Or.inl (C_mono h)
        · by_cases hL : L m y
          · exact Or.inr ⟨T_up hm h1 (Or.inl hL), T_up hm h2 (Or.inl hL)⟩
          · have hd : y (m - 3) ≠ y (m - 2) ∧ y (m - 3) ≠ y (m - 1) ∧ y (m - 3) ≠ y m := by
              rcases hOK with h | h
              · exact absurd h hL
              · exact h
            by_cases hp3 : y p = y (m - 3)
            · have aux : ∀ r, r < m → y r = y (m - 3) → T m y r → C m y r (m - 3) := by
                intro r _ hr ⟨s, hs, hs3, h⟩
                have hys : y s = y (m - 3) := (C_col h).symm.trans hr
                have hs' : s = m - 3 ∨ s = m - 2 ∨ s = m - 1 := by omega
                rcases hs' with rfl | rfl | rfl
                · exact h
                · exact absurd hys.symm hd.1
                · exact absurd hys.symm hd.2.1
              exact Or.inl (C_mono (Relation.ReflTransGen.trans (aux p hpm hp3 h1)
                (C_symm (aux q hqm (hc.symm.trans hp3) h2))))
            · exact Or.inr ⟨T_up hm h1 (Or.inr hp3),
                T_up hm h2 (Or.inr fun h => hp3 (hc.trans h))⟩
      · have hq' : q = m := by omega
        rw [hq'] at hc ⊢
        exact Or.inr ⟨key p hpm hc, Tm⟩
    · have hp' : p = m := by omega
      rw [hp'] at hc ⊢
      rcases Nat.lt_or_ge q m with hqm | hqm
      · exact Or.inr ⟨Tm, key q hqm hc.symm⟩
      · have hq' : q = m := by omega
        rw [hq']
        exact Or.inl Relation.ReflTransGen.refl

theorem Z_step {m : ℕ} {y : ℕ → ℕ} (hm : 3 ≤ m) (d : ℕ) :
    Z (m + 1) y d ↔ (Z m y d ∨ d = y (m - 3) ∨ d = y (m - 2) ∨ d = y (m - 1)) ∧
      d ≠ y (m - 2) ∧ d ≠ y (m - 1) ∧ d ≠ y m := by
  unfold Z
  rw [show m + 1 - 3 = m - 2 by omega, show m + 1 - 2 = m - 1 by omega,
    show m + 1 - 1 = m by omega]
  constructor
  · rintro ⟨⟨t, ht, hty⟩, n1, n2, n3⟩
    refine ⟨?_, fun h => n1 h.symm, fun h => n2 h.symm, fun h => n3 h.symm⟩
    have htm : t < m := by
      rcases Nat.lt_or_ge t m with h | h
      · exact h
      · have : t = m := by omega
        rw [this] at hty
        exact absurd hty n3
    by_cases h0 : d = y (m - 3)
    · exact Or.inr (Or.inl h0)
    · exact Or.inl ⟨⟨t, htm, hty⟩, fun h => h0 h.symm, n1, n2⟩
  · rintro ⟨h, n1, n2, n3⟩
    refine ⟨?_, fun h => n1 h.symm, fun h => n2 h.symm, fun h => n3 h.symm⟩
    rcases h with ⟨⟨t, ht, hty⟩, _⟩ | h | h | h
    · exact ⟨t, by omega, hty⟩
    · exact ⟨m - 3, by omega, h.symm⟩
    · exact ⟨m - 2, by omega, h.symm⟩
    · exact ⟨m - 1, by omega, h.symm⟩

/-- The cell `t` has a left and an upper neighbour, both of its colour. -/
def g (y : ℕ → ℕ) (t : ℕ) : Prop :=
  t % 4 ≠ 0 ∧ t % 4 ≠ 3 ∧ 3 ≤ t ∧ y (t - 1) = y t ∧ y (t - 3) = y t

/-- Among the first `m` cells, `t` has four neighbours of its colour. -/
def Bad (m : ℕ) (y : ℕ → ℕ) (t : ℕ) : Prop :=
  g y t ∧ t + 3 < m ∧ y (t + 1) = y t ∧ y (t + 3) = y t

/-- The neighbour rule among the first `m` cells. -/
def D (m : ℕ) (y : ℕ → ℕ) : Prop := ∀ t, ¬ Bad m y t

theorem D_step {m : ℕ} {y : ℕ → ℕ} (hm : 3 ≤ m) :
    D (m + 1) y ↔ D m y ∧ ¬ (g y (m - 3) ∧ y (m - 2) = y (m - 3) ∧ y m = y (m - 3)) := by
  constructor
  · intro H
    refine ⟨fun t ⟨h1, h2, h3, h4⟩ => H t ⟨h1, by omega, h3, h4⟩, ?_⟩
    rintro ⟨h1, h2, h3⟩
    refine H (m - 3) ⟨h1, by omega, ?_, ?_⟩
    · rw [show m - 3 + 1 = m - 2 by omega]; exact h2
    · rw [show m - 3 + 3 = m by omega]; exact h3
  · rintro ⟨H, H'⟩ t ⟨h1, h2, h3, h4⟩
    rcases Nat.lt_or_ge (t + 3) m with h | h
    · exact H t ⟨h1, h, h3, h4⟩
    · have ht : t = m - 3 := by omega
      rw [ht] at h1 h3 h4
      rw [show m - 3 + 1 = m - 2 by omega] at h3
      rw [show m - 3 + 3 = m by omega] at h4
      exact H' ⟨h1, h3, h4⟩

theorem g_new {m : ℕ} {y : ℕ → ℕ} (hm : 3 ≤ m) :
    g y m ↔ m % 4 ≠ 0 ∧ m % 4 ≠ 3 ∧ y (m - 1) = y m ∧ y (m - 3) = y m := by
  unfold g
  constructor
  · rintro ⟨h1, h2, _, h4, h5⟩; exact ⟨h1, h2, h4, h5⟩
  · rintro ⟨h1, h2, h4, h5⟩; exact ⟨h1, h2, hm, h4, h5⟩

/-! ### Part B: the step on states -/

/-- Colours of the last three cells, their connections, closed colours, neighbour flags. -/
abbrev State := (ℕ × ℕ × ℕ) × (Bool × Bool × Bool) × (Bool × Bool × Bool × Bool) ×
  (Bool × Bool × Bool)

instance instDecEqB3 : DecidableEq (Bool × Bool × Bool) := inferInstance

instance instDecEqB7 : DecidableEq ((Bool × Bool × Bool × Bool) × (Bool × Bool × Bool)) :=
  inferInstance

instance instDecEqState : DecidableEq State := inferInstance

/-- The truth value of a proposition. -/
noncomputable def B (p : Prop) : Bool := @decide p (Classical.propDecidable p)

theorem B_iff (p : Prop) : B p = true ↔ p := by
  unfold B
  exact @decide_eq_true_iff p (Classical.propDecidable p)

/-- The state of the first `m` cells. -/
noncomputable def st (m : ℕ) (y : ℕ → ℕ) : State :=
  ((y (m - 3), y (m - 2), y (m - 1)),
   (B (C m y (m - 3) (m - 2)), B (C m y (m - 3) (m - 1)), B (C m y (m - 2) (m - 1))),
   (B (Z m y 0), B (Z m y 1), B (Z m y 2), B (Z m y 3)),
   (B (g y (m - 3)), B (g y (m - 2)), B (g y (m - 1))))

/-- Is the colour `c` closed in the state. -/
def zB : State → ℕ → Bool
  | (_, _, (z0, z1, z2, z3), _), c =>
    if c = 0 then z0 else if c = 1 then z1 else if c = 2 then z2 else if c = 3 then z3 else false

/-- Closed flag of the colour `d` after a cell of colour `c`. -/
def zn (z : Bool) (d w0 w1 w2 c : ℕ) : Bool :=
  (z || (decide (d = w0) || (decide (d = w1) || decide (d = w2)))) &&
    (decide (d ≠ w1) && (decide (d ≠ w2) && decide (d ≠ c)))

/-- May a cell of colour `c` be added at position `j` of a row. -/
def okB (j : ℕ) : State → ℕ → Bool
  | ((w0, w1, w2), (k01, k02, _), (z0, z1, z2, z3), (g0, _, _)), c =>
    !(zB ((w0, w1, w2), (k01, k02, false), (z0, z1, z2, z3), (g0, false, false)) c) &&
    ((k01 || (k02 || (decide (j ≠ 3) && decide (w0 = c)))) ||
      (decide (w0 ≠ w1) && (decide (w0 ≠ w2) && decide (w0 ≠ c)))) &&
    !(g0 && (decide (w1 = w0) && decide (c = w0)))

/-- The state after a cell of colour `c` at position `j` of a row. -/
def nx (j : ℕ) : State → ℕ → State
  | ((w0, w1, w2), (k01, k02, k12), (z0, z1, z2, z3), (_, g1, g2)), c =>
    ((w1, w2, c),
     (k12 || ((decide (j ≠ 0) && decide (w2 = c)) && ((decide (j ≠ 3) && decide (w0 = c)) && k01)),
      ((decide (j ≠ 0) && decide (w2 = c)) && k12) || ((decide (j ≠ 3) && decide (w0 = c)) && k01),
      (decide (j ≠ 0) && decide (w2 = c)) || ((decide (j ≠ 3) && decide (w0 = c)) && k02)),
     (zn z0 0 w0 w1 w2 c, zn z1 1 w0 w1 w2 c, zn z2 2 w0 w1 w2 c, zn z3 3 w0 w1 w2 c),
     (g1, g2, decide (j ≠ 0) && (decide (j ≠ 3) && (decide (w2 = c) && decide (w0 = c)))))

theorem zn_st {m : ℕ} {y : ℕ → ℕ} (hm : 3 ≤ m) (d : ℕ) :
    B (Z (m + 1) y d) = zn (B (Z m y d)) d (y (m - 3)) (y (m - 2)) (y (m - 1)) (y m) := by
  rw [Bool.eq_iff_iff]
  unfold zn
  simp only [B_iff, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  exact Z_step hm d

theorem st_step {m : ℕ} {y : ℕ → ℕ} (hm : 3 ≤ m) :
    st (m + 1) y = nx (m % 4) (st m y) (y m) := by
  unfold st nx
  rw [show m + 1 - 3 = m - 2 by omega, show m + 1 - 2 = m - 1 by omega,
    show m + 1 - 1 = m by omega]
  simp only [Prod.mk.injEq, true_and]
  have h01 := new_k01 (y := y) hm
  have h02 := new_k02 (y := y) hm
  have h12 := new_k12 (y := y) hm
  have hg := g_new (y := y) hm
  unfold e1 e3 at h01 h02 h12
  refine ⟨⟨?_, ?_, ?_⟩, ⟨zn_st hm 0, zn_st hm 1, zn_st hm 2, zn_st hm 3⟩, ?_⟩
  · rw [Bool.eq_iff_iff]
    simp only [B_iff, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact h01
  · rw [Bool.eq_iff_iff]
    simp only [B_iff, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact h02
  · rw [Bool.eq_iff_iff]
    simp only [B_iff, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact h12
  · rw [Bool.eq_iff_iff]
    simp only [B_iff, Bool.and_eq_true, decide_eq_true_eq]
    exact hg

theorem zB_st {m : ℕ} {y : ℕ → ℕ} {c : ℕ} (hc : c < 4) :
    zB ((y (m - 3), y (m - 2), y (m - 1)),
      (B (C m y (m - 3) (m - 2)), B (C m y (m - 3) (m - 1)), false),
      (B (Z m y 0), B (Z m y 1), B (Z m y 2), B (Z m y 3)),
      (B (g y (m - 3)), false, false)) c = B (Z m y c) := by
  interval_cases c <;> rfl

/-- The prefix condition and the neighbour rule together. -/
def PD (m : ℕ) (y : ℕ → ℕ) : Prop := P m y ∧ D m y

theorem PD_step {m : ℕ} {y : ℕ → ℕ} (hm : 3 ≤ m) (hc : y m < 4) :
    PD (m + 1) y ↔ PD m y ∧ okB (m % 4) (st m y) (y m) = true := by
  unfold PD okB st
  rw [P_step hm, D_step hm]
  simp only [zB_st hc, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    B_iff]
  have hz : B (Z m y (y m)) = false ↔ ¬ Z m y (y m) := by
    rw [← Bool.not_eq_true, B_iff]
  have hgg : (B (g y (m - 3)) && (decide (y (m - 2) = y (m - 3)) && decide (y m = y (m - 3)))) =
      false ↔ ¬ (g y (m - 3) ∧ y (m - 2) = y (m - 3) ∧ y m = y (m - 3)) := by
    rw [← Bool.not_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      decide_eq_true_eq, B_iff]
  rw [hz, hgg]
  unfold L e3
  constructor
  · rintro ⟨⟨hP, hZ, hL⟩, hD, hG⟩
    exact ⟨⟨hP, hD⟩, ⟨hZ, hL⟩, hG⟩
  · rintro ⟨⟨hP, hD⟩, ⟨hZ, hL⟩, hG⟩
    exact ⟨⟨hP, hZ, hL⟩, hD, hG⟩

/-! ### Part C: arrays as colourings of the cells -/

/-- The colouring of the cells given by an array: a first row of colours 4, 5, 6, 7 that match
nothing, then the rows of the array. -/
def yy {n : ℕ} (x : Fin n → Fin 4 → Fin 4) (t : ℕ) : ℕ :=
  if h : 4 ≤ t ∧ t < 4 * n + 4 then
    ((x ⟨t / 4 - 1, by omega⟩ ⟨t % 4, Nat.mod_lt _ (by norm_num)⟩ : Fin 4) : ℕ)
  else 4 + t % 4

/-- The number of a cell. -/
def φ {n : ℕ} (p : Fin n × Fin 4) : ℕ := 4 * ((p.1 : ℕ) + 1) + (p.2 : ℕ)

theorem yy_cell {n : ℕ} (x : Fin n → Fin 4 → Fin 4) (i : Fin n) (j : Fin 4) :
    yy x (4 * ((i : ℕ) + 1) + (j : ℕ)) = (x i j : ℕ) := by
  have hi := i.2
  have hj := j.2
  unfold yy
  rw [dif_pos ⟨by omega, by omega⟩]
  have a : (4 * ((i : ℕ) + 1) + (j : ℕ)) / 4 - 1 = i := by omega
  have b : (4 * ((i : ℕ) + 1) + (j : ℕ)) % 4 = j := by omega
  simp only [a, b, Fin.eta]

theorem yy_φ {n : ℕ} (x : Fin n → Fin 4 → Fin 4) (p : Fin n × Fin 4) :
    yy x (φ p) = (x p.1 p.2 : ℕ) := yy_cell x p.1 p.2

theorem yy_ge {n : ℕ} (x : Fin n → Fin 4 → Fin 4) {t : ℕ} (ht : t < 4) : yy x t = 4 + t % 4 := by
  unfold yy
  rw [dif_neg (by omega)]

theorem φ_lt {n : ℕ} (p : Fin n × Fin 4) : 4 ≤ φ p ∧ φ p < 4 * n + 4 := by
  have hi := p.1.2
  have hj := p.2.2
  unfold φ
  omega

theorem φ_inj {n : ℕ} {p q : Fin n × Fin 4} (h : φ p = φ q) : p = q := by
  have hj := p.2.2
  have hj' := q.2.2
  unfold φ at h
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem cell_of {n : ℕ} {c : ℕ} (h1 : 4 ≤ c) (h2 : c < 4 * n + 4) :
    ∃ q : Fin n × Fin 4, φ q = c := by
  refine ⟨(⟨c / 4 - 1, by omega⟩, ⟨c % 4, Nat.mod_lt _ (by norm_num)⟩), ?_⟩
  show 4 * (c / 4 - 1 + 1) + c % 4 = c
  omega

theorem yy_lt {n : ℕ} (x : Fin n → Fin 4 → Fin 4) {t : ℕ} (h1 : 4 ≤ t) (h2 : t < 4 * n + 4) :
    yy x t < 4 := by
  obtain ⟨q, rfl⟩ := cell_of h1 h2
  rw [yy_φ]
  exact (x q.1 q.2).2

theorem adj_iff {n : ℕ} (p q : Fin n × Fin 4) : adj p q ↔ (E (φ p) (φ q) ∨ E (φ q) (φ p)) := by
  have hj := p.2.2
  have hj' := q.2.2
  unfold adj E φ
  rw [Fin.ext_iff]
  constructor <;> intro h <;> omega

theorem same_iff {n : ℕ} (x : Fin n → Fin 4 → Fin 4) (p q : Fin n × Fin 4) :
    same x p q ↔ R (4 * n + 4) (yy x) (φ p) (φ q) := by
  unfold same R
  rw [adj_iff, yy_φ, yy_φ, Fin.ext_iff]
  have h1 := φ_lt p
  have h2 := φ_lt q
  constructor
  · rintro ⟨h, h'⟩; exact ⟨h1.2, h2.2, h, h'⟩
  · rintro ⟨_, _, h, h'⟩; exact ⟨h, h'⟩

theorem C_of_chain {n : ℕ} (x : Fin n → Fin 4 → Fin 4) {p q : Fin n × Fin 4}
    (h : Relation.ReflTransGen (same x) p q) : C (4 * n + 4) (yy x) (φ p) (φ q) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.tail ih ((same_iff x _ _).mp hbc)

theorem chain_of_C {n : ℕ} (x : Fin n → Fin 4 → Fin 4) {p : Fin n × Fin 4} {w : ℕ}
    (h : C (4 * n + 4) (yy x) (φ p) w) :
    ∃ q, w = φ q ∧ Relation.ReflTransGen (same x) p q := by
  induction h with
  | refl => exact ⟨p, rfl, Relation.ReflTransGen.refl⟩
  | @tail b c _ hbc ih =>
    obtain ⟨q, rfl, hq⟩ := ih
    have hc4 : 4 ≤ c := by
      by_contra hcon
      obtain ⟨_, _, _, hcol⟩ := hbc
      have h1 := yy_lt x (φ_lt q).1 (φ_lt q).2
      rw [yy_ge x (t := c) (by omega)] at hcol
      omega
    obtain ⟨q', rfl⟩ := cell_of hc4 hbc.2.1
    exact ⟨q', rfl, Relation.ReflTransGen.tail hq ((same_iff x _ _).mpr hbc)⟩

/-- All cells of one colour are joined. -/
def Conn (m : ℕ) (y : ℕ → ℕ) : Prop := ∀ p q, p < m → q < m → y p = y q → C m y p q

theorem connected_iff {n : ℕ} (x : Fin n → Fin 4 → Fin 4) :
    connected x ↔ Conn (4 * n + 4) (yy x) := by
  constructor
  · intro H p q hp hq hc
    rcases Nat.lt_or_ge p 4 with hp4 | hp4
    · rcases Nat.lt_or_ge q 4 with hq4 | hq4
      · rw [yy_ge x hp4, yy_ge x hq4] at hc
        have : p = q := by omega
        rw [this]
      · have := yy_lt x hq4 hq
        rw [yy_ge x hp4] at hc
        omega
    · rcases Nat.lt_or_ge q 4 with hq4 | hq4
      · have := yy_lt x hp4 hp
        rw [yy_ge x hq4] at hc
        omega
      · obtain ⟨p', rfl⟩ := cell_of hp4 hp
        obtain ⟨q', rfl⟩ := cell_of hq4 hq
        rw [yy_φ, yy_φ] at hc
        exact C_of_chain x (H p' q' (Fin.ext hc))
  · intro H p q hc
    have h := H (φ p) (φ q) (φ_lt p).2 (φ_lt q).2 (by rw [yy_φ, yy_φ, hc])
    obtain ⟨q', hq', h'⟩ := chain_of_C x h
    rw [φ_inj hq']
    exact h'

/-- Equal colours among the last three cells are joined. -/
def finW (m : ℕ) (y : ℕ → ℕ) : Prop :=
  (y (m - 3) = y (m - 2) → C m y (m - 3) (m - 2)) ∧
  (y (m - 3) = y (m - 1) → C m y (m - 3) (m - 1)) ∧
  (y (m - 2) = y (m - 1) → C m y (m - 2) (m - 1))

theorem Conn_iff {m : ℕ} {y : ℕ → ℕ} (hm : 3 ≤ m) : Conn m y ↔ P m y ∧ finW m y := by
  constructor
  · intro H
    exact ⟨fun p q hp hq hc => Or.inl (H p q hp hq hc),
      fun h => H _ _ (by omega) (by omega) h, fun h => H _ _ (by omega) (by omega) h,
      fun h => H _ _ (by omega) (by omega) h⟩
  · rintro ⟨hP, h01, h02, h12⟩ p q hp hq hc
    rcases hP p q hp hq hc with h | ⟨⟨s, hs, hs3, h1⟩, ⟨s', hs', hs3', h2⟩⟩
    · exact h
    · have hcol : y s = y s' := ((C_col h1).symm.trans hc).trans (C_col h2)
      have key : C m y s s' := by
        have c1 : s = m - 3 ∨ s = m - 2 ∨ s = m - 1 := by omega
        have c2 : s' = m - 3 ∨ s' = m - 2 ∨ s' = m - 1 := by omega
        rcases c1 with e | e | e <;> rcases c2 with e' | e' | e' <;> rw [e, e'] at hcol ⊢
        · exact h01 hcol
        · exact h02 hcol
        · exact C_symm (h01 hcol.symm)
        · exact h12 hcol
        · exact C_symm (h02 hcol.symm)
        · exact C_symm (h12 hcol.symm)
      exact Relation.ReflTransGen.trans h1 (Relation.ReflTransGen.trans key (C_symm h2))

theorem card4 (t : ℕ) (ht : 4 ≤ t) : ({t - 1, t + 1, t - 3, t + 3} : Finset ℕ).card = 4 := by
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton]
  · simp only [Finset.mem_singleton]; omega
  · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  · simp only [Finset.mem_insert, Finset.mem_singleton]; omega

theorem few_ge {n : ℕ} (x : Fin n → Fin 4 → Fin 4) (p : Fin n × Fin 4)
    (F : Finset (Fin n × Fin 4)) (hF : ∀ q, q ∈ F ↔ same x p q)
    (hbad : Bad (4 * n + 4) (yy x) (φ p)) : 4 ≤ F.card := by
  obtain ⟨⟨h0, h3, ht3, hl, hu⟩, htM, hr, hd⟩ := hbad
  have hp := φ_lt p
  have hp3 := yy_lt x hp.1 hp.2
  have hu4 : 4 ≤ φ p - 3 := by
    by_contra hcon
    rw [yy_ge x (by omega)] at hu
    omega
  have mem : ∀ u, 4 ≤ u → u < 4 * n + 4 → (E (φ p) u ∨ E u (φ p)) → yy x u = yy x (φ p) →
      u ∈ F.image φ := by
    intro u h1 h2 he hc
    obtain ⟨q, rfl⟩ := cell_of h1 h2
    exact Finset.mem_image.mpr ⟨q, (hF q).mpr ((same_iff x p q).mpr ⟨hp.2, h2, he, hc.symm⟩), rfl⟩
  have hsub : ({φ p - 1, φ p + 1, φ p - 3, φ p + 3} : Finset ℕ) ⊆ F.image φ := by
    intro u hu'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu'
    rcases hu' with rfl | rfl | rfl | rfl
    · exact mem _ (by omega) (by omega) (by unfold E; omega) hl
    · exact mem _ (by omega) (by omega) (by unfold E; omega) hr
    · exact mem _ hu4 (by omega) (by unfold E; omega) hu
    · exact mem _ (by omega) htM (by unfold E; omega) hd
  calc 4 = ({φ p - 1, φ p + 1, φ p - 3, φ p + 3} : Finset ℕ).card := (card4 _ hp.1).symm
    _ ≤ (F.image φ).card := Finset.card_le_card hsub
    _ ≤ F.card := Finset.card_image_le

theorem few_bad {n : ℕ} (x : Fin n → Fin 4 → Fin 4) (p : Fin n × Fin 4)
    (F : Finset (Fin n × Fin 4)) (hF : ∀ q, q ∈ F ↔ same x p q)
    (h4 : 4 ≤ F.card) : Bad (4 * n + 4) (yy x) (φ p) := by
  have hp := φ_lt p
  have hsub : F.image φ ⊆ ({φ p - 1, φ p + 1, φ p - 3, φ p + 3} : Finset ℕ) := by
    intro u hu
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨_, _, he, _⟩ := (same_iff x p q).mp ((hF q).mp hq)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    unfold E at he
    omega
  have hcard : (F.image φ).card = F.card :=
    Finset.card_image_of_injective F fun a b h => φ_inj h
  have heq : F.image φ = ({φ p - 1, φ p + 1, φ p - 3, φ p + 3} : Finset ℕ) :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard, card4 _ hp.1]; exact h4)
  have get : ∀ u, u ∈ ({φ p - 1, φ p + 1, φ p - 3, φ p + 3} : Finset ℕ) →
      R (4 * n + 4) (yy x) (φ p) u := by
    intro u hu
    rw [← heq] at hu
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hu
    exact (same_iff x p q).mp ((hF q).mp hq)
  obtain ⟨_, _, ea, ca⟩ := get (φ p - 1) (by simp)
  obtain ⟨_, _, eb, cb⟩ := get (φ p + 1) (by simp)
  obtain ⟨_, _, ec, cc⟩ := get (φ p - 3) (by simp)
  obtain ⟨_, hd, ed, cd⟩ := get (φ p + 3) (by simp)
  unfold E at ea eb ec ed
  exact ⟨⟨by omega, by omega, by omega, ca.symm, cc.symm⟩, hd, cb.symm, cd.symm⟩

theorem fewEqual_iff {n : ℕ} (x : Fin n → Fin 4 → Fin 4) :
    fewEqual x ↔ D (4 * n + 4) (yy x) := by
  classical
  unfold fewEqual
  constructor
  · intro H t hbad
    have ht : 4 ≤ t ∧ t < 4 * n + 4 := by
      obtain ⟨⟨h0, h3, ht3, _, _⟩, htM, _, _⟩ := hbad
      omega
    obtain ⟨p, rfl⟩ := cell_of ht.1 ht.2
    have h4 := few_ge x p ((univ : Finset (Fin n × Fin 4)).filter fun q => same x p q)
      (fun q => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) hbad
    exact absurd (le_trans h4 (by convert H p)) (by norm_num)
  · intro H p
    by_contra hcon
    refine H (φ p) (few_bad x p ((univ : Finset (Fin n × Fin 4)).filter fun q => same x p q)
      (fun q => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) ?_)
    rw [not_le] at hcon
    convert Nat.succ_le_of_lt hcon

/-! ### Part D: adding a row -/

theorem R_congr {m : ℕ} {y y' : ℕ → ℕ} (h : ∀ t, t < m → y t = y' t) {p q : ℕ}
    (hR : R m y p q) : R m y' p q := by
  obtain ⟨h1, h2, h3, h4⟩ := hR
  exact ⟨h1, h2, h3, by rw [← h p h1, ← h q h2]; exact h4⟩

theorem C_congr {m : ℕ} {y y' : ℕ → ℕ} (h : ∀ t, t < m → y t = y' t) {p q : ℕ}
    (hC : C m y p q) : C m y' p q := by
  induction hC with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.tail ih (R_congr h hbc)

theorem Z_congr {m : ℕ} {y y' : ℕ → ℕ} (hm : 3 ≤ m) (h : ∀ t, t < m → y t = y' t) {d : ℕ}
    (hZ : Z m y d) : Z m y' d := by
  obtain ⟨⟨t, ht, e⟩, a, b, c⟩ := hZ
  exact ⟨⟨t, ht, (h t ht).symm.trans e⟩, by rw [← h _ (by omega)]; exact a,
    by rw [← h _ (by omega)]; exact b, by rw [← h _ (by omega)]; exact c⟩

theorem g_congr {m : ℕ} {y y' : ℕ → ℕ} (h : ∀ t, t < m → y t = y' t) {t : ℕ} (ht : t < m)
    (hg : g y t) : g y' t := by
  obtain ⟨a, b, c, d, e⟩ := hg
  exact ⟨a, b, c, by rw [← h _ (by omega), ← h t ht]; exact d,
    by rw [← h _ (by omega), ← h t ht]; exact e⟩

theorem st_congr {m : ℕ} {y y' : ℕ → ℕ} (hm : 3 ≤ m) (h : ∀ t, t < m → y t = y' t) :
    st m y = st m y' := by
  have h' : ∀ t, t < m → y' t = y t := fun t ht => (h t ht).symm
  have e : ∀ p q, C m y p q = C m y' p q := fun p q => propext ⟨C_congr h, C_congr h'⟩
  have z : ∀ d, Z m y d = Z m y' d := fun d => propext ⟨Z_congr hm h, Z_congr hm h'⟩
  have gg : ∀ t, t < m → g y t = g y' t := fun t ht => propext ⟨g_congr h ht, g_congr h' ht⟩
  unfold st
  rw [h (m - 3) (by omega), h (m - 2) (by omega), h (m - 1) (by omega), e, e, e, z, z, z, z,
    gg _ (show m - 3 < m by omega), gg _ (show m - 2 < m by omega),
    gg _ (show m - 1 < m by omega)]

theorem PD_congr {m : ℕ} {y y' : ℕ → ℕ} (h : ∀ t, t < m → y t = y' t) (H : PD m y) :
    PD m y' := by
  have h' : ∀ t, t < m → y' t = y t := fun t ht => (h t ht).symm
  obtain ⟨HP, HD⟩ := H
  refine ⟨?_, ?_⟩
  · intro p q hp hq hc
    rcases HP p q hp hq (by rw [h p hp, h q hq]; exact hc) with c | ⟨⟨s, a, b, c1⟩, ⟨s', a', b', c2⟩⟩
    · exact Or.inl (C_congr h c)
    · exact Or.inr ⟨⟨s, a, b, C_congr h c1⟩, ⟨s', a', b', C_congr h c2⟩⟩
  · rintro t ⟨hg, ht, a, b⟩
    exact HD t ⟨g_congr h' (by omega) hg, ht,
      by rw [h _ (show t + 1 < m by omega), h t (by omega)]; exact a,
      by rw [h _ ht, h t (by omega)]; exact b⟩

theorem four {m : ℕ} {y : ℕ → ℕ} (hm : 3 ≤ m) (h4 : m % 4 = 0) :
    st (m + 1 + 1 + 1 + 1) y =
      nx 3 (nx 2 (nx 1 (nx 0 (st m y) (y m)) (y (m + 1))) (y (m + 1 + 1))) (y (m + 1 + 1 + 1)) ∧
    (y m < 4 → y (m + 1) < 4 → y (m + 1 + 1) < 4 → y (m + 1 + 1 + 1) < 4 →
      (PD (m + 1 + 1 + 1 + 1) y ↔ PD m y ∧ okB 0 (st m y) (y m) = true ∧
        okB 1 (nx 0 (st m y) (y m)) (y (m + 1)) = true ∧
        okB 2 (nx 1 (nx 0 (st m y) (y m)) (y (m + 1))) (y (m + 1 + 1)) = true ∧
        okB 3 (nx 2 (nx 1 (nx 0 (st m y) (y m)) (y (m + 1))) (y (m + 1 + 1)))
          (y (m + 1 + 1 + 1)) = true)) := by
  have a0 := st_step (y := y) hm
  rw [h4] at a0
  have a1 := st_step (m := m + 1) (y := y) (by omega)
  rw [show (m + 1) % 4 = 1 by omega, a0] at a1
  have a2 := st_step (m := m + 1 + 1) (y := y) (by omega)
  rw [show (m + 1 + 1) % 4 = 2 by omega, a1] at a2
  have a3 := st_step (m := m + 1 + 1 + 1) (y := y) (by omega)
  rw [show (m + 1 + 1 + 1) % 4 = 3 by omega, a2] at a3
  refine ⟨a3, fun c0 c1 c2 c3 => ?_⟩
  rw [PD_step (m := m + 1 + 1 + 1) (by omega) c3, PD_step (m := m + 1 + 1) (by omega) c2,
    PD_step (m := m + 1) (by omega) c1, PD_step hm c0, h4, show (m + 1) % 4 = 1 by omega,
    show (m + 1 + 1) % 4 = 2 by omega, show (m + 1 + 1 + 1) % 4 = 3 by omega, a2, a1, a0]
  simp only [and_assoc]

/-- The array x with the row r added at the bottom. -/
def sn {n : ℕ} (x : Fin n → Fin 4 → Fin 4) (r : Fin 4 → Fin 4) : Fin (n + 1) → Fin 4 → Fin 4 :=
  fun i => if h : (i : ℕ) < n then x ⟨i, h⟩ else r

theorem sn_castSucc {n : ℕ} (x : Fin n → Fin 4 → Fin 4) (r : Fin 4 → Fin 4) (i : Fin n) :
    sn x r i.castSucc = x i := by
  simp [sn]

theorem sn_last {n : ℕ} (x : Fin n → Fin 4 → Fin 4) (r : Fin 4 → Fin 4) :
    sn x r (Fin.last n) = r := by
  simp [sn]

theorem sn_init {n : ℕ} (y : Fin (n + 1) → Fin 4 → Fin 4) :
    sn (fun i => y i.castSucc) (y (Fin.last n)) = y := by
  funext i
  by_cases h : (i : ℕ) < n
  · simp [sn, h]
  · have : i = Fin.last n := Fin.ext (by have := i.2; simp only [Fin.val_last]; omega)
    subst this
    simp [sn]

/-- Arrays with n + 1 rows are arrays with n rows plus a row. -/
def snEquiv (n : ℕ) :
    ((Fin n → Fin 4 → Fin 4) × (Fin 4 → Fin 4)) ≃ (Fin (n + 1) → Fin 4 → Fin 4) where
  toFun p := sn p.1 p.2
  invFun y := (fun i => y i.castSucc, y (Fin.last n))
  left_inv p := by
    obtain ⟨x, r⟩ := p
    simp only [sn_last, Prod.mk.injEq, and_true]
    funext i
    rw [sn_castSucc]
  right_inv y := sn_init y

theorem yy_sn_old {n : ℕ} (x : Fin n → Fin 4 → Fin 4) (r : Fin 4 → Fin 4) {t : ℕ}
    (ht : t < 4 * n + 4) : yy (sn x r) t = yy x t := by
  rcases Nat.lt_or_ge t 4 with h4 | h4
  · rw [yy_ge _ h4, yy_ge _ h4]
  · obtain ⟨q, rfl⟩ := cell_of h4 ht
    rw [yy_φ]
    have := yy_cell (sn x r) q.1.castSucc q.2
    rw [sn_castSucc] at this
    simp only [Fin.val_castSucc] at this
    exact this

theorem yy_sn_new {n : ℕ} (x : Fin n → Fin 4 → Fin 4) (r : Fin 4 → Fin 4) (j : Fin 4) :
    yy (sn x r) (4 * n + 4 + (j : ℕ)) = (r j : ℕ) := by
  have := yy_cell (sn x r) (Fin.last n) j
  rw [sn_last, Fin.val_last] at this
  rw [show 4 * n + 4 + (j : ℕ) = 4 * (n + 1) + (j : ℕ) by ring]
  exact this

/-- The state of an array. -/
noncomputable def stx {n : ℕ} (x : Fin n → Fin 4 → Fin 4) : State := st (4 * n + 4) (yy x)

/-- The corner condition on the first row. -/
def first {n : ℕ} (x : Fin n → Fin 4 → Fin 4) : Prop :=
  ∀ i : Fin n, (i : ℕ) = 0 → x i 0 = 0 ∧ x i 3 = 1

/-- The array can be the upper part of a counted array. -/
def G {n : ℕ} (x : Fin n → Fin 4 → Fin 4) : Prop := first x ∧ PD (4 * n + 4) (yy x)

/-- A row as a tuple. -/
def rowT (r : Fin 4 → Fin 4) : ℕ × ℕ × ℕ × ℕ := ((r 0 : ℕ), (r 1 : ℕ), (r 2 : ℕ), (r 3 : ℕ))

/-- The colour of the last cell of a state. -/
def w2of : State → ℕ
  | ((_, _, w2), _, _, _) => w2

/-- The condition for adding a row to a state. -/
def rowOK (s : State) : ℕ × ℕ × ℕ × ℕ → Prop
  | (r0, r1, r2, r3) => (w2of s = 7 → r0 = 0 ∧ r3 = 1) ∧ okB 0 s r0 = true ∧
      okB 1 (nx 0 s r0) r1 = true ∧ okB 2 (nx 1 (nx 0 s r0) r1) r2 = true ∧
      okB 3 (nx 2 (nx 1 (nx 0 s r0) r1) r2) r3 = true

instance (s : State) (t : ℕ × ℕ × ℕ × ℕ) : Decidable (rowOK s t) := by
  obtain ⟨r0, r1, r2, r3⟩ := t
  unfold rowOK
  infer_instance

/-- The state after a row. -/
def rowNx (s : State) : ℕ × ℕ × ℕ × ℕ → State
  | (r0, r1, r2, r3) => nx 3 (nx 2 (nx 1 (nx 0 s r0) r1) r2) r3

/-- The state after a row, if the row may be added. -/
def rowStep (s : State) (t : ℕ × ℕ × ℕ × ℕ) : Option State :=
  if rowOK s t then some (rowNx s t) else none

theorem first_sn {n : ℕ} (x : Fin n → Fin 4 → Fin 4) (r : Fin 4 → Fin 4) :
    first (sn x r) ↔ first x ∧ (n = 0 → r 0 = 0 ∧ r 3 = 1) := by
  constructor
  · intro H
    refine ⟨fun i hi => ?_, fun hn => ?_⟩
    · have := H i.castSucc (by simpa using hi)
      rwa [sn_castSucc] at this
    · have := H (Fin.last n) (by simpa using hn)
      rwa [sn_last] at this
  · rintro ⟨h1, h2⟩ i hi
    by_cases hn : n = 0
    · have : i = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega)
      rw [this, sn_last]
      exact h2 hn
    · have : i = (⟨0, by omega⟩ : Fin n).castSucc := Fin.ext (by simp [hi])
      rw [this, sn_castSucc]
      exact h1 _ rfl

theorem w2_stx {n : ℕ} (x : Fin n → Fin 4 → Fin 4) : w2of (stx x) = 7 ↔ n = 0 := by
  show yy x (4 * n + 4 - 1) = 7 ↔ n = 0
  constructor
  · intro h
    by_contra hn
    have := yy_lt x (t := 4 * n + 4 - 1) (by omega) (by omega)
    omega
  · intro hn
    subst hn
    rw [yy_ge x (by norm_num)]

theorem sn_level {n : ℕ} (x : Fin n → Fin 4 → Fin 4) (r : Fin 4 → Fin 4) :
    stx (sn x r) = rowNx (stx x) (rowT r) ∧
      (G (sn x r) ↔ G x ∧ rowOK (stx x) (rowT r)) := by
  have hold : ∀ t, t < 4 * n + 4 → yy (sn x r) t = yy x t := fun t ht => yy_sn_old x r ht
  have y0 : yy (sn x r) (4 * n + 4) = (r 0 : ℕ) := yy_sn_new x r 0
  have y1 : yy (sn x r) (4 * n + 4 + 1) = (r 1 : ℕ) := yy_sn_new x r 1
  have y2 : yy (sn x r) (4 * n + 4 + 1 + 1) = (r 2 : ℕ) := yy_sn_new x r 2
  have y3 : yy (sn x r) (4 * n + 4 + 1 + 1 + 1) = (r 3 : ℕ) := yy_sn_new x r 3
  have hst : st (4 * n + 4) (yy (sn x r)) = st (4 * n + 4) (yy x) := st_congr (by omega) hold
  obtain ⟨f1, f2⟩ := four (m := 4 * n + 4) (y := yy (sn x r)) (by omega) (by omega)
  rw [y0, y1, y2, y3, hst] at f1
  have f2' := f2 (by rw [y0]; exact (r 0).2) (by rw [y1]; exact (r 1).2)
    (by rw [y2]; exact (r 2).2) (by rw [y3]; exact (r 3).2)
  rw [y0, y1, y2, y3, hst] at f2'
  have hPD : PD (4 * n + 4) (yy (sn x r)) ↔ PD (4 * n + 4) (yy x) :=
    ⟨PD_congr hold, PD_congr fun t ht => (hold t ht).symm⟩
  rw [hPD] at f2'
  have hlev : 4 * (n + 1) + 4 = 4 * n + 4 + 1 + 1 + 1 + 1 := by ring
  refine ⟨?_, ?_⟩
  · unfold stx
    rw [hlev]
    exact f1
  · unfold G
    rw [hlev, f2', first_sn]
    show _ ↔ _ ∧ ((w2of (stx x) = 7 → (r 0 : ℕ) = 0 ∧ (r 3 : ℕ) = 1) ∧ _)
    rw [w2_stx]
    have e0 : (r 0 : ℕ) = 0 ↔ r 0 = 0 := by rw [Fin.ext_iff]; rfl
    have e3 : (r 3 : ℕ) = 1 ↔ r 3 = 1 := by rw [Fin.ext_iff]; rfl
    rw [e0, e3]
    unfold stx
    tauto

/-- Equal colours among the last three cells of a state are joined. -/
def finB : State → Bool
  | ((w0, w1, w2), (k01, k02, k12), _, _) =>
    (!decide (w0 = w1) || k01) && ((!decide (w0 = w2) || k02) && (!decide (w1 = w2) || k12))

theorem finB_st {m : ℕ} {y : ℕ → ℕ} : finB (st m y) = true ↔ finW m y := by
  unfold finB st finW
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, B_iff,
    imp_iff_not_or]

/-- Acceptance of an optional state. -/
def ob : Option State → Bool
  | some s => finB s
  | none => false

/-- The row can be the last row of a counted array. -/
def acc (s : State) : ℕ × ℕ × ℕ × ℕ → Bool
  | (r0, r1, r2, r3) => decide (r0 = 2) && (decide (r3 = 3) && ob (rowStep s (r0, r1, r2, r3)))

theorem corners_sn {n : ℕ} (x : Fin n → Fin 4 → Fin 4) (r : Fin 4 → Fin 4) :
    corners (sn x r) ↔ first (sn x r) ∧ r 0 = 2 ∧ r 3 = 3 := by
  constructor
  · intro H
    refine ⟨fun i hi => (H i).1 hi, ?_⟩
    have := (H (Fin.last n)).2 (by simp)
    rwa [sn_last] at this
  · rintro ⟨h1, h2⟩ i
    refine ⟨h1 i, fun hi => ?_⟩
    have : i = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega)
    rw [this, sn_last]
    exact h2

theorem acc_iff {n : ℕ} (x : Fin n → Fin 4 → Fin 4) (r : Fin 4 → Fin 4) :
    (corners (sn x r) ∧ connected (sn x r) ∧ fewEqual (sn x r)) ↔
      G x ∧ acc (stx x) (rowT r) = true := by
  obtain ⟨hs, hg⟩ := sn_level x r
  rw [corners_sn, connected_iff, fewEqual_iff, Conn_iff (by omega)]
  have hacc : acc (stx x) (rowT r) = (decide ((r 0 : ℕ) = 2) &&
      (decide ((r 3 : ℕ) = 3) && ob (rowStep (stx x) (rowT r)))) := rfl
  rw [hacc]
  have e0 : (r 0 : ℕ) = 2 ↔ r 0 = 2 := by rw [Fin.ext_iff]; rfl
  have e3 : (r 3 : ℕ) = 3 ↔ r 3 = 3 := by rw [Fin.ext_iff]; rfl
  simp only [Bool.and_eq_true, decide_eq_true_eq, e0, e3]
  by_cases hr : rowOK (stx x) (rowT r)
  · have hob : ob (rowStep (stx x) (rowT r)) = true ↔
        finW (4 * (n + 1) + 4) (yy (sn x r)) := by
      unfold rowStep
      rw [if_pos hr, ← hs]
      exact finB_st
    rw [hob]
    constructor
    · rintro ⟨⟨f, a, b⟩, ⟨p, c⟩, d⟩
      exact ⟨(hg.mp ⟨f, p, d⟩).1, a, b, c⟩
    · rintro ⟨hG, a, b, c⟩
      obtain ⟨f, p, d⟩ := hg.mpr ⟨hG, hr⟩
      exact ⟨⟨f, a, b⟩, ⟨p, c⟩, d⟩
  · have hob : ob (rowStep (stx x) (rowT r)) = false := by
      unfold rowStep
      rw [if_neg hr]
      rfl
    rw [hob]
    constructor
    · rintro ⟨⟨f, _, _⟩, ⟨p, _⟩, d⟩
      exact absurd (hg.mp ⟨f, p, d⟩).2 hr
    · rintro ⟨_, _, _, h⟩
      exact absurd h (by simp)

/-! ### Counting -/

/-- All rows with entries 0, 1, 2, 3. -/
def rowsL : List (ℕ × ℕ × ℕ × ℕ) :=
  (List.range 4).flatMap fun a => (List.range 4).flatMap fun b => (List.range 4).flatMap fun c =>
    (List.range 4).map fun d => (a, b, c, d)

theorem rowT_inj : Function.Injective rowT := by
  intro r r' h
  simp only [rowT, Prod.mk.injEq] at h
  obtain ⟨h0, h1, h2, h3⟩ := h
  funext j
  fin_cases j
  · exact Fin.ext h0
  · exact Fin.ext h1
  · exact Fin.ext h2
  · exact Fin.ext h3

theorem rowsL_nodup : rowsL.Nodup := by decide +kernel

theorem mem_rowsL (a b c d : ℕ) : (a, b, c, d) ∈ rowsL ↔ a < 4 ∧ b < 4 ∧ c < 4 ∧ d < 4 := by
  simp only [rowsL, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨a', ha, b', hb, c', hc, d', hd, rfl, rfl, rfl, rfl⟩
    exact ⟨ha, hb, hc, hd⟩
  · rintro ⟨ha, hb, hc, hd⟩
    exact ⟨a, ha, b, hb, c, hc, d, hd, rfl, rfl, rfl, rfl⟩

theorem rows_image : (univ : Finset (Fin 4 → Fin 4)).image rowT = rowsL.toFinset := by
  ext t
  obtain ⟨a, b, c, d⟩ := t
  rw [List.mem_toFinset, mem_rowsL, Finset.mem_image]
  constructor
  · rintro ⟨r, _, h⟩
    simp only [rowT, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨(r 0).2, (r 1).2, (r 2).2, (r 3).2⟩
  · rintro ⟨ha, hb, hc, hd⟩
    exact ⟨![⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩], Finset.mem_univ _, rfl⟩

theorem sum_rows (F : ℕ × ℕ × ℕ × ℕ → ℕ) :
    ∑ r : Fin 4 → Fin 4, F (rowT r) = (rowsL.map F).sum := by
  rw [← Finset.sum_image (f := F) (g := rowT) (s := univ) fun a _ b _ h => rowT_inj h,
    rows_image, List.sum_toFinset F rowsL_nodup]

/-- The value of a function at an optional state, 0 if there is none. -/
def om (F : State → ℕ) : Option State → ℕ
  | some s => F s
  | none => 0

/-- The number of last rows that complete a state. -/
def cpL (s : State) : ℕ := (rowsL.map fun t => if acc s t = true then 1 else 0).sum

/-- The number of ways to add k rows and then a last row. -/
def cp : ℕ → State → ℕ
  | 0, s => cpL s
  | k + 1, s => (rowsL.map fun t => om (cp k) (rowStep s t)).sum

open Classical in
theorem sumG (n : ℕ) (F : State → ℕ) :
    ∑ x' ∈ (univ : Finset (Fin (n + 1) → Fin 4 → Fin 4)).filter G, F (stx x') =
      ∑ x ∈ (univ : Finset (Fin n → Fin 4 → Fin 4)).filter G,
        (rowsL.map fun t => om F (rowStep (stx x) t)).sum := by
  rw [Finset.sum_filter, Finset.sum_filter, ← (snEquiv n).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  have e : ∀ r : Fin 4 → Fin 4, (if G (snEquiv n (x, r)) then F (stx (snEquiv n (x, r))) else 0) =
      if G x then om F (rowStep (stx x) (rowT r)) else 0 := by
    intro r
    show (if G (sn x r) then F (stx (sn x r)) else 0) = _
    obtain ⟨hs, hg⟩ := sn_level x r
    by_cases hx : G x
    · by_cases hr : rowOK (stx x) (rowT r)
      · rw [if_pos (hg.mpr ⟨hx, hr⟩), if_pos hx, hs]
        unfold rowStep
        rw [if_pos hr]
        rfl
      · rw [if_neg fun h => hr (hg.mp h).2, if_pos hx]
        unfold rowStep
        rw [if_neg hr]
        rfl
    · rw [if_neg fun h => hx (hg.mp h).1, if_neg hx]
  rw [Finset.sum_congr rfl fun r _ => e r]
  by_cases hx : G x
  · simp only [if_pos hx]
    rw [sum_rows fun t => om F (rowStep (stx x) t)]
  · simp only [if_neg hx, Finset.sum_const_zero]

open Classical in
theorem a_base (n : ℕ) :
    a (n + 1) = ∑ x ∈ (univ : Finset (Fin n → Fin 4 → Fin 4)).filter G, cpL (stx x) := by
  unfold a
  rw [Finset.card_filter, Finset.sum_filter, ← (snEquiv n).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  have e : ∀ r : Fin 4 → Fin 4,
      (if corners (snEquiv n (x, r)) ∧ connected (snEquiv n (x, r)) ∧
        fewEqual (snEquiv n (x, r)) then 1 else 0) =
      if G x then (if acc (stx x) (rowT r) = true then 1 else 0) else 0 := by
    intro r
    show (if corners (sn x r) ∧ connected (sn x r) ∧ fewEqual (sn x r) then 1 else 0) = _
    have hA := acc_iff x r
    by_cases hx : G x
    · by_cases hr : acc (stx x) (rowT r) = true
      · rw [if_pos (hA.mpr ⟨hx, hr⟩), if_pos hx, if_pos hr]
      · rw [if_neg fun h => hr (hA.mp h).2, if_pos hx, if_neg hr]
    · rw [if_neg fun h => hx (hA.mp h).1, if_neg hx]
  rw [Finset.sum_congr rfl fun r _ => e r]
  by_cases hx : G x
  · simp only [if_pos hx]
    rw [sum_rows fun t => if acc (stx x) t = true then 1 else 0]
    rfl
  · simp only [if_neg hx, Finset.sum_const_zero]

open Classical in
theorem a_walk : ∀ (k n : ℕ),
    ∑ x ∈ (univ : Finset (Fin n → Fin 4 → Fin 4)).filter G, cp k (stx x) = a (n + k + 1) := by
  intro k
  induction k with
  | zero => intro n; exact (a_base n).symm
  | succ k ih =>
    intro n
    rw [show n + (k + 1) + 1 = (n + 1) + k + 1 by omega, ← ih (n + 1), sumG n (cp k)]
    rfl

/-- The state before the first row. -/
def s0 : State := ((5, 6, 7), (false, false, false), (false, false, false, false),
  (false, false, false))

theorem B_false {p : Prop} (h : ¬ p) : B p = false := by
  rw [← Bool.not_eq_true, B_iff]
  exact h

theorem G_empty (x : Fin 0 → Fin 4 → Fin 4) : G x := by
  refine ⟨fun i => i.elim0, ?_, ?_⟩
  · intro p q hp hq hc
    have hp' : p < 4 := hp
    have hq' : q < 4 := hq
    rw [yy_ge x hp', yy_ge x hq'] at hc
    have : p = q := by omega
    rw [this]
    exact Or.inl Relation.ReflTransGen.refl
  · rintro t ⟨⟨_, _, h3, _, _⟩, ht, _, _⟩
    have ht' : t + 3 < 4 := ht
    omega

theorem stx_empty (x : Fin 0 → Fin 4 → Fin 4) : stx x = s0 := by
  have v1 : yy x 1 = 5 := by rw [yy_ge x (by norm_num)]
  have v2 : yy x 2 = 6 := by rw [yy_ge x (by norm_num)]
  have v3 : yy x 3 = 7 := by rw [yy_ge x (by norm_num)]
  have c12 : ¬ C 4 (yy x) 1 2 := fun h => by have := C_col h; rw [v1, v2] at this; omega
  have c13 : ¬ C 4 (yy x) 1 3 := fun h => by have := C_col h; rw [v1, v3] at this; omega
  have c23 : ¬ C 4 (yy x) 2 3 := fun h => by have := C_col h; rw [v2, v3] at this; omega
  have z : ∀ d, d < 4 → ¬ Z 4 (yy x) d := by
    rintro d hd ⟨⟨t, ht, e⟩, _⟩
    rw [yy_ge x ht] at e
    omega
  have g1 : ¬ g (yy x) 1 := by rintro ⟨_, _, h, _⟩; omega
  have g2 : ¬ g (yy x) 2 := by rintro ⟨_, _, h, _⟩; omega
  have g3 : ¬ g (yy x) 3 := by rintro ⟨_, h, _⟩; omega
  show ((yy x 1, yy x 2, yy x 3),
    (B (C 4 (yy x) 1 2), B (C 4 (yy x) 1 3), B (C 4 (yy x) 2 3)),
    (B (Z 4 (yy x) 0), B (Z 4 (yy x) 1), B (Z 4 (yy x) 2), B (Z 4 (yy x) 3)),
    (B (g (yy x) 1), B (g (yy x) 2), B (g (yy x) 3))) = s0
  rw [v1, v2, v3, B_false c12, B_false c13, B_false c23, B_false (z 0 (by norm_num)),
    B_false (z 1 (by norm_num)), B_false (z 2 (by norm_num)), B_false (z 3 (by norm_num)),
    B_false g1, B_false g2, B_false g3]
  rfl

open Classical in
theorem a_cp (k : ℕ) : a (k + 1) = cp k s0 := by
  have h := a_walk k 0
  rw [Nat.zero_add] at h
  rw [← h]
  have hu : (univ : Finset (Fin 0 → Fin 4 → Fin 4)).filter G = {fun i => i.elim0} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun _ => funext fun i => i.elim0, fun _ => G_empty x⟩
  rw [hu, Finset.sum_singleton, stx_empty]

/-! ### The table: states at row ends, their successors, and walk counts -/

/-- The states at row ends, the start state first. -/
def keys : List State := [
  ((5, 6, 7), (false, false, false), (false, false, false, false), (false, false, false)),
  ((0, 0, 1), (true, false, false), (false, false, false, false), (false, false, false)),
  ((0, 1, 1), (false, false, true), (false, false, false, false), (false, false, false)),
  ((0, 2, 1), (false, false, false), (false, false, false, false), (false, false, false)),
  ((0, 3, 1), (false, false, false), (false, false, false, false), (false, false, false)),
  ((1, 1, 1), (true, true, true), (true, false, false, false), (false, false, false)),
  ((1, 2, 1), (false, false, false), (true, false, false, false), (false, false, false)),
  ((1, 3, 1), (false, false, false), (true, false, false, false), (false, false, false)),
  ((2, 1, 1), (false, false, true), (true, false, false, false), (false, false, false)),
  ((2, 2, 1), (true, false, false), (true, false, false, false), (false, false, false)),
  ((2, 3, 1), (false, false, false), (true, false, false, false), (false, false, false)),
  ((3, 1, 1), (false, false, true), (true, false, false, false), (false, false, false)),
  ((3, 2, 1), (false, false, false), (true, false, false, false), (false, false, false)),
  ((3, 3, 1), (true, false, false), (true, false, false, false), (false, false, false)),
  ((0, 0, 0), (true, true, true), (false, true, false, false), (true, false, false)),
  ((0, 0, 2), (true, false, false), (false, true, false, false), (true, false, false)),
  ((0, 0, 3), (true, false, false), (false, true, false, false), (true, false, false)),
  ((0, 1, 0), (false, false, false), (false, false, false, false), (true, false, false)),
  ((0, 1, 1), (false, false, true), (false, false, false, false), (true, false, false)),
  ((0, 1, 2), (false, false, false), (false, false, false, false), (true, false, false)),
  ((0, 1, 3), (false, false, false), (false, false, false, false), (true, false, false)),
  ((0, 2, 0), (false, false, false), (false, true, false, false), (true, false, false)),
  ((0, 2, 2), (false, false, true), (false, true, false, false), (true, false, false)),
  ((0, 2, 3), (false, false, false), (false, true, false, false), (true, false, false)),
  ((0, 3, 0), (false, false, false), (false, true, false, false), (true, false, false)),
  ((0, 3, 2), (false, false, false), (false, true, false, false), (true, false, false)),
  ((0, 3, 3), (false, false, true), (false, true, false, false), (true, false, false)),
  ((1, 1, 1), (true, true, true), (true, false, false, false), (false, true, false)),
  ((1, 1, 2), (true, false, false), (true, false, false, false), (false, true, false)),
  ((1, 1, 3), (true, false, false), (true, false, false, false), (false, true, false)),
  ((2, 1, 2), (false, false, false), (true, false, false, false), (false, false, false)),
  ((2, 1, 3), (false, false, false), (true, false, false, false), (false, false, false)),
  ((2, 2, 2), (true, true, true), (true, true, false, false), (false, false, false)),
  ((2, 2, 3), (true, false, false), (true, true, false, false), (false, false, false)),
  ((2, 3, 2), (false, false, false), (true, true, false, false), (false, false, false)),
  ((2, 3, 3), (false, false, true), (true, true, false, false), (false, false, false)),
  ((3, 1, 2), (false, false, false), (true, false, false, false), (false, false, false)),
  ((3, 1, 3), (false, false, false), (true, false, false, false), (false, false, false)),
  ((3, 2, 2), (false, false, true), (true, true, false, false), (false, false, false)),
  ((3, 2, 3), (false, false, false), (true, true, false, false), (false, false, false)),
  ((3, 3, 2), (true, false, false), (true, true, false, false), (false, false, false)),
  ((3, 3, 3), (true, true, true), (true, true, false, false), (false, false, false)),
  ((0, 0, 0), (true, true, true), (false, true, true, false), (false, false, false)),
  ((0, 0, 3), (true, false, false), (false, true, true, false), (false, false, false)),
  ((0, 1, 0), (false, false, false), (false, false, true, false), (false, false, false)),
  ((0, 1, 1), (false, false, true), (false, false, true, false), (false, false, false)),
  ((0, 1, 3), (false, false, false), (false, false, true, false), (false, false, false)),
  ((0, 3, 0), (false, false, false), (false, true, true, false), (false, false, false)),
  ((0, 3, 3), (false, false, true), (false, true, true, false), (false, false, false)),
  ((1, 1, 1), (true, true, true), (true, false, true, false), (false, true, false)),
  ((1, 1, 3), (true, false, false), (true, false, true, false), (false, true, false)),
  ((3, 1, 1), (false, false, true), (true, false, true, false), (false, false, false)),
  ((3, 1, 3), (false, false, false), (true, false, true, false), (false, false, false)),
  ((3, 3, 3), (true, true, true), (true, true, true, false), (false, false, false)),
  ((0, 0, 0), (true, true, true), (false, true, false, true), (false, false, false)),
  ((0, 0, 2), (true, false, false), (false, true, false, true), (false, false, false)),
  ((0, 1, 0), (false, false, false), (false, false, false, true), (false, false, false)),
  ((0, 1, 1), (false, false, true), (false, false, false, true), (false, false, false)),
  ((0, 1, 2), (false, false, false), (false, false, false, true), (false, false, false)),
  ((0, 2, 0), (false, false, false), (false, true, false, true), (false, false, false)),
  ((0, 2, 2), (false, false, true), (false, true, false, true), (false, false, false)),
  ((1, 1, 1), (true, true, true), (true, false, false, true), (false, true, false)),
  ((1, 1, 2), (true, false, false), (true, false, false, true), (false, true, false)),
  ((2, 1, 1), (false, false, true), (true, false, false, true), (false, false, false)),
  ((2, 1, 2), (false, false, false), (true, false, false, true), (false, false, false)),
  ((2, 2, 2), (true, true, true), (true, true, false, true), (false, false, false)),
  ((0, 0, 0), (true, true, true), (false, true, false, false), (false, false, false)),
  ((0, 0, 2), (true, false, false), (false, true, false, false), (false, false, false)),
  ((0, 0, 3), (true, false, false), (false, true, false, false), (false, false, false)),
  ((0, 1, 0), (false, false, false), (false, false, false, false), (false, false, false)),
  ((0, 1, 2), (false, false, false), (false, false, false, false), (false, false, false)),
  ((0, 1, 3), (false, false, false), (false, false, false, false), (false, false, false)),
  ((0, 2, 0), (false, false, false), (false, true, false, false), (false, false, false)),
  ((0, 2, 2), (false, false, true), (false, true, false, false), (false, false, false)),
  ((0, 2, 3), (false, false, false), (false, true, false, false), (false, false, false)),
  ((0, 3, 0), (false, false, false), (false, true, false, false), (false, false, false)),
  ((0, 3, 2), (false, false, false), (false, true, false, false), (false, false, false)),
  ((0, 3, 3), (false, false, true), (false, true, false, false), (false, false, false)),
  ((1, 2, 2), (false, false, true), (true, false, false, false), (false, false, false)),
  ((1, 2, 3), (false, false, false), (true, false, false, false), (false, false, false)),
  ((1, 3, 2), (false, false, false), (true, false, false, false), (false, false, false)),
  ((1, 3, 3), (false, false, true), (true, false, false, false), (false, false, false)),
  ((1, 1, 1), (true, true, true), (true, false, false, false), (true, true, false)),
  ((1, 1, 2), (true, false, false), (true, false, false, false), (true, true, false)),
  ((1, 1, 3), (true, false, false), (true, false, false, false), (true, true, false)),
  ((1, 2, 1), (false, false, false), (true, false, false, false), (true, false, false)),
  ((1, 2, 2), (false, false, true), (true, false, false, false), (true, false, false)),
  ((1, 2, 3), (false, false, false), (true, false, false, false), (true, false, false)),
  ((1, 3, 1), (false, false, false), (true, false, false, false), (true, false, false)),
  ((1, 3, 2), (false, false, false), (true, false, false, false), (true, false, false)),
  ((1, 3, 3), (false, false, true), (true, false, false, false), (true, false, false)),
  ((1, 3, 1), (false, false, false), (true, false, true, false), (false, false, false)),
  ((1, 3, 3), (false, false, true), (true, false, true, false), (false, false, false)),
  ((1, 2, 1), (false, false, false), (true, false, false, true), (false, false, false)),
  ((1, 2, 2), (false, false, true), (true, false, false, true), (false, false, false)),
  ((2, 1, 1), (false, false, true), (true, false, false, false), (true, false, false)),
  ((2, 1, 2), (false, false, false), (true, false, false, false), (true, false, false)),
  ((2, 1, 3), (false, false, false), (true, false, false, false), (true, false, false)),
  ((2, 2, 2), (true, true, true), (true, true, false, false), (true, false, false)),
  ((2, 2, 3), (true, false, false), (true, true, false, false), (true, false, false)),
  ((2, 3, 2), (false, false, false), (true, true, false, false), (true, false, false)),
  ((2, 3, 3), (false, false, true), (true, true, false, false), (true, false, false)),
  ((1, 1, 1), (true, true, true), (true, false, true, true), (false, true, false)),
  ((3, 1, 1), (false, false, true), (true, false, false, false), (true, false, false)),
  ((3, 1, 2), (false, false, false), (true, false, false, false), (true, false, false)),
  ((3, 1, 3), (false, false, false), (true, false, false, false), (true, false, false)),
  ((3, 2, 2), (false, false, true), (true, true, false, false), (true, false, false)),
  ((3, 2, 3), (false, false, false), (true, true, false, false), (true, false, false)),
  ((3, 3, 2), (true, false, false), (true, true, false, false), (true, false, false)),
  ((3, 3, 3), (true, true, true), (true, true, false, false), (true, false, false)),
  ((1, 1, 1), (true, true, true), (true, false, true, false), (true, true, false)),
  ((1, 1, 3), (true, false, false), (true, false, true, false), (true, true, false)),
  ((1, 3, 1), (false, false, false), (true, false, true, false), (true, false, false)),
  ((1, 3, 3), (false, false, true), (true, false, true, false), (true, false, false)),
  ((3, 1, 1), (false, false, true), (true, false, true, false), (true, false, false)),
  ((3, 1, 3), (false, false, false), (true, false, true, false), (true, false, false)),
  ((3, 3, 3), (true, true, true), (true, true, true, false), (true, false, false)),
  ((1, 1, 1), (true, true, true), (true, false, false, true), (true, true, false)),
  ((1, 1, 2), (true, false, false), (true, false, false, true), (true, true, false)),
  ((1, 2, 1), (false, false, false), (true, false, false, true), (true, false, false)),
  ((1, 2, 2), (false, false, true), (true, false, false, true), (true, false, false)),
  ((2, 1, 1), (false, false, true), (true, false, false, true), (true, false, false)),
  ((2, 1, 2), (false, false, false), (true, false, false, true), (true, false, false)),
  ((2, 2, 2), (true, true, true), (true, true, false, true), (true, false, false)),
  ((0, 0, 0), (true, true, true), (false, true, true, false), (false, true, false)),
  ((0, 0, 3), (true, false, false), (false, true, true, false), (false, true, false)),
  ((2, 0, 0), (false, false, true), (false, true, false, false), (false, false, false)),
  ((2, 0, 2), (false, false, false), (false, true, false, false), (false, false, false)),
  ((2, 0, 3), (false, false, false), (false, true, false, false), (false, false, false)),
  ((3, 0, 0), (false, false, true), (false, true, true, false), (false, false, false)),
  ((3, 0, 3), (false, false, false), (false, true, true, false), (false, false, false)),
  ((0, 0, 0), (true, true, true), (false, true, false, true), (false, true, false)),
  ((0, 0, 2), (true, false, false), (false, true, false, true), (false, true, false)),
  ((2, 0, 0), (false, false, true), (false, true, false, true), (false, false, false)),
  ((2, 0, 2), (false, false, false), (false, true, false, true), (false, false, false)),
  ((3, 0, 0), (false, false, true), (false, true, false, false), (false, false, false)),
  ((3, 0, 2), (false, false, false), (false, true, false, false), (false, false, false)),
  ((3, 0, 3), (false, false, false), (false, true, false, false), (false, false, false)),
  ((2, 2, 2), (true, true, true), (true, true, false, false), (false, true, false)),
  ((2, 2, 3), (true, false, false), (true, true, false, false), (false, true, false)),
  ((0, 0, 0), (true, true, true), (false, true, true, true), (false, false, false)),
  ((2, 2, 2), (true, true, true), (true, true, false, true), (false, true, false)),
  ((3, 3, 3), (true, true, true), (true, true, true, false), (false, true, false)),
  ((3, 3, 2), (true, false, false), (true, true, false, false), (false, true, false)),
  ((3, 3, 3), (true, true, true), (true, true, false, false), (false, true, false)),
  ((0, 0, 0), (true, true, true), (false, true, false, false), (false, true, false)),
  ((0, 0, 2), (true, false, false), (false, true, false, false), (false, true, false)),
  ((0, 0, 3), (true, false, false), (false, true, false, false), (false, true, false)),
  ((1, 1, 1), (true, true, true), (true, false, true, false), (false, false, false)),
  ((1, 1, 3), (true, false, false), (true, false, true, false), (false, false, false)),
  ((1, 1, 1), (true, true, true), (true, false, true, false), (true, false, false)),
  ((1, 1, 3), (true, false, false), (true, false, true, false), (true, false, false)),
  ((1, 1, 1), (true, true, true), (true, false, true, true), (false, false, false)),
  ((1, 1, 1), (true, true, true), (true, false, false, true), (false, false, false)),
  ((1, 1, 2), (true, false, false), (true, false, false, true), (false, false, false)),
  ((1, 1, 1), (true, true, true), (true, false, false, true), (true, false, false)),
  ((1, 1, 2), (true, false, false), (true, false, false, true), (true, false, false)),
  ((2, 2, 2), (true, true, true), (true, true, false, false), (true, true, false)),
  ((2, 2, 3), (true, false, false), (true, true, false, false), (true, true, false)),
  ((3, 3, 2), (true, false, false), (true, true, false, false), (true, true, false)),
  ((3, 3, 3), (true, true, true), (true, true, false, false), (true, true, false)),
  ((1, 1, 1), (true, true, true), (true, false, true, true), (true, false, false)),
  ((3, 3, 3), (true, true, true), (true, true, true, false), (true, true, false)),
  ((2, 2, 2), (true, true, true), (true, true, false, true), (true, true, false)),
  ((0, 0, 0), (true, true, true), (false, true, true, false), (true, true, false)),
  ((0, 0, 3), (true, false, false), (false, true, true, false), (true, true, false)),
  ((0, 3, 0), (false, false, false), (false, true, true, false), (true, false, false)),
  ((0, 3, 3), (false, false, true), (false, true, true, false), (true, false, false)),
  ((0, 0, 0), (true, true, true), (false, true, true, true), (false, true, false)),
  ((0, 0, 0), (true, true, true), (false, true, true, true), (true, false, false)),
  ((1, 1, 1), (true, true, true), (true, false, true, true), (true, true, false)),
  ((0, 0, 0), (true, true, true), (false, true, false, true), (true, true, false)),
  ((0, 0, 2), (true, false, false), (false, true, false, true), (true, true, false)),
  ((0, 2, 0), (false, false, false), (false, true, false, true), (true, false, false)),
  ((0, 2, 2), (false, false, true), (false, true, false, true), (true, false, false)),
  ((0, 0, 0), (true, true, true), (false, true, false, false), (true, true, false)),
  ((0, 0, 2), (true, false, false), (false, true, false, false), (true, true, false)),
  ((0, 0, 3), (true, false, false), (false, true, false, false), (true, true, false)),
  ((0, 0, 0), (true, true, true), (false, true, true, false), (true, false, false)),
  ((0, 0, 3), (true, false, false), (false, true, true, false), (true, false, false)),
  ((0, 0, 0), (true, true, true), (false, true, false, true), (true, false, false)),
  ((0, 0, 2), (true, false, false), (false, true, false, true), (true, false, false)),
  ((0, 0, 0), (true, true, true), (false, true, true, true), (true, true, false))]

/-- Positions of the states reached by the rows that may be added, in the order of the rows. -/
def succT : List (List ℕ) := [
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 8, 30, 31, 32, 33, 34, 35, 11, 36, 37, 38, 39, 40, 41, 27, 28, 29, 42, 43, 44, 45, 46, 47, 48, 49, 50, 8, 30, 31, 32, 33, 34, 35, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 11, 36, 37, 38, 39, 40, 41],
  [66, 67, 68, 69, 2, 70, 71, 72, 73, 74, 75, 76, 77, 27, 28, 29, 6, 78, 79, 7, 80, 81, 8, 30, 31, 32, 33, 34, 35, 11, 36, 37, 38, 39, 40, 41, 82, 83, 84, 85, 86, 87, 88, 89, 90, 49, 50, 91, 92, 8, 30, 31, 32, 33, 34, 35, 51, 52, 53, 61, 62, 93, 94, 63, 64, 65, 11, 36, 37, 38, 39, 40, 41],
  [42, 43, 44, 45, 46, 47, 48, 49, 50, 8, 30, 31, 32, 33, 34, 35, 51, 52, 53, 49, 50, 95, 96, 97, 98, 99, 100, 101, 102, 63, 64, 65, 51, 52, 53],
  [54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 11, 36, 37, 38, 39, 40, 41, 61, 62, 102, 63, 64, 65, 51, 52, 53, 103, 104, 105, 106, 107, 108, 109],
  [82, 83, 84, 85, 86, 87, 88, 89, 90, 8, 30, 31, 32, 33, 34, 35, 11, 36, 37, 38, 39, 40, 41, 49, 50, 91, 92, 8, 30, 31, 32, 33, 34, 35, 51, 52, 53, 61, 62, 93, 94, 63, 64, 65, 11, 36, 37, 38, 39, 40, 41],
  [49, 50],
  [61, 62],
  [110, 111, 112, 113, 49, 50, 91, 92, 8, 30, 31, 32, 33, 34, 35, 51, 52, 53, 102, 51, 52, 53],
  [49, 50, 49, 50, 95, 96, 97, 98, 99, 100, 101, 51, 52, 53, 102, 63, 64, 65, 51, 52, 53],
  [102, 102, 63, 64, 65, 51, 52, 53, 114, 115, 116],
  [117, 118, 119, 120, 102, 63, 64, 65, 61, 62, 93, 94, 63, 64, 65, 11, 36, 37, 38, 39, 40, 41],
  [102, 121, 122, 123, 102, 63, 64, 65, 51, 52, 53],
  [61, 62, 102, 63, 64, 65, 51, 52, 53, 61, 62, 63, 64, 65, 103, 104, 105, 106, 107, 108, 109],
  [124, 125, 47, 48, 126, 127, 128, 32, 33, 34, 35, 129, 130, 53, 131, 132, 59, 60, 133, 134, 65, 135, 136, 137, 38, 39, 40, 41],
  [138, 139, 140, 59, 60, 141, 38, 39, 53],
  [140, 47, 48, 65, 34, 35, 142, 143, 144],
  [145, 146, 147],
  [66, 67, 68, 69, 2, 70, 71, 72, 73, 74, 75, 76, 77, 27, 28, 29, 6, 78, 79, 7, 80, 81, 8, 30, 31, 32, 33, 34, 35, 11, 36, 37, 38, 39, 40, 41, 82, 83, 84, 85, 86, 87, 88, 89, 90, 49, 50, 91, 92, 8, 30, 31, 32, 33, 34, 35, 51, 52, 53, 61, 62, 93, 94, 63, 64, 65, 11, 36, 37, 38, 39, 40, 41],
  [42, 43, 72, 73, 74, 47, 48, 148, 149, 6, 78, 79, 91, 92, 138, 139, 38, 39, 53, 150, 151, 85, 86, 87, 112, 113, 138, 139, 152, 93, 94, 141, 38, 39, 53],
  [54, 55, 59, 60, 75, 76, 77, 153, 154, 93, 94, 7, 80, 81, 65, 34, 35, 143, 144, 155, 156, 119, 120, 88, 89, 90, 152, 91, 92, 65, 34, 35, 142, 143, 144],
  [124, 125],
  [42, 43, 72, 73, 74, 47, 48, 138, 139, 34, 35, 38, 39, 53, 157, 158, 100, 101, 141, 38, 39, 53],
  [140, 47, 48, 65, 34, 35, 142, 123, 100, 101, 142],
  [131, 132],
  [140, 59, 60, 141, 38, 39, 53, 141, 106, 107, 116],
  [54, 55, 59, 60, 75, 76, 77, 65, 34, 35, 38, 39, 143, 144, 65, 34, 35, 142, 106, 107, 159, 160],
  [8, 30, 31, 32, 33, 34, 35, 11, 36, 37, 38, 39, 40, 41, 8, 30, 31, 32, 33, 34, 35, 51, 52, 53, 63, 64, 65, 11, 36, 37, 38, 39, 40, 41],
  [150, 151, 85, 86, 87, 112, 113, 138, 139, 38, 39, 53, 138, 139, 152, 93, 94, 141, 38, 39, 53],
  [155, 156, 119, 120, 88, 89, 90, 65, 34, 35, 143, 144, 152, 91, 92, 65, 34, 35, 142, 143, 144],
  [138, 139],
  [161, 112, 113, 152, 91, 92, 65, 34, 35, 142, 142],
  [157, 158, 100, 101, 38, 39, 53, 141, 38, 39, 53],
  [123, 100, 101, 142, 142],
  [141],
  [65, 34, 35, 142, 162],
  [161, 119, 120, 141, 152, 93, 94, 141, 38, 39, 53],
  [143, 144],
  [163, 141, 38, 39, 53],
  [142],
  [141, 141, 106, 107, 116],
  [65, 34, 35, 142, 65, 34, 35, 106, 107, 159, 160],
  [164, 165, 166, 167, 129, 130, 53, 168, 129, 130, 53],
  [169, 166, 167, 142, 142],
  [124, 125],
  [42, 43, 44, 45, 46, 47, 48, 49, 50, 91, 92, 51, 52, 53, 110, 111, 112, 113, 102, 51, 52, 53],
  [140, 47, 48, 152, 91, 92, 142, 161, 112, 113, 142],
  [168],
  [140, 47, 48, 142, 162],
  [51, 52, 53, 51, 52, 53],
  [161, 112, 113, 142, 142],
  [170, 102, 51, 52, 53],
  [142],
  [162],
  [171, 172, 173, 174, 133, 134, 65, 168, 133, 134, 65],
  [169, 173, 174, 141, 141],
  [131, 132],
  [54, 55, 56, 57, 58, 59, 60, 61, 62, 93, 94, 63, 64, 65, 117, 118, 119, 120, 102, 63, 64, 65],
  [140, 59, 60, 152, 93, 94, 141, 161, 119, 120, 141],
  [168],
  [140, 59, 60, 141, 163],
  [63, 64, 65, 63, 64, 65],
  [161, 119, 120, 141, 141],
  [170, 102, 63, 64, 65],
  [141],
  [163],
  [175, 176, 177, 21, 22, 23, 24, 25, 26, 126, 127, 128, 32, 33, 34, 35, 135, 136, 137, 38, 39, 40, 41, 124, 125, 47, 48, 126, 127, 128, 32, 33, 34, 35, 129, 130, 53, 131, 132, 59, 60, 133, 134, 65, 135, 136, 137, 38, 39, 40, 41],
  [178, 179, 21, 22, 23, 166, 167, 138, 139, 38, 39, 53, 138, 139, 140, 59, 60, 141, 38, 39, 53],
  [180, 181, 173, 174, 24, 25, 26, 65, 34, 35, 143, 144, 140, 47, 48, 65, 34, 35, 142, 143, 144],
  [145, 146, 147],
  [42, 43, 72, 73, 74, 47, 48, 148, 149, 6, 78, 79, 91, 92, 138, 139, 38, 39, 53, 150, 151, 85, 86, 87, 112, 113, 138, 139, 152, 93, 94, 141, 38, 39, 53],
  [54, 55, 59, 60, 75, 76, 77, 153, 154, 93, 94, 7, 80, 81, 65, 34, 35, 143, 144, 155, 156, 119, 120, 88, 89, 90, 152, 91, 92, 65, 34, 35, 142, 143, 144],
  [124, 125],
  [42, 43, 72, 73, 74, 47, 48, 138, 139, 34, 35, 38, 39, 53, 157, 158, 100, 101, 141, 38, 39, 53],
  [140, 47, 48, 65, 34, 35, 142, 123, 100, 101, 142],
  [131, 132],
  [140, 59, 60, 141, 38, 39, 53, 141, 106, 107, 116],
  [54, 55, 59, 60, 75, 76, 77, 65, 34, 35, 38, 39, 143, 144, 65, 34, 35, 142, 106, 107, 159, 160],
  [148, 149, 6, 78, 79, 91, 92, 138, 139, 34, 35, 38, 39, 53, 157, 158, 100, 101, 141, 38, 39, 53],
  [152, 91, 92, 65, 34, 35, 142, 123, 100, 101, 142],
  [152, 93, 94, 141, 38, 39, 53, 141, 106, 107, 116],
  [153, 154, 93, 94, 7, 80, 81, 65, 34, 35, 38, 39, 143, 144, 65, 34, 35, 142, 106, 107, 159, 160],
  [8, 30, 31, 32, 33, 34, 35, 51, 52, 53, 63, 64, 65, 11, 36, 37, 38, 39, 40, 41],
  [138, 139, 152, 93, 94, 141, 38, 39, 53],
  [152, 91, 92, 65, 34, 35, 142, 143, 144],
  [49, 50],
  [148, 149, 6, 78, 79, 91, 92, 138, 139, 34, 35, 38, 39, 53, 157, 158, 100, 101, 141, 38, 39, 53],
  [152, 91, 92, 65, 34, 35, 142, 123, 100, 101, 142],
  [61, 62],
  [152, 93, 94, 141, 38, 39, 53, 141, 106, 107, 116],
  [153, 154, 93, 94, 7, 80, 81, 65, 34, 35, 38, 39, 143, 144, 65, 34, 35, 142, 106, 107, 159, 160],
  [102],
  [152, 91, 92, 142, 162],
  [102],
  [152, 93, 94, 141, 163],
  [110, 111, 112, 113, 49, 50, 91, 92, 8, 30, 31, 32, 33, 34, 35, 51, 52, 53, 102, 51, 52, 53],
  [138, 139],
  [161, 112, 113, 152, 91, 92, 65, 34, 35, 142, 142],
  [141, 38, 39, 53],
  [142],
  [141],
  [65, 34, 35, 142, 162],
  [],
  [117, 118, 119, 120, 102, 63, 64, 65, 61, 62, 93, 94, 63, 64, 65, 11, 36, 37, 38, 39, 40, 41],
  [161, 119, 120, 141, 152, 93, 94, 141, 38, 39, 53],
  [143, 144],
  [163, 141, 38, 39, 53],
  [142],
  [141],
  [65, 34, 35, 142],
  [51, 52, 53],
  [142],
  [102],
  [152, 91, 92, 142, 162],
  [170, 102, 51, 52, 53],
  [142],
  [],
  [63, 64, 65],
  [141],
  [102],
  [152, 93, 94, 141, 163],
  [170, 102, 63, 64, 65],
  [141],
  [],
  [129, 130, 53, 129, 130, 53],
  [169, 166, 167, 142, 142],
  [164, 165, 166, 167, 124, 125, 47, 48, 126, 127, 128, 32, 33, 34, 35, 129, 130, 53, 168, 129, 130, 53],
  [138, 139],
  [169, 166, 167, 140, 47, 48, 65, 34, 35, 142, 142],
  [182, 168, 129, 130, 53],
  [142],
  [133, 134, 65, 133, 134, 65],
  [169, 173, 174, 141, 141],
  [182, 168, 133, 134, 65],
  [141],
  [171, 172, 173, 174, 168, 133, 134, 65, 131, 132, 59, 60, 133, 134, 65, 135, 136, 137, 38, 39, 40, 41],
  [169, 173, 174, 141, 140, 59, 60, 141, 38, 39, 53],
  [143, 144],
  [38, 39, 53, 38, 39, 53],
  [123, 100, 101, 142, 142],
  [182],
  [],
  [],
  [141, 141, 106, 107, 116],
  [65, 34, 35, 65, 34, 35],
  [126, 127, 128, 32, 33, 34, 35, 135, 136, 137, 38, 39, 40, 41, 126, 127, 128, 32, 33, 34, 35, 129, 130, 53, 133, 134, 65, 135, 136, 137, 38, 39, 40, 41],
  [178, 179, 21, 22, 23, 166, 167, 138, 139, 38, 39, 53, 138, 139, 140, 59, 60, 141, 38, 39, 53],
  [180, 181, 173, 174, 24, 25, 26, 65, 34, 35, 143, 144, 140, 47, 48, 65, 34, 35, 142, 143, 144],
  [110, 111, 112, 113, 51, 52, 53, 102, 51, 52, 53],
  [161, 112, 113, 142, 142],
  [102, 51, 52, 53],
  [142],
  [170],
  [117, 118, 119, 120, 63, 64, 65, 102, 63, 64, 65],
  [161, 119, 120, 141, 141],
  [102, 63, 64, 65],
  [141],
  [38, 39, 53],
  [142],
  [141],
  [65, 34, 35],
  [],
  [],
  [],
  [129, 130, 53],
  [142],
  [168],
  [140, 47, 48, 142, 162],
  [],
  [],
  [],
  [133, 134, 65],
  [141],
  [168],
  [140, 59, 60, 141, 163],
  [126, 127, 128, 32, 33, 34, 35, 129, 130, 53, 133, 134, 65, 135, 136, 137, 38, 39, 40, 41],
  [138, 139, 140, 59, 60, 141, 38, 39, 53],
  [140, 47, 48, 65, 34, 35, 142, 143, 144],
  [168, 129, 130, 53],
  [142],
  [168, 133, 134, 65],
  [141],
  []]

/-- Row k: for each state, the number of ways to add k rows and then a last row. -/
def W : List (List ℕ) := [
  [0, 8, 6, 3, 1, 6, 0, 0, 6, 5, 1, 0, 0, 1, 6, 1, 3, 0, 6, 1, 3, 0, 2, 1, 0, 0, 2, 4, 1, 3, 1, 3, 3, 2, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 1, 3, 0, 1, 3, 0, 2, 1, 0, 0, 2, 2, 1, 0, 2, 4, 1, 3, 0, 2, 1, 0, 0, 2, 0, 0, 0, 0, 6, 1, 3, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 1, 4, 1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1, 3, 0, 0, 0, 0, 0],
  [37, 79, 89, 29, 4, 51, 0, 0, 17, 12, 0, 2, 0, 2, 19, 3, 3, 8, 89, 15, 12, 0, 10, 4, 0, 0, 8, 38, 9, 8, 3, 2, 2, 2, 0, 2, 0, 1, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 51, 9, 8, 8, 15, 12, 0, 10, 4, 0, 0, 8, 10, 4, 0, 8, 19, 3, 3, 0, 10, 4, 0, 0, 8, 0, 0, 0, 0, 17, 3, 2, 0, 0, 0, 2, 0, 2, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 3, 2, 0, 0, 0, 0, 0, 0, 2, 0, 1, 0, 2, 0, 0, 0, 0, 4, 38, 9, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 3, 3, 0, 0, 0, 0, 0],
  [285, 353, 410, 52, 13, 119, 0, 0, 28, 24, 0, 8, 0, 5, 36, 2, 6, 55, 410, 46, 36, 0, 20, 4, 0, 0, 18, 72, 18, 20, 2, 2, 2, 2, 0, 2, 0, 4, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 119, 18, 20, 55, 46, 36, 0, 20, 4, 0, 0, 18, 20, 4, 0, 18, 36, 2, 6, 0, 20, 4, 0, 0, 18, 0, 0, 0, 0, 28, 2, 2, 0, 0, 0, 2, 0, 8, 0, 4, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 28, 2, 2, 0, 0, 0, 0, 0, 0, 8, 0, 4, 0, 2, 0, 0, 0, 0, 4, 72, 18, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36, 2, 6, 0, 0, 0, 0, 0],
  [1012, 965, 1096, 72, 32, 198, 0, 0, 38, 34, 0, 18, 0, 14, 56, 2, 6, 110, 1096, 76, 66, 0, 30, 4, 0, 0, 28, 112, 28, 30, 2, 2, 2, 2, 0, 2, 0, 4, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 198, 28, 30, 110, 76, 66, 0, 30, 4, 0, 0, 28, 30, 4, 0, 28, 56, 2, 6, 0, 30, 4, 0, 0, 28, 0, 0, 0, 0, 38, 2, 2, 0, 0, 0, 2, 0, 18, 0, 4, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 38, 2, 2, 0, 0, 0, 0, 0, 0, 18, 0, 4, 0, 2, 0, 0, 0, 0, 4, 112, 28, 30, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 56, 2, 6, 0, 0, 0, 0, 0],
  [2467, 1966, 2176, 92, 52, 278, 0, 0, 48, 44, 0, 28, 0, 24, 76, 2, 6, 170, 2176, 106, 96, 0, 40, 4, 0, 0, 38, 152, 38, 40, 2, 2, 2, 2, 0, 2, 0, 4, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 278, 38, 40, 170, 106, 96, 0, 40, 4, 0, 0, 38, 40, 4, 0, 38, 76, 2, 6, 0, 40, 4, 0, 0, 38, 0, 0, 0, 0, 48, 2, 2, 0, 0, 0, 2, 0, 28, 0, 4, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 48, 2, 2, 0, 0, 0, 0, 0, 0, 28, 0, 4, 0, 2, 0, 0, 0, 0, 4, 152, 38, 40, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 76, 2, 6, 0, 0, 0, 0, 0],
  [4708, 3366, 3656, 112, 72, 358, 0, 0, 58, 54, 0, 38, 0, 34, 96, 2, 6, 230, 3656, 136, 126, 0, 50, 4, 0, 0, 48, 192, 48, 50, 2, 2, 2, 2, 0, 2, 0, 4, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 358, 48, 50, 230, 136, 126, 0, 50, 4, 0, 0, 48, 50, 4, 0, 48, 96, 2, 6, 0, 50, 4, 0, 0, 48, 0, 0, 0, 0, 58, 2, 2, 0, 0, 0, 2, 0, 38, 0, 4, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 58, 2, 2, 0, 0, 0, 0, 0, 0, 38, 0, 4, 0, 2, 0, 0, 0, 0, 4, 192, 48, 50, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 96, 2, 6, 0, 0, 0, 0, 0],
  [7748, 5166, 5536, 132, 92, 438, 0, 0, 68, 64, 0, 48, 0, 44, 116, 2, 6, 290, 5536, 166, 156, 0, 60, 4, 0, 0, 58, 232, 58, 60, 2, 2, 2, 2, 0, 2, 0, 4, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 438, 58, 60, 290, 166, 156, 0, 60, 4, 0, 0, 58, 60, 4, 0, 58, 116, 2, 6, 0, 60, 4, 0, 0, 58, 0, 0, 0, 0, 68, 2, 2, 0, 0, 0, 2, 0, 48, 0, 4, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 68, 2, 2, 0, 0, 0, 0, 0, 0, 48, 0, 4, 0, 2, 0, 0, 0, 0, 4, 232, 58, 60, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 116, 2, 6, 0, 0, 0, 0, 0],
  [11588, 7366, 7816, 152, 112, 518, 0, 0, 78, 74, 0, 58, 0, 54, 136, 2, 6, 350, 7816, 196, 186, 0, 70, 4, 0, 0, 68, 272, 68, 70, 2, 2, 2, 2, 0, 2, 0, 4, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 518, 68, 70, 350, 196, 186, 0, 70, 4, 0, 0, 68, 70, 4, 0, 68, 136, 2, 6, 0, 70, 4, 0, 0, 68, 0, 0, 0, 0, 78, 2, 2, 0, 0, 0, 2, 0, 58, 0, 4, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 78, 2, 2, 0, 0, 0, 0, 0, 0, 58, 0, 4, 0, 2, 0, 0, 0, 0, 4, 272, 68, 70, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 136, 2, 6, 0, 0, 0, 0, 0],
  [16228, 9966, 10496, 172, 132, 598, 0, 0, 88, 84, 0, 68, 0, 64, 156, 2, 6, 410, 10496, 226, 216, 0, 80, 4, 0, 0, 78, 312, 78, 80, 2, 2, 2, 2, 0, 2, 0, 4, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 598, 78, 80, 410, 226, 216, 0, 80, 4, 0, 0, 78, 80, 4, 0, 78, 156, 2, 6, 0, 80, 4, 0, 0, 78, 0, 0, 0, 0, 88, 2, 2, 0, 0, 0, 2, 0, 68, 0, 4, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 88, 2, 2, 0, 0, 0, 0, 0, 0, 68, 0, 4, 0, 2, 0, 0, 0, 0, 4, 312, 78, 80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 156, 2, 6, 0, 0, 0, 0, 0]]

/-- The state at position i of the table. -/
def S (i : ℕ) : State := keys.getD i s0

/-- The number of walks of length k in the table from position i, ending with a last row. -/
def cpI : ℕ → ℕ → ℕ
  | 0, i => (W.getD 0 []).getD i 0
  | k + 1, i => ((succT.getD i []).map (cpI k)).sum

theorem cp_succ (k : ℕ) (s : State) :
    cp (k + 1) s = (rowsL.map fun t => om (cp k) (rowStep s t)).sum := rfl

theorem cpI_succ (k i : ℕ) : cpI (k + 1) i = ((succT.getD i []).map (cpI k)).sum := rfl

theorem om_filterMap (l : List (ℕ × ℕ × ℕ × ℕ)) (f : ℕ × ℕ × ℕ × ℕ → Option State)
    (F : State → ℕ) : (l.map fun t => om F (f t)).sum = ((l.filterMap f).map F).sum := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.filterMap_cons]
    cases h : f t with
    | none => simp only [om, zero_add]
    | some s => simp only [om, List.map_cons, List.sum_cons]

theorem table_chk : ((List.range 183).all fun i =>
    decide ((rowsL.filterMap (rowStep (S i))) = (succT.getD i []).map S) &&
      ((succT.getD i []).all fun j => decide (j < 183)) &&
      decide (cpL (S i) = (W.getD 0 []).getD i 0)) = true := by
  decide +kernel

theorem table_ok (i : ℕ) (hi : i < 183) :
    (rowsL.filterMap (rowStep (S i))) = (succT.getD i []).map S ∧
      (∀ j ∈ succT.getD i [], j < 183) ∧ cpL (S i) = (W.getD 0 []).getD i 0 := by
  have h := List.all_eq_true.mp table_chk i (List.mem_range.mpr hi)
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
    List.all_eq_true] at h
  exact ⟨h.1.1, fun j hj => of_decide_eq_true (h.1.2 j hj), h.2⟩

theorem cp_eq : ∀ (k i : ℕ), i < 183 → cp k (S i) = cpI k i := by
  intro k
  induction k with
  | zero => intro i hi; exact (table_ok i hi).2.2
  | succ k ih =>
    intro i hi
    obtain ⟨h1, h2, _⟩ := table_ok i hi
    rw [cp_succ, cpI_succ, om_filterMap, h1, List.map_map]
    exact congrArg List.sum
      (List.map_congr_left (f := cp k ∘ S) (g := cpI k) fun j hj => ih j (h2 j hj))

theorem W_chk : ((List.range 8).all fun k => (List.range 183).all fun i =>
    decide ((W.getD (k + 1) []).getD i 0 =
      ((succT.getD i []).map fun j => (W.getD k []).getD j 0).sum)) = true := by
  decide +kernel

theorem cpI_W : ∀ k, k ≤ 8 → ∀ i, i < 183 → cpI k i = (W.getD k []).getD i 0 := by
  intro k
  induction k with
  | zero => intro _ i _; rfl
  | succ k ih =>
    intro hk i hi
    have h := of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp W_chk k (List.mem_range.mpr (by omega))) i (List.mem_range.mpr hi))
    rw [h, cpI_succ]
    exact congrArg List.sum (List.map_congr_left (f := cpI k)
      (g := fun j => (W.getD k []).getD j 0)
      fun j hj => ih (by omega) j ((table_ok i hi).2.1 j hj))

theorem W_rchk : ((List.range 183).all fun i => decide (
    (W.getD 8 []).getD i 0 + 3 * (W.getD 6 []).getD i 0 =
      3 * (W.getD 7 []).getD i 0 + (W.getD 5 []).getD i 0)) = true := by
  decide +kernel

theorem sum4 (l : List ℕ) (f1 f2 f3 f4 : ℕ → ℕ)
    (h : ∀ j ∈ l, f1 j + 3 * f2 j = 3 * f3 j + f4 j) :
    (l.map f1).sum + 3 * (l.map f2).sum = 3 * (l.map f3).sum + (l.map f4).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have h1 := h x (by simp)
    have h2 := ih fun j hj => h j (by simp [hj])
    simp only [List.map_cons, List.sum_cons]
    omega

theorem cpI_rec : ∀ (k i : ℕ), i < 183 →
    cpI (k + 8) i + 3 * cpI (k + 6) i = 3 * cpI (k + 7) i + cpI (k + 5) i := by
  intro k
  induction k with
  | zero =>
    intro i hi
    have := of_decide_eq_true (List.all_eq_true.mp W_rchk i (List.mem_range.mpr hi))
    rw [Nat.zero_add, Nat.zero_add, Nat.zero_add, Nat.zero_add, cpI_W 8 (by omega) i hi,
      cpI_W 6 (by omega) i hi, cpI_W 7 (by omega) i hi, cpI_W 5 (by omega) i hi]
    exact this
  | succ k ih =>
    intro i hi
    exact sum4 _ _ _ _ _ fun j hj => ih j ((table_ok i hi).2.1 j hj)

theorem a_eq (k : ℕ) : a (k + 1) = cpI k 0 := by
  rw [a_cp]
  exact cp_eq k 0 (by omega)

theorem a_vals : a 1 = 0 ∧ a 2 = 37 ∧ a 3 = 285 ∧ a 4 = 1012 ∧ a 5 = 2467 ∧ a 6 = 4708 ∧
    a 7 = 7748 ∧ a 8 = 11588 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [a_eq, cpI_W _ (by omega) 0 (by omega)]; decide +kernel)

theorem a_rec (j : ℕ) : a (j + 9) + 3 * a (j + 7) = 3 * a (j + 8) + a (j + 6) := by
  rw [a_eq, a_eq, a_eq, a_eq]
  exact cpI_rec j 0 (by omega)

theorem a_formula : ∀ j : ℕ,
    ((a (j + 6) : ℚ) = 4 * (817 - 540 * ((j : ℚ) + 6) + 100 * ((j : ℚ) + 6) ^ 2)) ∧
    ((a (j + 7) : ℚ) = 4 * (817 - 540 * ((j : ℚ) + 7) + 100 * ((j : ℚ) + 7) ^ 2)) ∧
    ((a (j + 8) : ℚ) = 4 * (817 - 540 * ((j : ℚ) + 8) + 100 * ((j : ℚ) + 8) ^ 2)) := by
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8⟩ := a_vals
  intro j
  induction j with
  | zero =>
    rw [Nat.zero_add, Nat.zero_add, Nat.zero_add, v6, v7, v8]
    norm_num
  | succ j ih =>
    obtain ⟨h6, h7, h8⟩ := ih
    have r : (a (j + 9) : ℚ) + 3 * a (j + 7) = 3 * a (j + 8) + a (j + 6) := by
      exact_mod_cast a_rec j
    refine ⟨?_, ?_, ?_⟩
    · rw [show j + 1 + 6 = j + 7 by omega, h7]; push_cast; ring
    · rw [show j + 1 + 7 = j + 8 by omega, h8]; push_cast; ring
    · rw [show j + 1 + 8 = j + 9 by omega]
      have : (a (j + 9) : ℚ) = 3 * a (j + 8) + a (j + 6) - 3 * a (j + 7) := by linarith
      rw [this, h6, h7, h8]; push_cast; ring

open PowerSeries in
theorem gf (b : ℕ → ℚ) (h0 : b 0 = 0) (hb : ∀ m, 0 < m → b m = (a m : ℚ)) :
    PowerSeries.mk b * (1 - X) ^ 3 =
      X ^ 2 * (37 + 174 * X + 268 * X ^ 2 + 249 * X ^ 3 + 58 * X ^ 4 + 13 * X ^ 5 + X ^ 6) := by
  rw [show ((1 - X) ^ 3 : PowerSeries ℚ) =
      1 - PowerSeries.C 3 * X ^ 1 + PowerSeries.C 3 * X ^ 2 - X ^ 3 by simp only [map_ofNat]; ring,
    show (X ^ 2 * (37 + 174 * X + 268 * X ^ 2 + 249 * X ^ 3 + 58 * X ^ 4 + 13 * X ^ 5 + X ^ 6) :
        PowerSeries ℚ) =
      PowerSeries.C 37 * X ^ 2 + PowerSeries.C 174 * X ^ 3 + PowerSeries.C 268 * X ^ 4 + PowerSeries.C 249 * X ^ 5 + PowerSeries.C 58 * X ^ 6 +
        PowerSeries.C 13 * X ^ 7 + X ^ 8 by simp only [map_ofNat]; ring]
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8⟩ := a_vals
  ext n
  simp only [mul_add, mul_sub, mul_one, map_add, map_sub, ← mul_assoc,
    PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mul_C, PowerSeries.coeff_C,
    PowerSeries.coeff_mk, PowerSeries.coeff_X_pow]
  rcases lt_or_ge n 9 with h | h
  · interval_cases n <;>
      simp [h0, hb, v1, v2, v3, v4, v5, v6, v7, v8] <;> norm_num
  · obtain ⟨j, rfl⟩ : ∃ j, n = j + 9 := ⟨n - 9, by omega⟩
    have r : (a (j + 9) : ℚ) + 3 * a (j + 7) = 3 * a (j + 8) + a (j + 6) := by
      exact_mod_cast a_rec j
    simp only [if_pos (show 1 ≤ j + 9 by omega), if_pos (show 2 ≤ j + 9 by omega),
      if_pos (show 3 ≤ j + 9 by omega), if_pos (show 4 ≤ j + 9 by omega),
      if_pos (show 5 ≤ j + 9 by omega), if_pos (show 6 ≤ j + 9 by omega),
      if_pos (show 7 ≤ j + 9 by omega),
      show j + 9 - 1 = j + 8 by omega, show j + 9 - 2 = j + 7 by omega,
      show j + 9 - 3 = j + 6 by omega, show j + 9 - 4 = j + 5 by omega,
      show j + 9 - 5 = j + 4 by omega, show j + 9 - 6 = j + 3 by omega,
      show j + 9 - 7 = j + 2 by omega,
      hb (j + 9) (by omega), hb (j + 8) (by omega), hb (j + 7) (by omega),
      hb (j + 6) (by omega),
      show ¬ j + 7 = 0 by omega, show ¬ j + 6 = 0 by omega, show ¬ j + 5 = 0 by omega,
      show ¬ j + 4 = 0 by omega, show ¬ j + 3 = 0 by omega, show ¬ j + 2 = 0 by omega,
      show ¬ j + 9 = 8 by omega, if_false]
    linarith

theorem main_proof : type_of% @OMA.S_oeis_a165381_c2.main := by
  refine ⟨gf _ (if_pos rfl) (fun m hm => if_neg (by omega)), ?_, ?_⟩
  · intro n hn
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 6 := ⟨n - 6, by omega⟩
    rw [(a_formula j).1]
    push_cast
    ring
  · intro n hn
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 9 := ⟨n - 9, by omega⟩
    have r : (a (j + 9) : ℚ) + 3 * a (j + 7) = 3 * a (j + 8) + a (j + 6) := by
      exact_mod_cast a_rec j
    rw [show j + 9 - 1 = j + 8 by omega, show j + 9 - 2 = j + 7 by omega,
      show j + 9 - 3 = j + 6 by omega]
    linarith

end OMA.P_oeis_a165381_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a165381_c2.main := OMA.P_oeis_a165381_c2.main_proof
