import OMAStatements.S_oeis_a072031_c2
import Mathlib

open OMA.S_oeis_a072031_c2 Finset
open scoped PowerSeries.WithPiTopology

/-! Part (i): the proof now on upstream main (PR #336648 by heitorefernandes, which shortened the
first proof of PR #27685 by justusklocke-cloud), copied with the namespaces renamed.
Parts (ii) to (iv) are added here. For (ii) the step count of A072030 is written as the size
of the orbit of the pair under the subtractive step; a pair (x, y) lies in the orbit of exactly
[x + y = m] + (number for (x + y, y)) + (number for (x, x + y)) antidiagonal pairs of sum m, and
the number of coprime (u, v) with x*u + y*v = m obeys the same recursion, so the row sum counts
the quadruples (x, y, u, v) with u, v coprime and x*u + y*v = m, which is the sum of
tau(j*(m-j)) by tau(k*l) = #{(u, v) : u | k, v | l, gcd(u, v) = 1}. -/

namespace A072031c2

noncomputable def cnt (p : ℕ × ℕ) : ℕ := sInf {m : ℕ | (simpleStep^[m] p).2 = 0}

lemma step_le (p : ℕ × ℕ) : (simpleStep p).2 ≤ (simpleStep p).1 := by
  simp [simpleStep]

lemma exists_stop : ∀ s : ℕ, ∀ p : ℕ × ℕ, p.1 + p.2 = s → p.2 ≤ p.1 →
    ∃ m, (simpleStep^[m] p).2 = 0 := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro p hs hle
    by_cases h0 : p.2 = 0
    · exact ⟨0, by simpa using h0⟩
    · obtain ⟨m, hm⟩ := ih ((simpleStep p).1 + (simpleStep p).2)
        (by simp only [simpleStep]; omega) (simpleStep p) rfl (step_le p)
      exact ⟨m + 1, by rw [Function.iterate_succ_apply]; exact hm⟩

lemma cnt_zero (p : ℕ × ℕ) (h : p.2 = 0) : cnt p = 0 :=
  Nat.sInf_eq_zero.mpr (Or.inl (by simpa using h))

lemma cnt_succ (p : ℕ × ℕ) (hle : p.2 ≤ p.1) (h : p.2 ≠ 0) :
    cnt p = cnt (simpleStep p) + 1 := by
  have h1 := exists_stop _ p rfl hle
  have h2 := exists_stop _ (simpleStep p) rfl (step_le p)
  have h2' : ∃ m, (simpleStep^[m + 1] p).2 = 0 := by
    obtain ⟨m, hm⟩ := h2
    exact ⟨m, by rw [Function.iterate_succ_apply]; exact hm⟩
  have m1 : cnt p ∈ {m : ℕ | (simpleStep^[m] p).2 = 0} := Nat.sInf_mem h1
  have m2 : cnt (simpleStep p) ∈ {m : ℕ | (simpleStep^[m] (simpleStep p)).2 = 0} :=
    Nat.sInf_mem h2
  apply le_antisymm
  · apply Nat.sInf_le
    show (simpleStep^[cnt (simpleStep p) + 1] p).2 = 0
    rw [Function.iterate_succ_apply]; exact m2
  · obtain ⟨c, hc⟩ : ∃ c, cnt p = c + 1 := by
      rcases Nat.exists_eq_succ_of_ne_zero (n := cnt p) (by
        intro h0; rw [h0] at m1; exact h (by simpa using m1)) with ⟨c, hc⟩
      exact ⟨c, hc⟩
    rw [hc]
    have : cnt (simpleStep p) ≤ c := by
      apply Nat.sInf_le
      show (simpleStep^[c] (simpleStep p)).2 = 0
      rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, ← hc]; exact m1
    omega

lemma T_eq (n k : ℕ) : T n k = cnt (max n k, min n k) := rfl

lemma T_symm (n k : ℕ) : T n k = T k n := by
  rw [T_eq, T_eq, max_comm, min_comm]

lemma T_self (x : ℕ) (hx : 1 ≤ x) : T x x = 1 := by
  rw [T_eq, max_self, min_self, cnt_succ _ le_rfl (by dsimp only; omega), cnt_zero]
  simp [simpleStep]

lemma T_gt (x y : ℕ) (hy : 1 ≤ y) (h : y < x) : T x y = T (x - y) y + 1 := by
  rw [T_eq, cnt_succ _ (by dsimp only; omega) (by dsimp only; omega), T_eq]
  simp [simpleStep, max_eq_left h.le, min_eq_right h.le]

lemma T_lt (x y : ℕ) (hx : 1 ≤ x) (h : x < y) : T x y = T x (y - x) + 1 := by
  rw [T_symm, T_gt y x hx h, T_symm]

/-- Subtractive Euclid step on positive pairs, fixing pairs with equal entries. -/
def e (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.2 < p.1 then (p.1 - p.2, p.2) else if p.1 < p.2 then (p.1, p.2 - p.1) else p

def R (p q : ℕ × ℕ) : Prop := ∃ k, e^[k] p = q

lemma e_sum (p : ℕ × ℕ) : (e p).1 + (e p).2 ≤ p.1 + p.2 := by
  unfold e; split_ifs <;> (try dsimp only) <;> omega

lemma e_pos (p : ℕ × ℕ) (h1 : 1 ≤ p.1) (h2 : 1 ≤ p.2) : 1 ≤ (e p).1 ∧ 1 ≤ (e p).2 := by
  unfold e; split_ifs <;> exact ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩

lemma it_sum (k : ℕ) (p : ℕ × ℕ) : (e^[k] p).1 + (e^[k] p).2 ≤ p.1 + p.2 := by
  induction k generalizing p with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply]; exact (ih _).trans (e_sum p)

lemma it_pos (k : ℕ) (p : ℕ × ℕ) (h1 : 1 ≤ p.1) (h2 : 1 ≤ p.2) :
    1 ≤ (e^[k] p).1 ∧ 1 ≤ (e^[k] p).2 := by
  induction k generalizing p with
  | zero => simpa using ⟨h1, h2⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih _ (e_pos p h1 h2).1 (e_pos p h1 h2).2

lemma R_sum {p q : ℕ × ℕ} (h : R p q) : q.1 + q.2 ≤ p.1 + p.2 := by
  obtain ⟨k, rfl⟩ := h; exact it_sum k p

lemma R_pos {p q : ℕ × ℕ} (h : R p q) (h1 : 1 ≤ p.1) (h2 : 1 ≤ p.2) :
    1 ≤ q.1 ∧ 1 ≤ q.2 := by
  obtain ⟨k, rfl⟩ := h; exact it_pos k p h1 h2

lemma R_refl (p : ℕ × ℕ) : R p p := ⟨0, rfl⟩

lemma R_step (p q : ℕ × ℕ) : R p q ↔ q = p ∨ R (e p) q := by
  constructor
  · rintro ⟨k, rfl⟩
    cases k with
    | zero => exact Or.inl rfl
    | succ k => exact Or.inr ⟨k, (Function.iterate_succ_apply e k p).symm⟩
  · rintro (rfl | ⟨k, rfl⟩)
    · exact R_refl _
    · exact ⟨k + 1, Function.iterate_succ_apply e k p⟩

lemma R_trans {p q r : ℕ × ℕ} (h1 : R p q) (h2 : R q r) : R p r := by
  obtain ⟨i, rfl⟩ := h1; obtain ⟨j, rfl⟩ := h2
  exact ⟨j + i, Function.iterate_add_apply e j i p⟩

lemma R_total {p q r : ℕ × ℕ} (h1 : R p q) (h2 : R p r) : R q r ∨ R r q := by
  obtain ⟨i, rfl⟩ := h1; obtain ⟨j, rfl⟩ := h2
  rcases le_total i j with h | h
  · left; refine ⟨j - i, ?_⟩
    rw [← Function.iterate_add_apply]; congr 1; omega
  · right; refine ⟨i - j, ?_⟩
    rw [← Function.iterate_add_apply]; congr 1; omega

lemma e_fix (p : ℕ × ℕ) (h : p.1 = p.2) : e p = p := by
  unfold e; split_ifs <;> first | rfl | omega

lemma R_fix (p q : ℕ × ℕ) (h : p.1 = p.2) : R p q ↔ q = p := by
  constructor
  · rintro ⟨k, rfl⟩; exact Function.iterate_fixed (e_fix p h) k
  · rintro rfl; exact R_refl _

/-- Predecessor lemma. -/
lemma R_pred (p : ℕ × ℕ) (x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    R p (x, y) ↔ p = (x, y) ∨ R p (x + y, y) ∨ R p (x, x + y) := by
  constructor
  · rintro ⟨k, hk⟩
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      cases k with
      | zero => left; simpa using hk
      | succ k =>
        rw [Function.iterate_succ_apply'] at hk
        set q := e^[k] p with hq
        by_cases hfix : e q = q
        · exact ih k (Nat.lt_succ_self k) (by rw [← hk, hfix])
        · right
          unfold e at hk hfix
          split_ifs at hk hfix with h1 h2
          · left; refine ⟨k, ?_⟩
            rw [← hq]; ext <;> simp at hk ⊢ <;> omega
          · right; refine ⟨k, ?_⟩
            rw [← hq]; ext <;> simp at hk ⊢ <;> omega
          · exact absurd rfl hfix
  · rintro (rfl | h | h)
    · exact R_refl _
    · refine R_trans h ⟨1, ?_⟩
      simp [e]; omega
    · refine R_trans h ⟨1, ?_⟩
      simp [e]; omega

lemma R_excl1 (p : ℕ × ℕ) (x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) (h : p = (x, y)) :
    ¬ R p (x + y, y) ∧ ¬ R p (x, x + y) := by
  subst h
  constructor <;> intro h <;> have := R_sum h <;> simp at this <;> omega

lemma R_excl2 (p : ℕ × ℕ) (x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    ¬ (R p (x + y, y) ∧ R p (x, x + y)) := by
  rintro ⟨h1, h2⟩
  have hA : R (x + y, y) (x, y) := ⟨1, by simp [e]; omega⟩
  have hB : R (x, x + y) (x, y) := ⟨1, by simp [e]; omega⟩
  rcases R_total h1 h2 with h | h
  · -- (x, x+y) in the orbit of (x+y, y)
    rcases (R_step _ _).1 h with h' | h'
    · simp [Prod.ext_iff] at h'; omega
    · have e1 : e (x + y, y) = (x, y) := by simp [e]; omega
      rw [e1] at h'
      have := R_sum h'; simp at this; omega
  · rcases (R_step _ _).1 h with h' | h'
    · simp [Prod.ext_iff] at h'; omega
    · have e1 : e (x, x + y) = (x, y) := by simp [e]; omega
      rw [e1] at h'
      have := R_sum h'; simp at this; omega

def box (m : ℕ) : Finset (ℕ × ℕ) := Icc 1 m ×ˢ Icc 1 m

noncomputable def orb (m : ℕ) (p : ℕ × ℕ) : Finset (ℕ × ℕ) := by
  classical exact (box m).filter (R p)

lemma mem_orb (m : ℕ) (p q : ℕ × ℕ) (h1 : 1 ≤ p.1) (h2 : 1 ≤ p.2) (hm : p.1 + p.2 ≤ m) :
    q ∈ orb m p ↔ R p q := by
  classical
  unfold orb box
  simp only [mem_filter, mem_product, mem_Icc]
  constructor
  · exact fun h => h.2
  · intro h
    have := R_sum h; have := R_pos h h1 h2
    exact ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, h⟩

lemma T_orb (m : ℕ) : ∀ s, ∀ p : ℕ × ℕ, p.1 + p.2 = s → 1 ≤ p.1 → 1 ≤ p.2 → s ≤ m →
    T p.1 p.2 = (orb m p).card := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro p hs h1 h2 hm
    rcases lt_trichotomy p.2 p.1 with h | h | h
    · have he : e p = (p.1 - p.2, p.2) := by simp [e, h]
      have : orb m p = insert p (orb m (e p)) := by
        ext q
        rw [mem_insert, mem_orb m p q h1 h2 (by omega), R_step,
          mem_orb m (e p) q (by rw [he]; dsimp only; omega) (by rw [he]; exact h2)
            (by rw [he]; dsimp only; omega)]
      have key : T (p.1 - p.2) p.2 = (orb m (e p)).card := by
        have := ih (p.1 - p.2 + p.2) (by omega) (e p) (by rw [he]) (by rw [he]; dsimp only; omega)
          (by rw [he]; exact h2) (by omega)
        rw [he] at this ⊢; exact this
      rw [this, card_insert_of_notMem, T_gt _ _ h2 h, key]
      · intro hp
        rw [mem_orb m (e p) p (by rw [he]; dsimp only; omega) (by rw [he]; exact h2)
            (by rw [he]; dsimp only; omega)] at hp
        have := R_sum hp; rw [he] at this; dsimp only at this; omega
    · have : orb m p = {p} := by
        ext q
        rw [mem_singleton, mem_orb m p q h1 h2 (by omega), R_fix p q h.symm]
      rw [this, card_singleton, ← h, T_self _ h2]
    · have he : e p = (p.1, p.2 - p.1) := by
        simp [e, h, not_lt.2 h.le]
      have : orb m p = insert p (orb m (e p)) := by
        ext q
        rw [mem_insert, mem_orb m p q h1 h2 (by omega), R_step,
          mem_orb m (e p) q (by rw [he]; exact h1) (by rw [he]; dsimp only; omega)
            (by rw [he]; dsimp only; omega)]
      have key : T p.1 (p.2 - p.1) = (orb m (e p)).card := by
        have := ih (p.1 + (p.2 - p.1)) (by omega) (e p) (by rw [he]) (by rw [he]; exact h1)
          (by rw [he]; dsimp only; omega) (by omega)
        rw [he] at this ⊢; exact this
      rw [this, card_insert_of_notMem, T_lt _ _ h1 h, key]
      · intro hp
        rw [mem_orb m (e p) p (by rw [he]; exact h1) (by rw [he]; dsimp only; omega)
            (by rw [he]; dsimp only; omega)] at hp
        have := R_sum hp; rw [he] at this; dsimp only at this; omega

noncomputable def E (m : ℕ) (q : ℕ × ℕ) : ℕ := by
  classical exact ((Icc 1 (m - 1)).filter (fun k => R (m - k, k) q)).card

noncomputable def V (m : ℕ) (q : ℕ × ℕ) : ℕ := by
  classical exact ((box m).filter (fun r => Nat.Coprime r.1 r.2 ∧ q.1 * r.1 + q.2 * r.2 = m)).card

lemma E_rec (m x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    E m (x, y) = (if x + y = m then 1 else 0) + E m (x + y, y) + E m (x, x + y) := by
  classical
  unfold E
  rw [filter_congr (fun k _ => R_pred (m - k, k) x y hx hy), filter_or, filter_or,
    card_union_of_disjoint, card_union_of_disjoint, add_assoc]
  · congr 1
    split_ifs with h
    · rw [card_eq_one]; refine ⟨y, ?_⟩
      ext k; simp [Prod.ext_iff]; omega
    · rw [card_eq_zero]; ext k; simp [Prod.ext_iff]; omega
  · rw [disjoint_filter]; intro k _ h1 h2; exact R_excl2 _ x y hx hy ⟨h1, h2⟩
  · rw [disjoint_union_right, disjoint_filter, disjoint_filter]
    exact ⟨fun k _ h => (R_excl1 _ x y hx hy h).1, fun k _ h => (R_excl1 _ x y hx hy h).2⟩

lemma ar1 (x y u v : ℕ) (h : v < u) : x * (u - v) + (x + y) * v = x * u + y * v := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
  rw [show v + d + 1 - v = d + 1 by omega]; ring

lemma ar2 (x y u v : ℕ) (h : u < v) : (x + y) * u + y * (v - u) = x * u + y * v := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
  rw [show u + d + 1 - u = d + 1 by omega]; ring

lemma V_rec (m x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    V m (x, y) = (if x + y = m then 1 else 0) + V m (x, x + y) + V m (x + y, y) := by
  classical
  unfold V
  dsimp only
  set P : ℕ × ℕ → Prop := fun r => Nat.Coprime r.1 r.2 ∧ x * r.1 + y * r.2 = m with hP
  have split : (box m).filter P = ((box m).filter (fun r => P r ∧ r = (1, 1))) ∪
      (((box m).filter (fun r => P r ∧ r.2 < r.1)) ∪
        ((box m).filter (fun r => P r ∧ r.1 < r.2))) := by
    rw [← filter_or, ← filter_or]
    apply filter_congr
    intro r _
    constructor
    · intro h
      rcases lt_trichotomy r.2 r.1 with h' | h' | h'
      · exact Or.inr (Or.inl ⟨h, h'⟩)
      · left; refine ⟨h, ?_⟩
        have hc := h.1; rw [h', Nat.coprime_self] at hc
        ext <;> simp <;> omega
      · exact Or.inr (Or.inr ⟨h, h'⟩)
    · rintro (h | h | h) <;> exact h.1
  rw [split, card_union_of_disjoint, card_union_of_disjoint, add_assoc]
  · congr 1
    · split_ifs with h
      · rw [card_eq_one]; refine ⟨(1, 1), ?_⟩
        ext r; simp only [mem_filter, box, mem_product, mem_Icc, mem_singleton, hP]
        constructor
        · exact fun h => h.2.2
        · rintro rfl; simp; omega
      · rw [card_eq_zero]; ext r
        simp only [mem_filter, hP, notMem_empty, iff_false]
        rintro ⟨_, ⟨_, h2⟩, rfl⟩; simp at h2; omega
    · congr 1
      · apply card_nbij' (fun r => (r.1 - r.2, r.2)) (fun r => (r.1 + r.2, r.2))
        · intro r hr
          simp only [coe_filter, Set.mem_ofPred_eq, box, mem_product, mem_Icc, hP,
            and_assoc] at hr ⊢
          obtain ⟨a1, a2, b1, b2, c, d, f⟩ := hr
          refine ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩
          · exact (Nat.coprime_sub_self_left f.le).2 c
          · rw [ar1 x y _ _ f]; exact d
        · intro r hr
          simp only [coe_filter, Set.mem_ofPred_eq, box, mem_product, mem_Icc, hP,
            and_assoc] at hr ⊢
          obtain ⟨a1, a2, b1, b2, c, d⟩ := hr
          have : r.1 + r.2 ≤ m := by nlinarith
          refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, by omega⟩
          · rw [← Nat.coprime_add_self_left] at c; exact c
          · rw [← ar1 x y (r.1 + r.2) r.2 (by omega), Nat.add_sub_cancel]; exact d
        · intro r hr
          simp only [coe_filter, Set.mem_ofPred_eq] at hr
          ext <;> simp; omega
        · intro r hr; ext <;> simp
      · apply card_nbij' (fun r => (r.1, r.2 - r.1)) (fun r => (r.1, r.1 + r.2))
        · intro r hr
          simp only [coe_filter, Set.mem_ofPred_eq, box, mem_product, mem_Icc, hP,
            and_assoc] at hr ⊢
          obtain ⟨a1, a2, b1, b2, c, d, f⟩ := hr
          refine ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩
          · exact (Nat.coprime_sub_self_right f.le).2 c
          · rw [ar2 x y _ _ f]; exact d
        · intro r hr
          simp only [coe_filter, Set.mem_ofPred_eq, box, mem_product, mem_Icc, hP,
            and_assoc] at hr ⊢
          obtain ⟨a1, a2, b1, b2, c, d⟩ := hr
          have : r.1 + r.2 ≤ m := by nlinarith
          refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, by omega⟩
          · rw [← Nat.coprime_self_add_right] at c; exact c
          · rw [← ar2 x y r.1 (r.1 + r.2) (by omega), Nat.add_sub_cancel_left]; exact d
        · intro r hr
          simp only [coe_filter, Set.mem_ofPred_eq] at hr
          ext <;> simp; omega
        · intro r hr; ext <;> simp
  · rw [disjoint_filter]; intro r _ h1 h2; omega
  · rw [disjoint_union_right, disjoint_filter, disjoint_filter]
    refine ⟨fun r _ h h' => ?_, fun r _ h h' => ?_⟩ <;> rw [h.2] at h' <;> simp at h'

lemma EV (m : ℕ) : ∀ d, ∀ x y : ℕ, 1 ≤ x → 1 ≤ y → m + 1 - (x + y) = d →
    E m (x, y) = V m (x, y) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro x y hx hy hd
    by_cases hb : m < x + y
    · classical
      have h1 : E m (x, y) = 0 := by
        unfold E; rw [card_eq_zero, filter_eq_empty_iff]
        intro k hk hR
        have := R_sum hR; simp at hk this; omega
      have h2 : V m (x, y) = 0 := by
        unfold V; rw [card_eq_zero, filter_eq_empty_iff]
        rintro r hr ⟨_, h⟩
        simp only [box, mem_product, mem_Icc] at hr
        dsimp only at h
        nlinarith
      rw [h1, h2]
    · rw [E_rec m x y hx hy, V_rec m x y hx hy,
        ih (m + 1 - (x + y + y)) (by omega) (x + y) y (by omega) hy rfl,
        ih (m + 1 - (x + (x + y))) (by omega) x (x + y) hx (by omega) rfl]
      ring

lemma sumT (m : ℕ) : ∑ k ∈ Icc 1 (m - 1), T (m - k) k = ∑ q ∈ box m, V m q := by
  classical
  have h1 : ∀ k ∈ Icc 1 (m - 1), T (m - k) k =
      ∑ q ∈ box m, if R (m - k, k) q then 1 else 0 := by
    intro k hk
    simp only [mem_Icc] at hk
    rw [T_orb m m (m - k, k) (by dsimp only; omega) (by dsimp only; omega)
      (by dsimp only; omega) le_rfl, orb, card_filter]
  rw [sum_congr rfl h1, sum_comm]
  apply sum_congr rfl
  intro q hq
  simp only [box, mem_product, mem_Icc] at hq
  rw [← EV m _ q.1 q.2 hq.1.1 hq.2.1 rfl, E, card_filter]

/-- The parent's lemma, copied. -/
theorem Cpar k l : tau (k*l) = #{p ∈ k.divisors ×ˢ l.divisors | (k/p.1).gcd p.2 = 1} := by
  apply card_nbij' (fun z => (z.gcd k, z/z.gcd k)) (fun p => p.1*p.2) <;> intro z h <;> simp at h ⊢
  · have g := z.gcd_pos_of_pos_right (Nat.pos_of_ne_zero h.2.1)
    simp [h, z.gcd_dvd_right, Nat.gcd_comm (k/_), Nat.coprime_div_gcd_div_gcd g,
      Nat.div_dvd_iff_dvd_mul (z.gcd_dvd_left k) g, Nat.dvd_gcd_mul_iff_dvd_mul]
  · simp [h, mul_dvd_mul]
  · simp [Nat.mul_div_cancel', Nat.gcd_dvd_left]
  · obtain ⟨x, y⟩ := z
    obtain ⟨⟨⟨⟨p, rfl⟩, h⟩, i⟩, j⟩ := h
    simp_all [Nat.gcd_mul_left, Nat.gcd_comm]

lemma tauC (k l : ℕ) :
    tau (k * l) = #{p ∈ k.divisors ×ˢ l.divisors | Nat.Coprime p.1 p.2} := by
  rw [Cpar]
  apply card_nbij' (fun p => (k / p.1, p.2)) (fun p => (k / p.1, p.2))
  · intro p hp
    simp only [coe_filter, mem_product, Nat.mem_divisors, Set.mem_ofPred_eq] at hp ⊢
    exact ⟨⟨⟨Nat.div_dvd_of_dvd hp.1.1.1, hp.1.1.2⟩, hp.1.2⟩, hp.2⟩
  · intro p hp
    simp only [coe_filter, mem_product, Nat.mem_divisors, Set.mem_ofPred_eq] at hp ⊢
    refine ⟨⟨⟨Nat.div_dvd_of_dvd hp.1.1.1, hp.1.1.2⟩, hp.1.2⟩, ?_⟩
    rw [Nat.div_div_self hp.1.1.1 hp.1.1.2]; exact hp.2
  · intro p hp
    simp only [coe_filter, mem_product, Nat.mem_divisors, Set.mem_ofPred_eq] at hp
    ext
    · exact Nat.div_div_self hp.1.1.1 hp.1.1.2
    · rfl
  · intro p hp
    simp only [coe_filter, mem_product, Nat.mem_divisors, Set.mem_ofPred_eq] at hp
    ext
    · exact Nat.div_div_self hp.1.1.1 hp.1.1.2
    · rfl

lemma sumV (m : ℕ) : ∑ q ∈ box m, V m q = ∑ j ∈ Icc 1 (m - 1), tau (j * (m - j)) := by
  classical
  simp only [V, tauC]
  rw [← card_sigma, ← card_sigma]
  apply card_nbij' (fun s => ⟨s.1.1 * s.2.1, s.2⟩) (fun s => ⟨(s.1 / s.2.1, (m - s.1) / s.2.2), s.2⟩)
  · rintro ⟨q, r⟩ h
    simp only [coe_sigma, Set.mem_sigma_iff, coe_filter, box, mem_product, mem_Icc,
      Set.mem_ofPred_eq, mem_coe, Nat.mem_divisors] at h ⊢
    obtain ⟨⟨⟨a1, a2⟩, b1, b2⟩, ⟨⟨c1, c2⟩, d1, d2⟩, f, g⟩ := h
    have h3 : 1 ≤ q.1 * r.1 := Nat.one_le_iff_ne_zero.2 (by positivity)
    have h4 : 1 ≤ q.2 * r.2 := Nat.one_le_iff_ne_zero.2 (by positivity)
    refine ⟨⟨by omega, by omega⟩, ⟨⟨Dvd.intro_left _ rfl, by omega⟩,
      ⟨⟨q.2, by rw [show m - q.1 * r.1 = q.2 * r.2 by omega, mul_comm]⟩, by omega⟩⟩, f⟩
  · rintro ⟨j, r⟩ h
    simp only [coe_sigma, Set.mem_sigma_iff, coe_filter, box, mem_product, mem_Icc,
      Set.mem_ofPred_eq, mem_coe, Nat.mem_divisors] at h ⊢
    obtain ⟨⟨a1, a2⟩, ⟨⟨c1, c2⟩, d1, d2⟩, f⟩ := h
    have r1 := Nat.pos_of_dvd_of_pos c1 (by omega)
    have r2 := Nat.pos_of_dvd_of_pos d1 (by omega)
    have l1 := Nat.le_of_dvd (by omega) c1
    have l2 := Nat.le_of_dvd (by omega) d1
    have e1 := Nat.div_mul_cancel c1
    have e2 := Nat.div_mul_cancel d1
    have q1 : 1 ≤ j / r.1 := (Nat.one_le_div_iff r1).2 l1
    have q2 : 1 ≤ (m - j) / r.2 := (Nat.one_le_div_iff r2).2 l2
    have q3 : j / r.1 ≤ m := (Nat.div_le_self _ _).trans (by omega)
    have q4 : (m - j) / r.2 ≤ m := (Nat.div_le_self _ _).trans (by omega)
    repeat' apply And.intro
    all_goals omega
  · rintro ⟨q, r⟩ h
    simp only [coe_sigma, Set.mem_sigma_iff, coe_filter, box, mem_product, mem_Icc,
      Set.mem_ofPred_eq, mem_coe] at h
    obtain ⟨⟨⟨a1, a2⟩, b1, b2⟩, ⟨⟨c1, c2⟩, d1, d2⟩, f, g⟩ := h
    have : m - q.1 * r.1 = q.2 * r.2 := by omega
    simp only [this, Nat.mul_div_cancel _ (show 0 < r.1 by omega),
      Nat.mul_div_cancel _ (show 0 < r.2 by omega)]
  · rintro ⟨j, r⟩ h
    simp only [coe_sigma, Set.mem_sigma_iff, coe_filter, mem_product, mem_Icc,
      Set.mem_ofPred_eq, mem_coe, Nat.mem_divisors] at h
    simp only [Nat.div_mul_cancel h.2.1.1.1]

theorem luschny (n : ℕ) : a n = ∑ j ∈ Icc 1 n, tau (j * (n + 1 - j)) := by
  have := (sumT (n + 1)).trans (sumV (n + 1))
  simpa [a] using this

open PowerSeries in
lemma geomInv (n : ℕ) (hn : 1 ≤ n) :
    (X ^ n * (1 - X ^ n)⁻¹ : PowerSeries ℚ) =
      mk (fun k => if 0 < k ∧ n ∣ k then 1 else 0) := by
  have hG : (1 - X ^ n : PowerSeries ℚ)⁻¹ = mk (fun k => if n ∣ k then 1 else 0) := by
    rw [PowerSeries.inv_eq_iff_mul_eq_one (by simp [show n ≠ 0 by omega])]
    ext d
    rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', coeff_one, coeff_mk]
    by_cases h0 : d = 0
    · subst h0; simp; omega
    · rw [if_neg h0]
      by_cases hd : n ≤ d
      · rw [if_pos hd, coeff_mk]
        have : n ∣ d - n ↔ n ∣ d := by
          rw [Nat.dvd_sub_iff_left hd dvd_rfl]
        by_cases h : n ∣ d <;> simp [h, this]
      · rw [if_neg hd]
        have : ¬ n ∣ d := fun h => hd (Nat.le_of_dvd (by omega) h)
        simp [this]
  rw [hG]
  ext k
  rw [coeff_X_pow_mul', coeff_mk, coeff_mk]
  by_cases hk : n ≤ k
  · rw [if_pos hk]
    have : n ∣ k - n ↔ n ∣ k := Nat.dvd_sub_iff_left hk dvd_rfl
    by_cases h : n ∣ k <;> simp [h, this] <;> omega
  · rw [if_neg hk]
    have : ¬ (0 < k ∧ n ∣ k) := fun h => hk (Nat.le_of_dvd h.1 h.2)
    simp [this]

open PowerSeries in
lemma lam (c : ℕ → ℚ) :
    HasSum (fun k : ℕ => (C (c (k + 1)) * X ^ (k + 1) * (1 - X ^ (k + 1))⁻¹ : PowerSeries ℚ))
      (mk fun N => ∑ d ∈ N.divisors, c d) := by
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]
  intro N
  have hterm : ∀ k : ℕ, coeff N (C (c (k + 1)) * X ^ (k + 1) * (1 - X ^ (k + 1))⁻¹ :
      PowerSeries ℚ) = if 0 < N ∧ (k + 1) ∣ N then c (k + 1) else 0 := by
    intro k
    rw [mul_assoc, geomInv (k + 1) (by omega), coeff_C_mul, coeff_mk]
    split_ifs <;> simp
  simp only [hterm]
  rw [coeff_mk]
  have hs : ∑ d ∈ N.divisors, c d =
      ∑ k ∈ range N, if 0 < N ∧ (k + 1) ∣ N then c (k + 1) else 0 := by
    rw [Nat.divisors, sum_filter, sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel]
    apply sum_congr rfl
    intro k hk
    simp only [mem_range] at hk
    rw [add_comm 1 k]
    by_cases h : (k + 1) ∣ N <;> simp [h] <;> omega
  rw [hs]
  apply hasSum_sum_of_ne_finset_zero
  intro k hk
  simp only [mem_range, not_lt] at hk
  rw [if_neg]
  rintro ⟨h0, hd⟩
  have := Nat.le_of_dvd h0 hd
  omega

section parent
open Nat
/-- The parent's proof from upstream main, copied with the statement written out. -/
theorem parent_main : ∀ n : ℕ, 2 ≤ n →
    (∑ k ∈ Icc 1 n, tau k * tau (n - k)) =
      ∑ d ∈ n.divisors, ∑ k ∈ Icc 1 d, tau (k * (d - k)) := by
  intro n h
  simp_rw [Cpar, tau, ← card_product]
  rw [← card_sigma, ← sum_div_divisors, card_eq_sum_card_fiberwise (f := fun p => (p.1/p.2.1).gcd p.2.2) (t := n.divisors)]
  · refine sum_congr rfl fun g h => ?_
    simp at h
    obtain ⟨⟨d, rfl⟩, h⟩ := h
    have : 0 < g := by grind
    rw [← card_sigma, Nat.mul_div_cancel_left _ this]
    symm
    apply card_nbij (fun p => ⟨g*p.1, p.2.1, g*p.2.2⟩)
    · rintro ⟨k, x, y⟩ h
      simp at *
      have j := mul_pos this h.1.1
      simp [h, this, ← Nat.mul_sub, gcd_mul_left, Nat.mul_div_assoc, mul_dvd_mul_left]
      grind
    · rintro ⟨k, x, y⟩ _ ⟨k, x, y⟩ _
      simp [this.ne']
    · rintro ⟨k, x, y⟩ h
      simp at *
      obtain ⟨⟨a, ⟨⟨p, rfl⟩, b⟩, e, f⟩, i⟩ := h
      rw [Nat.mul_div_cancel_left _ (by grind)] at i
      obtain ⟨⟨p, rfl⟩, y, rfl⟩ := Nat.dvd_gcd_iff.1 i.symm.dvd
      rw [mul_left_comm, ← Nat.mul_sub] at *
      simp_all [gcd_mul_left, Nat.mul_dvd_mul_iff_left this, one_le_iff_ne_zero]
  · rintro ⟨k, x, y⟩ h
    simp at *
    exact ⟨(dvd_sub_iff_left h.1.2 ((Nat.gcd_dvd_left ..).trans (div_dvd_of_dvd h.2.1.1))).1 ((Nat.gcd_dvd_right ..).trans h.2.2.1), by grind⟩
end parent

lemma sum_Icc_one (N : ℕ) (f : ℕ → ℕ) : ∑ k ∈ Icc 1 N, f k = ∑ k ∈ range N, f (k + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]

lemma bala (n : ℕ) :
    ∑ d ∈ n.divisors, a (d - 1) = ∑ d ∈ n.divisors, ∑ k ∈ Icc 1 d, tau (k * (d - k)) := by
  apply sum_congr rfl
  intro d hd
  have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  rw [Nat.add_sub_cancel, luschny, sum_Icc_succ_top (by omega)]
  simp only [Nat.sub_self, mul_zero]
  rw [show tau 0 = 0 by simp [tau], add_zero]

lemma conv (N : ℕ) :
    ∑ p ∈ HasAntidiagonal.antidiagonal N, tau p.1 * tau p.2 = ∑ d ∈ N.divisors, a (d - 1) := by
  rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rcases lt_or_ge N 2 with h | h
  · interval_cases N <;> simp [tau, a, sum_range_succ]
  · rw [← (parent_main N h).trans (bala N).symm, sum_range_succ', sum_Icc_one]
    simp [tau]

open PowerSeries in
lemma lambert :
    Summable (fun n : ℕ =>
        (X ^ (n + 1) * (1 - X ^ (n + 1))⁻¹ : PowerSeries ℚ)) ∧
      Summable (fun n : ℕ => (C (a (n + 1) : ℚ) * X ^ (n + 2) *
        (1 - X ^ (n + 2))⁻¹ : PowerSeries ℚ)) ∧
      (∑' n : ℕ,
          (X ^ (n + 1) * (1 - X ^ (n + 1))⁻¹ : PowerSeries ℚ)) ^ 2 =
        ∑' n : ℕ, (C (a (n + 1) : ℚ) * X ^ (n + 2) *
          (1 - X ^ (n + 2))⁻¹ : PowerSeries ℚ) := by
  have hA := lam (fun _ => 1)
  simp only [map_one, one_mul] at hA
  have hB0 := lam (fun d => (a (d - 1) : ℚ))
  have ha0 : a 0 = 0 := by simp [a]
  have hB := (hasSum_nat_add_iff' 1).2 hB0
  simp only [range_one, sum_singleton, zero_add, ha0, Nat.cast_zero, map_zero,
    zero_mul, sub_zero, Nat.add_sub_cancel] at hB
  have hB' : HasSum (fun n : ℕ => (C (a (n + 1) : ℚ) * X ^ (n + 2) *
        (1 - X ^ (n + 2))⁻¹ : PowerSeries ℚ))
      (mk fun N => ∑ d ∈ N.divisors, (a (d - 1) : ℚ)) := by
    convert hB using 1
  refine ⟨hA.summable, hB'.summable, ?_⟩
  rw [hA.tsum_eq, hB'.tsum_eq]
  ext N
  rw [pow_two, coeff_mul, coeff_mk]
  simp only [coeff_mk, sum_const, nsmul_eq_mul, mul_one]
  have := conv N
  simp only [tau] at this
  exact_mod_cast this

end A072031c2

theorem OMA.solution : type_of% @OMA.S_oeis_a072031_c2.main := by
  exact ⟨A072031c2.parent_main, fun n _ => A072031c2.luschny n,
    fun n hn => (A072031c2.parent_main n hn).trans (A072031c2.bala n).symm, A072031c2.lambert⟩
