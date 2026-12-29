import OMAStatements.S_oeis_a183978_c2
import Mathlib

namespace OMA.P_oeis_a183978_c2
open OMA.S_oeis_a183978_c2

/-- Row sum. -/
def rs (r : Fin 2 → Bool) : ℕ := (r 0).toNat + (r 1).toNat

lemma rs_le (r : Fin 2 → Bool) : rs r ≤ 2 := by
  unfold rs; cases r 0 <;> cases r 1 <;> simp

lemma sub_eq {n : ℕ} (A : Fin (n + 1) → Fin 2 → Bool) (i : Fin n) (j : Fin 1) :
    subblockSum A i j = rs (A i.castSucc) + rs (A i.succ) := by
  have hj : j = 0 := Subsingleton.elim _ _
  subst hj
  unfold subblockSum rs
  exact add_assoc _ _ _

/-- The pattern of row sums: `p` on even rows, `q` on odd rows. -/
def pat (p q k : ℕ) : ℕ := if k % 2 = 0 then p else q

lemma valid_iff (m : ℕ) (A : Fin (m + 2) → Fin 2 → Bool) :
    isValid (m + 1) A ↔ ∀ i : Fin (m + 2), rs (A i) = pat (rs (A 0)) (rs (A 1)) i.val := by
  constructor
  · rintro ⟨s, hs⟩
    have key : ∀ (k : ℕ) (h0 : k < m + 2) (h1 : k + 1 < m + 2),
        rs (A ⟨k, h0⟩) + rs (A ⟨k + 1, h1⟩) = s := by
      intro k h0 h1
      have := hs ⟨k, by omega⟩ 0
      rw [sub_eq] at this
      exact this
    have main : ∀ k : ℕ, ∀ hk : k < m + 2,
        rs (A ⟨k, hk⟩) = pat (rs (A 0)) (rs (A 1)) k := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro hk
        match k, ih, hk with
        | 0, _, _ => rfl
        | 1, _, _ => rfl
        | k + 2, ih, hk =>
          have hk0 : k < m + 2 := by omega
          have hk1 : k + 1 < m + 2 := by omega
          have h1 : rs (A ⟨k, hk0⟩) + rs (A ⟨k + 1, hk1⟩) = s := key k hk0 hk1
          have h2 : rs (A ⟨k + 1, hk1⟩) + rs (A ⟨k + 2, hk⟩) = s := key (k + 1) hk1 hk
          have h3 : rs (A ⟨k, hk0⟩) = pat (rs (A 0)) (rs (A 1)) k := ih k (by omega) hk0
          have e : pat (rs (A 0)) (rs (A 1)) (k + 2) = pat (rs (A 0)) (rs (A 1)) k := by
            unfold pat; rw [Nat.add_mod_right]
          have hg : rs (A ⟨k + 2, hk⟩) = rs (A ⟨k, hk0⟩) := by omega
          rw [hg, h3, e]
    intro i
    exact main i.val i.isLt
  · intro h
    refine ⟨rs (A 0) + rs (A 1), ?_⟩
    intro i j
    rw [sub_eq, h i.castSucc, h i.succ]
    simp only [Fin.val_castSucc, Fin.val_succ]
    unfold pat
    rcases Nat.mod_two_eq_zero_or_one i.val with h0 | h0
    · rw [if_pos h0, if_neg (by omega)]
    · rw [if_neg (by omega), if_pos (by omega)]; ring

/-- Number of rows with a given sum. -/
def w (s : ℕ) : ℕ := (Finset.univ.filter (fun r : Fin 2 → Bool => rs r = s)).card

lemma w0 : w 0 = 1 := by decide
lemma w1 : w 1 = 2 := by decide
lemma w2 : w 2 = 1 := by decide

lemma prod_pat (x y : ℕ) : ∀ N : ℕ,
    ∏ i ∈ Finset.range N, (if i % 2 = 0 then x else y) = x ^ ((N + 1) / 2) * y ^ (N / 2) := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_range_succ, ih]
    rcases Nat.mod_two_eq_zero_or_one N with h | h
    · rw [if_pos h, show (N + 1 + 1) / 2 = (N + 1) / 2 + 1 by omega, show (N + 1) / 2 = N / 2 by omega]
      ring
    · rw [if_neg (by omega), show (N + 1 + 1) / 2 = (N + 1) / 2 by omega,
        show (N + 1) / 2 = N / 2 + 1 by omega]
      ring

/-- Arrays with prescribed row sums. -/
lemma card_fiber (m p q : ℕ) :
    (Finset.univ.filter (fun A : Fin (m + 2) → Fin 2 → Bool =>
      ∀ i : Fin (m + 2), rs (A i) = pat p q i.val)).card
      = w p ^ ((m + 3) / 2) * w q ^ ((m + 2) / 2) := by
  have h : (Finset.univ.filter (fun A : Fin (m + 2) → Fin 2 → Bool =>
      ∀ i : Fin (m + 2), rs (A i) = pat p q i.val))
      = Fintype.piFinset (fun i : Fin (m + 2) =>
          Finset.univ.filter (fun r : Fin 2 → Bool => rs r = pat p q i.val)) := by
    ext A
    simp [Fintype.mem_piFinset]
  rw [h, Fintype.card_piFinset]
  have h2 : ∀ i : Fin (m + 2),
      (Finset.univ.filter (fun r : Fin 2 → Bool => rs r = pat p q i.val)).card
        = (fun k : ℕ => if k % 2 = 0 then w p else w q) i.val := by
    intro i
    unfold pat w
    by_cases hh : i.val % 2 = 0
    · simp only [hh, if_true]
    · simp only [hh, if_false]
  rw [Finset.prod_congr rfl (fun i _ => h2 i),
    Fin.prod_univ_eq_prod_range (fun k : ℕ => if k % 2 = 0 then w p else w q) (m + 2), prod_pat]

lemma card_valid (m : ℕ) :
    Nat.card {A : Fin (m + 2) → Fin 2 → Bool // isValid (m + 1) A}
      = (2 ^ ((m + 3) / 2) + 2) * (2 ^ ((m + 2) / 2) + 2) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hmaps : ∀ A ∈ Finset.univ.filter (fun A : Fin (m + 2) → Fin 2 → Bool => isValid (m + 1) A),
      (rs (A 0), rs (A 1)) ∈ Finset.range 3 ×ˢ Finset.range 3 := by
    intro A _
    have := rs_le (A 0); have := rs_le (A 1)
    simp only [Finset.mem_product, Finset.mem_range]; omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hf : ∀ pq ∈ Finset.range 3 ×ˢ Finset.range 3,
      ((Finset.univ.filter (fun A : Fin (m + 2) → Fin 2 → Bool => isValid (m + 1) A)).filter
        (fun A => (rs (A 0), rs (A 1)) = pq)).card
        = w pq.1 ^ ((m + 3) / 2) * w pq.2 ^ ((m + 2) / 2) := by
    rintro ⟨p, q⟩ _
    rw [← card_fiber m p q]
    congr 1
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨hv, hp, hq⟩
      have := (valid_iff m A).1 hv
      rw [hp, hq] at this
      exact this
    · intro h
      have hp : rs (A 0) = p := by have := h 0; simpa [pat] using this
      have hq : rs (A 1) = q := by have := h 1; simpa [pat] using this
      refine ⟨(valid_iff m A).2 ?_, hp, hq⟩
      rw [hp, hq]; exact h
  rw [Finset.sum_congr rfl hf, Finset.sum_product]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, w0, w1, w2, one_pow, zero_add]
  ring

lemma ceil_half (m : ℕ) : ⌈(m : ℚ) / 2⌉₊ = (m + 1) / 2 := by
  rcases Nat.even_or_odd' m with ⟨t, rfl | rfl⟩
  · rw [show ((2 * t : ℕ) : ℚ) / 2 = (t : ℚ) by push_cast; ring, Nat.ceil_natCast]; omega
  · rw [show (2 * t + 1 + 1) / 2 = t + 1 by omega, Nat.ceil_eq_iff (by omega)]
    push_cast
    constructor <;> linarith

lemma floor_half (m : ℕ) : ⌊(m : ℚ) / 2⌋₊ = m / 2 := by
  have := Nat.floor_div_eq_div (K := ℚ) m 2
  simpa using this

theorem main' :
    ∀ n : ℕ, 1 ≤ n →
      a n = (2 ^ ⌈((n : ℚ) - 1) / 2⌉₊ + 1) * (2 ^ ⌊((n : ℚ) - 1) / 2⌋₊ + 1) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [show (((m + 1 : ℕ) : ℚ) - 1) = (m : ℚ) by push_cast; ring, ceil_half, floor_half]
  unfold a
  rw [card_valid]
  have e1 : (m + 3) / 2 = (m + 1) / 2 + 1 := by omega
  have e2 : (m + 2) / 2 = m / 2 + 1 := by omega
  rw [e1, e2, pow_succ, pow_succ,
    show (2 ^ ((m + 1) / 2) * 2 + 2) * (2 ^ (m / 2) * 2 + 2)
      = 4 * ((2 ^ ((m + 1) / 2) + 1) * (2 ^ (m / 2) + 1)) by ring,
    Nat.mul_div_cancel_left _ (by norm_num)]

end OMA.P_oeis_a183978_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a183978_c2.main :=
  OMA.P_oeis_a183978_c2.main'
