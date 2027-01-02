import OMAStatements.S_oeis_a211480_c2
import Mathlib

-- Problem A211480, the conjectures of Beck, Barker and Etienne in full.
-- Credit @pankajarm. The proof of part (i), lemma a_eq below, is copied from upstream main
-- proofs/oeis-a211480.lean (credit @bnb9001, shorter proof @micmor624).

open Finset OMA.S_oeis_a211480_c2

namespace W211480


def P (m : ℕ) : Finset (ℕ × ℕ × ℕ) := (Icc 1 m ×ˢ Icc 1 m ×ˢ Icc 1 m).filter
    (fun t => t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.1 + t.2.1 + t.2.2 = m)

def shiftf (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (t.1 + 1, t.2.1 + 1, t.2.2 + 1)

def shift : ℕ × ℕ × ℕ ↪ ℕ × ℕ × ℕ :=
  ⟨shiftf, by
    rintro ⟨a, b, c⟩ ⟨d, e, f⟩ h; simp only [shiftf, Prod.mk.injEq] at h ⊢; omega⟩

lemma coe_shift : ⇑shift = shiftf := rfl

def onef (m b : ℕ) : ℕ × ℕ × ℕ := (1, b, m + 2 - b)

def onee (m : ℕ) : ℕ ↪ ℕ × ℕ × ℕ :=
  ⟨onef m, by intro x y h; simp only [onef, Prod.mk.injEq] at h; exact h.2.1⟩

lemma coe_onee (m : ℕ) : ⇑(onee m) = onef m := rfl

def ones (m : ℕ) : Finset (ℕ × ℕ × ℕ) := (Icc 1 ((m + 2) / 2)).map (onee m)

lemma P_succ (m : ℕ) : P (m + 3) = (P m).map shift ∪ ones m := by
  ext ⟨x, y, z⟩
  simp [P, ones, coe_shift, coe_onee, shiftf, onef]
  constructor
  · intro h
    by_cases hx : x = 1
    · right; omega
    · left; exact ⟨x - 1, y - 1, z - 1, by omega⟩
  · rintro (⟨a, b, c, h⟩ | h) <;> omega

lemma disj (m : ℕ) : Disjoint ((P m).map shift) (ones m) := by
  rw [Finset.disjoint_left]
  rintro ⟨x, y, z⟩ h1 h2
  simp [P, ones, coe_shift, coe_onee, shiftf, onef] at h1 h2
  obtain ⟨a, b, c, h⟩ := h1
  omega

lemma p3_succ (m : ℕ) : p3 (m + 3) = p3 m + (m + 2) / 2 := by
  have : p3 (m + 3) = (P (m + 3)).card := rfl
  rw [this, P_succ, card_union_of_disjoint (disj m), card_map, ones, card_map,
    Nat.card_Icc]
  rfl

lemma a_eq : ∀ n : ℕ, a n = p3 (4 * n + 2) := by
  intro n
  let encode (v : ℤ × ℤ × ℤ) :=
    let d := v.2.1 + v.2.2
    let r := (if d ≤ 0 then 1 - 2*d else 2*d).toNat
    let s := r + (n + min v.1 v.2.1).toNat
    (r, s, 4*n + 2 - r - s)
  let decode (v : ℕ × ℕ × ℕ) : ℤ × ℤ × ℤ :=
    let m := (v.2.1 : ℤ) - v.1 - n
    let k : ℤ := (v.1 / 2 : ℕ)
    if v.1 % 2 = 1 then (m + 3*k + 1, m, -m - k)
    else (m, m + 3*k - 1, 1 - m - 2*k)
  unfold a p3
  apply card_bij' (fun v _ => encode v) (fun v _ => decode v)
  all_goals
    rintro ⟨x, y, z⟩ h
    simp only [encode, decode, mem_filter, mem_product, mem_Icc, Prod.mk.injEq] at *
    split_ifs <;> try simp only [Prod.mk.injEq] at *
  all_goals omega

lemma a_step (n : ℕ) : a (n + 3) = a n + 8 * n + 16 := by
  rw [a_eq, a_eq, show 4 * (n + 3) + 2 = (4 * n + 2) + 3 + 3 + 3 + 3 by ring,
    p3_succ, p3_succ, p3_succ, p3_succ]
  omega

lemma p3_0 : p3 0 = 0 := by decide
lemma p3_1 : p3 1 = 0 := by decide
lemma p3_2 : p3 2 = 0 := by decide


lemma a0 : a 0 = 0 := by rw [a_eq]; exact p3_2
lemma a1 : a 1 = 3 := by
  rw [a_eq, show 4 * 1 + 2 = 0 + 3 + 3 by rfl, p3_succ, p3_succ, p3_0]
lemma a2 : a 2 = 8 := by
  rw [a_eq, show 4 * 2 + 2 = 1 + 3 + 3 + 3 by rfl, p3_succ, p3_succ, p3_succ, p3_1]

lemma closed (q : ℕ) : a (3 * q) = 12 * q ^ 2 + 4 * q ∧ a (3 * q + 1) = 12 * q ^ 2 + 12 * q + 3 ∧
    a (3 * q + 2) = 12 * q ^ 2 + 20 * q + 8 := by
  induction q with
  | zero => simp [a0, a1, a2]
  | succ q ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · rw [show 3 * (q + 1) = 3 * q + 3 by ring, a_step, h0]; ring
    · rw [show 3 * (q + 1) + 1 = (3 * q + 1) + 3 by ring, a_step, h1]; ring
    · rw [show 3 * (q + 1) + 2 = (3 * q + 2) + 3 by ring, a_step, h2]; ring

lemma floor_form (k : ℕ) (hk : 1 ≤ k) : b k = (2 * k - 1) ^ 2 / 3 := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 3 ∧ k = 3 * q + r := ⟨k / 3, k % 3, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod k 3).symm⟩
  unfold b
  interval_cases r
  · obtain ⟨q, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    rw [if_neg (by omega), show 3 * (q + 1) + 0 - 1 = 3 * q + 2 by omega, (closed q).2.2,
      show 2 * (3 * (q + 1) + 0) - 1 = 6 * q + 5 by omega,
      show (6 * q + 5) ^ 2 = 1 + 3 * (12 * q ^ 2 + 20 * q + 8) by ring,
      Nat.add_mul_div_left _ _ (by norm_num)]
    simp
  · rw [if_neg (by omega), show 3 * q + 1 - 1 = 3 * q by omega, (closed q).1,
      show 2 * (3 * q + 1) - 1 = 6 * q + 1 by omega,
      show (6 * q + 1) ^ 2 = 1 + 3 * (12 * q ^ 2 + 4 * q) by ring,
      Nat.add_mul_div_left _ _ (by norm_num)]
    simp
  · rw [if_neg (by omega), show 3 * q + 2 - 1 = 3 * q + 1 by omega, (closed q).2.1,
      show 2 * (3 * q + 2) - 1 = 6 * q + 3 by omega,
      show (6 * q + 3) ^ 2 = 0 + 3 * (12 * q ^ 2 + 12 * q + 3) by ring,
      Nat.add_mul_div_left _ _ (by norm_num)]
    simp

lemma etienne_form (k : ℕ) (hk : 1 ≤ k) : (b k : ℚ) = etienne k := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 3 ∧ k = 3 * q + r := ⟨k / 3, k % 3, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod k 3).symm⟩
  unfold b etienne
  interval_cases r
  · obtain ⟨q, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    rw [if_neg (by omega), show 3 * (q + 1) + 0 - 1 = 3 * q + 2 by omega, (closed q).2.2,
      show (3 * (q + 1) + 0) / 3 = q + 1 by omega,
      show 3 * (q + 1) + 0 + 2 - (3 * (q + 1) + 0 + 2) / 3 = 2 * (q + 2) by omega, pow_mul]
    push_cast; ring
  · rw [if_neg (by omega), show 3 * q + 1 - 1 = 3 * q by omega, (closed q).1,
      show (3 * q + 1) / 3 = q by omega,
      show 3 * q + 1 + 2 - (3 * q + 1 + 2) / 3 = 2 * (q + 1) by omega, pow_mul]
    push_cast; ring
  · rw [if_neg (by omega), show 3 * q + 2 - 1 = 3 * q + 1 by omega, (closed q).2.1,
      show (3 * q + 2) / 3 = q by omega,
      show 3 * q + 2 + 2 - (3 * q + 2 + 2) / 3 = 2 * (q + 1) + 1 by omega, pow_succ (-1 : ℚ), pow_mul]
    push_cast; ring

lemma recur (k : ℕ) (hk : 5 ≤ k) : (b k : ℤ) = 2 * b (k - 1) - b (k - 2) + b (k - 3) - 2 * b (k - 4) + b (k - 5) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 5 := ⟨k - 5, by omega⟩
  rcases j with _ | i
  · simp [b, a0, a1, a2]
    rw [show (4 : ℕ) = 1 + 3 by rfl, a_step, show (3 : ℕ) = 0 + 3 by rfl, a_step, a0, a1]; norm_num
  · have h1 := a_step i
    have h2 : a (i + 4) = a (i + 1) + 8 * (i + 1) + 16 := a_step (i + 1)
    have h3 : a (i + 5) = a (i + 2) + 8 * (i + 2) + 16 := a_step (i + 2)
    simp only [b, show i + 1 + 5 - 1 - 1 = i + 4 by omega]
    simp
    omega


open PowerSeries

lemma gf : PowerSeries.mk (fun k => (b k : ℚ)) =
    X ^ 2 * (3 + 2 * X + 3 * X ^ 2) * ((1 - X) ^ 3 * (1 + X + X ^ 2))⁻¹ := by
  rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
  have hD : ((1 - X) ^ 3 * (1 + X + X ^ 2) : PowerSeries ℚ) =
      1 - 2 * X + X ^ 2 - X ^ 3 + 2 * X ^ 4 - X ^ 5 := by ring
  have h2 : (C (2 : ℚ) : PowerSeries ℚ) = 2 := map_ofNat C 2
  have h3 : (C (3 : ℚ) : PowerSeries ℚ) = 3 := map_ofNat C 3
  set f := PowerSeries.mk (fun k => (b k : ℚ)) with hf
  have e1 : f * ((1 - X) ^ 3 * (1 + X + X ^ 2)) = f - C (2 : ℚ) * (f * X ^ 1) + f * X ^ 2
      - f * X ^ 3 + C (2 : ℚ) * (f * X ^ 4) - f * X ^ 5 := by rw [hD, h2]; ring
  have e2 : (X ^ 2 * (3 + 2 * X + 3 * X ^ 2) : PowerSeries ℚ) =
      C (3 : ℚ) * X ^ 2 + C (2 : ℚ) * X ^ 3 + C (3 : ℚ) * X ^ 4 := by rw [h2, h3]; ring
  rw [e1, e2]
  ext n
  have key : ∀ m : ℕ, (b (m + 5) : ℚ) = 2 * b (m + 4) - b (m + 3) + b (m + 2) - 2 * b (m + 1) + b m := by
    intro m
    have := recur (m + 5) (by omega)
    simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega,
      show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega] at this
    exact_mod_cast this
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', coeff_X_pow, hf, coeff_mk]
  rcases n with _ | _ | _ | _ | _ | m
  · simp [b]
  · simp [b, a0]
  · simp [b, a0, a1]
  · simp [b, a0, a1, a2]; norm_num
  · simp [b, a0, a1, a2]
    rw [show (3 : ℕ) = 0 + 3 by rfl, a_step, a0]; norm_num
  · simp only [show m + 1 + 1 + 1 + 1 + 1 = m + 5 by ring]
    simp only [show 1 ≤ m + 5 by omega, show 2 ≤ m + 5 by omega, show 3 ≤ m + 5 by omega,
      show 4 ≤ m + 5 by omega, show 5 ≤ m + 5 by omega, if_true,
      show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega,
      show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
    rw [key m]
    simp
    ring


end W211480

theorem OMA.solution : type_of% @OMA.S_oeis_a211480_c2.main :=
  ⟨W211480.a_eq, W211480.gf, W211480.recur,
    fun k hk => ⟨W211480.etienne_form k hk, W211480.floor_form k hk⟩⟩
