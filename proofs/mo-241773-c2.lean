import OMAStatements.S_mo_241773_c2
import Mathlib

namespace MO241773C2

lemma digsum_pos (p m : ℕ) (hp : 2 ≤ p) (hm : m ≠ 0) : 0 < (p.digits m).sum := by
  have hnil : p.digits m ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hm
  exact List.sum_pos_iff_exists_pos_nat.mpr
    ⟨_, List.getLast_mem hnil, Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero p hm)⟩

lemma digsum_pow (p : ℕ) (_hp : 2 ≤ p) : ∀ k : ℕ, (p.digits (p ^ k)).sum = 1
  | 0 => by
    rw [pow_zero, Nat.digits_of_lt p 1 one_ne_zero (by omega)]; simp
  | k + 1 => by
    have hpos : 0 < p ^ (k + 1) := pow_pos (by omega) _
    rw [Nat.digits_def' (by omega) hpos]
    have h1 : p ^ (k + 1) % p = 0 := by rw [pow_succ]; exact Nat.mul_mod_left _ _
    have h2 : p ^ (k + 1) / p = p ^ k := by rw [pow_succ]; exact Nat.mul_div_cancel _ (by omega)
    rw [h1, h2, List.sum_cons, digsum_pow p _hp k]

lemma digsum_one (p : ℕ) (hp : 2 ≤ p) : ∀ n : ℕ, (p.digits n).sum = 1 → ∃ k, n = p ^ k := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro h
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0; simp at h
    rw [Nat.digits_def' (by omega) hpos, List.sum_cons] at h
    have hlt : n / p < n := Nat.div_lt_self hpos (by omega)
    rcases Nat.eq_zero_or_pos (n % p) with hm | hm
    · rw [hm, zero_add] at h
      obtain ⟨k, hk⟩ := ih (n / p) hlt h
      refine ⟨k + 1, ?_⟩
      have := Nat.div_add_mod n p
      rw [hm, add_zero, hk] at this
      rw [pow_succ, ← this, mul_comm]
    · have hq : (p.digits (n / p)).sum = 0 := by omega
      have hq0 : n / p = 0 := by
        by_contra hne
        have := digsum_pos p (n / p) hp hne
        omega
      refine ⟨0, ?_⟩
      have := Nat.div_add_mod n p
      rw [hq0] at this
      have hm1 : n % p = 1 := by omega
      rw [pow_zero]; omega

lemma part1 (p : ℕ) (hp : p.Prime) (n : ℕ) (hn : 1 ≤ n) :
    (p - 1) * padicValNat p n.factorial ≤ n - 1 ∧
      ((p - 1) * padicValNat p n.factorial = n - 1 ↔ ∃ k : ℕ, n = p ^ k) := by
  have := Fact.mk hp
  have h2 := hp.two_le
  rw [sub_one_mul_padicValNat_factorial n]
  have hle := Nat.digit_sum_le p n
  have hpos := digsum_pos p n h2 (by omega)
  refine ⟨by omega, ?_, ?_⟩
  · intro h
    exact digsum_one p h2 n (by omega)
  · rintro ⟨k, rfl⟩
    have := digsum_pow p h2 k
    omega

lemma val_eq (p : ℕ) (hp : p.Prime) (n : ℕ) :
    padicValRat p ((p : ℚ) ^ n / (n.factorial : ℚ)) = (n : ℤ) - (padicValNat p n.factorial : ℤ) := by
  have := Fact.mk hp
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [padicValRat.div (pow_ne_zero _ hp0) (by exact_mod_cast n.factorial_ne_zero),
    padicValRat.pow (p : ℚ), padicValRat.self hp.one_lt, padicValRat.of_nat]
  ring

end MO241773C2

theorem OMA.solution : type_of% @OMA.S_mo_241773_c2.main := by
  refine ⟨MO241773C2.part1, ?_, ?_, ?_⟩
  · intro p hp n hn
    rw [MO241773C2.val_eq p hp n]
    have h := (MO241773C2.part1 p hp n hn).1
    have h2 := hp.two_le
    have : padicValNat p n.factorial ≤ n - 1 := by
      calc padicValNat p n.factorial ≤ (p - 1) * padicValNat p n.factorial :=
            Nat.le_mul_of_pos_left _ (by omega)
        _ ≤ n - 1 := h
    omega
  · intro p hp hp2 n hn
    rw [MO241773C2.val_eq p hp n]
    have h := (MO241773C2.part1 p hp n hn).1
    have h3 : 3 ≤ p := by have := hp.two_le; omega
    have : 2 * padicValNat p n.factorial ≤ (p - 1) * padicValNat p n.factorial :=
      Nat.mul_le_mul_right _ (by omega)
    constructor
    · intro hv; omega
    · rintro rfl; simp
  · intro n hn
    have hv := MO241773C2.val_eq 2 Nat.prime_two n
    rw [show ((2 : ℕ) : ℚ) = 2 by norm_num] at hv
    rw [hv]
    have h := MO241773C2.part1 2 Nat.prime_two n hn
    simp only [show (2 : ℕ) - 1 = 1 from rfl, one_mul] at h
    rw [← h.2]
    have := h.1
    constructor
    · intro hv; omega
    · intro hv; rw [hv]; omega
