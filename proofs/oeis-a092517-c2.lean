import OMAStatements.S_oeis_a092517_c2
import Mathlib

/-! Proof of oeis-a092517-c2. Part (i) is the proof on upstream main by @KoaOkano (PR #20325), copied with
renamed namespaces. Parts (ii) to (iv) reduce each equation to (x - a)(y - b) = n(n+1) and count its solutions
by the divisors of n(n+1), which are tau(n) * tau(n+1) in number since n and n+1 are coprime.


The admissible bases are exactly d+1 for positive divisors d of n(n+1).
For sufficiency we first write the square in its ordinary base expansion.
If x > 0, the number s of summands in that expansion satisfies s² < b*x.
Applying this to the quotient after removing the final digit of the square
leaves fewer than n+b summands. The congruence modulo b-1 then allows us
to split powers until exactly n+1 summands remain.
-/

namespace SquarePowerBasesC2

open OMA.S_oeis_a092517_c2

private def total (b : ℕ) (l : List ℕ) : ℕ := (l.map (fun e => b^e)).sum

private theorem total_cons (b e : ℕ) (l : List ℕ) :
    total b (e::l) = b^e + total b l := rfl

private theorem shift (b : ℕ) (l : List ℕ) : total b (l.map Nat.succ) = b * total b l := by
  induction l with
  | nil => simp [total]
  | cons x l ih => simp only [List.map_cons, total_cons, ih, pow_succ]; ring

private theorem digit (b r : ℕ) (l : List ℕ) :
    total b (List.replicate r 0 ++ l.map Nat.succ) = r + b * total b l := by
  have add (u v : List ℕ) : total b (u ++ v) = total b u + total b v := by simp [total]
  rw [add, shift]
  simp [total]

private theorem append_digit_bound {b s r : ℕ} (hr : r < b) :
    (s+r)^2 ≤ b*(s^2+r) := by
  have cross : 2*s ≤ s^2+1 := by cases s <;> nlinarith
  calc
    (s+r)^2 ≤ (r+1)*(s^2+r) := by nlinarith [Nat.mul_le_mul_left r cross]
    _ ≤ b*(s^2+r) := Nat.mul_le_mul_right _ hr

private theorem short (b : ℕ) (hb : 2 ≤ b) (x : ℕ) (hx : 0 < x) :
    ∃ l : List ℕ, total b l = x ∧ l.length^2 < b*x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases tiny : x < b
    · refine ⟨List.replicate x 0, by simp [total], ?_⟩
      simpa [pow_two] using Nat.mul_lt_mul_of_pos_right tiny hx
    · let q := x / b
      let r := x % b
      have hr : r < b := Nat.mod_lt _ (by omega)
      have hq : 0 < q := Nat.div_pos (by omega) (by omega)
      have decomp : r + b*q = x := Nat.mod_add_div x b
      obtain ⟨l, hl, small⟩ := ih q (Nat.div_lt_self hx hb) hq
      refine ⟨List.replicate r 0 ++ l.map Nat.succ, by rw [digit, hl, decomp], ?_⟩
      simp only [List.length_append, List.length_replicate, List.length_map]
      calc
        (r+l.length)^2 = (l.length+r)^2 := by rw [Nat.add_comm]
        _ ≤ b*(l.length^2+r) := append_digit_bound hr
        _ < b*(b*q+r) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        _ = b*x := by rw [Nat.add_comm (b*q), decomp]

private theorem total_mod (d : ℕ) (l : List ℕ) :
    l.length ≡ total (d+1) l [MOD d] := by
  have unit : 1 ≡ d+1 [MOD d] := (Nat.modEq_iff_dvd' (by omega)).2 (by simp)
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [List.length_cons, total_cons, Nat.add_comm l.length]
    simpa using (unit.pow e).add ih

private theorem split_power {b : ℕ} (hb : 2 ≤ b) (l : List ℕ) (h : l.length < total b l) :
    ∃ s : List ℕ, s.length = l.length + (b-1) ∧ total b s = total b l := by
  induction l with
  | nil => simp [total] at h
  | cons e l ih =>
    cases e with
    | zero =>
      rw [List.length_cons, total_cons, pow_zero] at h
      obtain ⟨s, hs, he⟩ := ih (by omega)
      exact ⟨0::s, by simp only [List.length_cons]; omega, by simp [total_cons, he]⟩
    | succ e =>
      refine ⟨List.replicate b e ++ l, by simp; omega, ?_⟩
      simp [total, pow_succ, mul_comm]

private theorem expand {d : ℕ} (hd : 0 < d) (j : ℕ) (l : List ℕ)
    (h : l.length+d*j ≤ total (d+1) l) :
    ∃ s : List ℕ, s.length = l.length+d*j ∧ total (d+1) s = total (d+1) l := by
  induction j generalizing l with
  | zero => exact ⟨l, by simp, rfl⟩
  | succ j ih =>
    rw [Nat.mul_succ] at h ⊢
    obtain ⟨t, ht, he⟩ := split_power (by omega : 2 ≤ d+1) l (by omega)
    obtain ⟨s, hs, hval⟩ := ih t (by omega)
    exact ⟨s, by omega, hval.trans he⟩

private theorem as_list (m b x : ℕ) :
    (∃ f : Fin m → ℕ, (∑ i, b^f i) = x) ↔
      ∃ l : List ℕ, l.length = m ∧ total b l = x := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨List.ofFn f, by simp, by simpa [total, List.map_ofFn, List.sum_ofFn, Function.comp_def] using hf⟩
  · rintro ⟨l, rfl, hx⟩
    refine ⟨l.get, ?_⟩
    simpa [total, List.map_ofFn, List.sum_ofFn, Function.comp_def] using
      (show total b (List.ofFn l.get) = x by simpa using hx)

private theorem eligible (n d : ℕ) (hn : 1 ≤ n) :
    IsValidBase n (d+1) ↔ d ∣ n*(n+1) := by
  let m := n+1
  have diff : m^2-m = n*(n+1) := by
    have : m^2 = m + n*(n+1) := by dsimp [m]; ring
    omega
  have large : m ≤ m^2 := by dsimp [m]; nlinarith
  change (0 < d+1 ∧ ∃ f : Fin m → ℕ, (∑ i, (d+1)^f i) = m^2) ↔ _
  rw [as_list]
  constructor
  · rintro ⟨_, l, hl, he⟩
    have h := total_mod d l
    rw [hl, he] at h
    simpa [diff] using (Nat.modEq_iff_dvd' large).mp h
  · intro hdvd
    have prodpos : 0 < n*(n+1) := by positivity
    have hd : 0 < d := Nat.pos_of_dvd_of_pos hdvd prodpos
    have dbound := Nat.le_of_dvd prodpos hdvd
    have base_le : d+1 ≤ m^2 := by omega
    have mod_square : m ≡ m^2 [MOD d] := (Nat.modEq_iff_dvd' large).2 (diff ▸ hdvd)
    let b := d+1
    let q := m^2 / b
    let r := m^2 % b
    have hr : r < b := Nat.mod_lt _ (by dsimp [b]; omega)
    have decomp : r+b*q = m^2 := Nat.mod_add_div _ _
    obtain ⟨l, hl, hs⟩ := short b (by dsimp [b]; omega) q (Nat.div_pos base_le (by omega))
    have lt_m : l.length < m := by
      by_contra! hc
      have := Nat.pow_le_pow_left hc 2
      omega
    let t := List.replicate r 0 ++ l.map Nat.succ
    have ht : t.length = r+l.length := by simp [t]
    have value : total (d+1) t = m^2 := by
      change total b (List.replicate r 0 ++ l.map Nat.succ) = _
      rw [digit, hl, decomp]
    have same := total_mod d t
    rw [value] at same
    have congruent := same.trans mod_square.symm
    have bound : t.length < m+d := by dsimp [b] at hr; omega
    have small : t.length ≤ m := by
      by_contra! longer
      have dv := (Nat.modEq_iff_dvd' longer.le).mp congruent.symm
      have := Nat.le_of_dvd (show 0 < t.length-m by omega) dv
      omega
    obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' small).mp congruent
    have size : t.length+d*j = m := by omega
    obtain ⟨s, hlen, hval⟩ := expand hd j t (by rw [size, value]; exact large)
    exact ⟨by omega, s, hlen.trans size, hval.trans value⟩

end SquarePowerBasesC2

open OMA.S_oeis_a092517_c2 SquarePowerBasesC2

theorem SquarePowerBasesC2.part1 : ∀ n : ℕ, 1 ≤ n →
      ({b : ℕ | IsValidBase n b}).ncard =
        (Nat.divisors n).card * (Nat.divisors (n + 1)).card := by
  intro n hn
  have pos : n*(n+1) ≠ 0 := by positivity
  have eq : {b : ℕ | IsValidBase n b} =
      ((n*(n+1)).divisors.image Nat.succ : Finset ℕ) := by
    ext b
    cases b with
    | zero => simp [IsValidBase]
    | succ d => simp [eligible n d hn, Nat.mem_divisors, pos]
  rw [eq, Set.ncard_coe_finset, Finset.card_image_of_injective _ Nat.succ_injective]
  exact (show n.Coprime (n+1) by simp).card_divisors_mul

namespace DivisorPairsC2

/-- Pairs `(x, y)` with `x > a`, `y > b` and `(x - a) * (y - b) = N` are counted by the divisors of `N`. -/
theorem key (a b N : ℕ) (hN : 0 < N) :
    ({p : ℕ × ℕ | a < p.1 ∧ b < p.2 ∧ (p.1 - a) * (p.2 - b) = N}).ncard = N.divisors.card := by
  have hset : {p : ℕ × ℕ | a < p.1 ∧ b < p.2 ∧ (p.1 - a) * (p.2 - b) = N} =
      ((N.divisors.image (fun d => (a + d, b + N / d)) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    ext ⟨x, y⟩
    simp only [Set.mem_setOf_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe,
      Nat.mem_divisors, Prod.mk.injEq]
    constructor
    · rintro ⟨hx, hy, he⟩
      refine ⟨x - a, ⟨⟨y - b, he.symm⟩, hN.ne'⟩, by omega, ?_⟩
      have hu : 0 < x - a := by omega
      rw [← he, Nat.mul_div_cancel_left _ hu]
      omega
    · rintro ⟨d, ⟨⟨e, he⟩, -⟩, rfl, rfl⟩
      have hd : 0 < d := by
        rcases Nat.eq_zero_or_pos d with h | h
        · subst h; omega
        · exact h
      have he0 : 0 < e := by
        rcases Nat.eq_zero_or_pos e with h | h
        · subst h; omega
        · exact h
      rw [he, Nat.mul_div_cancel_left _ hd]
      refine ⟨by omega, by omega, ?_⟩
      rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
  rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective]
  intro d₁ d₂ h
  simp only [Prod.mk.injEq] at h
  omega

theorem chandler (n : ℕ) :
    (Nat.divisors (n * (n + 1))).card = (Nat.divisors n).card * (Nat.divisors (n + 1)).card :=
  (show n.Coprime (n + 1) by simp).card_divisors_mul

theorem lagneau_iff (n x y : ℕ) (hn : 1 ≤ n) (hx : 0 < x) (hy : 0 < y) :
    (n : ℚ) / x + ((n : ℚ) + 1) / y = 1 ↔ n < x ∧ n + 1 < y ∧ (x - n) * (y - (n + 1)) = n * (n + 1) := by
  have hxq : (x : ℚ) ≠ 0 := by positivity
  have hyq : (y : ℚ) ≠ 0 := by positivity
  have h1 : (n : ℚ) / x + ((n : ℚ) + 1) / y = 1 ↔ n * y + (n + 1) * x = x * y := by
    rw [div_add_div _ _ hxq hyq, div_eq_one_iff_eq (mul_ne_zero hxq hyq)]
    constructor
    · intro h
      have h' : ((n * y + (n + 1) * x : ℕ) : ℚ) = ((x * y : ℕ) : ℚ) := by push_cast; linarith
      exact_mod_cast h'
    · intro h
      have := congrArg (fun t : ℕ => (t : ℚ)) h
      push_cast at this
      linarith
  rw [h1]
  constructor
  · intro h
    have hx' : n < x := by
      by_contra hc0
      have hc := not_lt.mp hc0
      have : x * y ≤ n * y := Nat.mul_le_mul_right y hc
      nlinarith
    have hy' : n + 1 < y := by
      by_contra hc0
      have hc := not_lt.mp hc0
      have : x * y ≤ x * (n + 1) := Nat.mul_le_mul_left x hc
      nlinarith
    refine ⟨hx', hy', ?_⟩
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_lt hx'
    obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_lt hy'
    have e1 : n + u + 1 - n = u + 1 := by omega
    have e2 : n + 1 + v + 1 - (n + 1) = v + 1 := by omega
    rw [e1, e2]
    nlinarith
  · rintro ⟨hx', hy', he⟩
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_lt hx'
    obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_lt hy'
    have e1 : n + u + 1 - n = u + 1 := by omega
    have e2 : n + 1 + v + 1 - (n + 1) = v + 1 := by omega
    rw [e1, e2] at he
    nlinarith

theorem moli_iff (n p q : ℕ) (hn : 1 ≤ n) (hp : 0 < p) (hq : 0 < q) :
    1 / (p : ℚ) + 1 / (q : ℚ) + 1 / ((p : ℚ) * q) = 1 / (n : ℚ) ↔
      n < p ∧ n < q ∧ (p - n) * (q - n) = n * (n + 1) := by
  have hpq : (p : ℚ) ≠ 0 := by positivity
  have hqq : (q : ℚ) ≠ 0 := by positivity
  have hnq : (n : ℚ) ≠ 0 := by positivity
  have h1 : 1 / (p : ℚ) + 1 / (q : ℚ) + 1 / ((p : ℚ) * q) = 1 / (n : ℚ) ↔
      n * q + n * p + n = p * q := by
    have e : 1 / (p : ℚ) + 1 / (q : ℚ) + 1 / ((p : ℚ) * q) = (q + p + 1) / (p * q) := by
      field_simp
    rw [e, div_eq_div_iff (mul_ne_zero hpq hqq) hnq]
    constructor
    · intro h
      have h' : ((n * q + n * p + n : ℕ) : ℚ) = ((p * q : ℕ) : ℚ) := by push_cast; linarith
      exact_mod_cast h'
    · intro h
      have := congrArg (fun t : ℕ => (t : ℚ)) h
      push_cast at this
      linarith
  rw [h1]
  constructor
  · intro h
    have hp' : n < p := by
      by_contra hc0
      have hc := not_lt.mp hc0
      have : p * q ≤ n * q := Nat.mul_le_mul_right q hc
      nlinarith
    have hq' : n < q := by
      by_contra hc0
      have hc := not_lt.mp hc0
      have : p * q ≤ p * n := Nat.mul_le_mul_left p hc
      nlinarith
    refine ⟨hp', hq', ?_⟩
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_lt hp'
    obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_lt hq'
    have e1 : n + u + 1 - n = u + 1 := by omega
    have e2 : n + v + 1 - n = v + 1 := by omega
    rw [e1, e2]
    nlinarith
  · rintro ⟨hp', hq', he⟩
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_lt hp'
    obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_lt hq'
    have e1 : n + u + 1 - n = u + 1 := by omega
    have e2 : n + v + 1 - n = v + 1 := by omega
    rw [e1, e2] at he
    nlinarith

end DivisorPairsC2

open DivisorPairsC2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a092517_c2.main := by
  refine ⟨SquarePowerBasesC2.part1, fun n _ => chandler n, ?_, ?_⟩
  · intro n hn
    have hN : 0 < n * (n + 1) := by positivity
    have hs : {p : ℕ × ℕ | 0 < p.1 ∧ 0 < p.2 ∧ (n : ℚ) / p.1 + ((n : ℚ) + 1) / p.2 = 1} =
        {p : ℕ × ℕ | n < p.1 ∧ n + 1 < p.2 ∧ (p.1 - n) * (p.2 - (n + 1)) = n * (n + 1)} := by
      ext ⟨x, y⟩
      simp only [Set.mem_setOf_eq]
      constructor
      · rintro ⟨hx, hy, h⟩
        exact (lagneau_iff n x y hn hx hy).1 h
      · rintro h
        have hx : 0 < x := by omega
        have hy : 0 < y := by omega
        exact ⟨hx, hy, (lagneau_iff n x y hn hx hy).2 h⟩
    rw [hs, key n (n + 1) _ hN, chandler]
  · intro n hn
    have hN : 0 < n * (n + 1) := by positivity
    have hs : {p : ℕ × ℕ | 0 < p.1 ∧ 0 < p.2 ∧
          1 / (p.1 : ℚ) + 1 / (p.2 : ℚ) + 1 / ((p.1 : ℚ) * p.2) = 1 / (n : ℚ)} =
        {p : ℕ × ℕ | n < p.1 ∧ n < p.2 ∧ (p.1 - n) * (p.2 - n) = n * (n + 1)} := by
      ext ⟨x, y⟩
      simp only [Set.mem_setOf_eq]
      constructor
      · rintro ⟨hx, hy, h⟩
        exact (moli_iff n x y hn hx hy).1 h
      · rintro h
        have hx : 0 < x := by omega
        have hy : 0 < y := by omega
        exact ⟨hx, hy, (moli_iff n x y hn hx hy).2 h⟩
    rw [hs, key n n _ hN, chandler]
